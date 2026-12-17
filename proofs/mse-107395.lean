import OMAStatements.S_mse_107395

-- Credit: @zebramaster
open OMA.S_mse_107395

namespace ShortCode
variable {m : ℕ}

lemma check_add (x y : Word m) : checkBits (x+y) = checkBits x + checkBits y := by
  simp only [checkBits, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma check_sub (x y : Word m) : checkBits (x-y) = checkBits x - checkBits y := by
  simp only [checkBits, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma check_single (i : Addr m) (b : Bit) :
    checkBits (b • unitBit i) = (b, b • i) := by
  unfold checkBits
  rw [Finset.sum_eq_single i]
  · simp [unitBit, Prod.smul_mk]
  · intro j _ h
    simp [unitBit, Pi.single_eq_of_ne h]
  · simp

lemma check_unit (i : Addr m) : checkBits (unitBit i) = (1,i) := by
  simpa using check_single i 1

def noise (e i : Addr m) (b : Bit) : Word m := unitBit i - b • unitBit e

def unpack (e : Addr m) (s : Bit × Addr m) : Addr m × Bit :=
  (s.2 + (1-s.1) • e, 1-s.1)

lemma read_noise (e i : Addr m) (b : Bit) :
    unpack e (checkBits (noise e i b)) = (i,b) := by
  simp [noise, check_sub, check_unit, check_single, unpack]

lemma all_checks (e : Addr m) (s : Bit × Addr m) :
    checkBits (noise e (unpack e s).1 (unpack e s).2) = s := by
  simp [noise, check_sub, check_unit, check_single, unpack]

lemma channel (e : Addr m) (x : Word m) (i : Addr m) (fill : Bit) :
    receive e x i fill = x + noise e i ((x + unitBit i) e - fill) := by
  ext j
  by_cases h : j = e
  · subst j
    simp [receive, noise, unitBit]
    abel
  · simp [receive, noise, unitBit, Function.update_of_ne h, Pi.single_eq_of_ne h]

lemma recover (e : Addr m) (x : Code m) (i : Addr m) (fill : Bit) :
    repair e (receive e x.val i fill) = x.val := by
  rw [channel]
  generalize (x.val + unitBit i) e - fill = b
  have h : ∀ y : Word m, repair e y =
      y - noise e (unpack e (checkBits y)).1 (unpack e (checkBits y)).2 := by
    intro y
    unfold repair noise unpack
    dsimp
    abel
  rw [h, check_add, x.property, zero_add, read_noise]
  exact add_sub_cancel_right _ _

lemma unique_noise (e : Addr m) (x : Word m) {i j : Addr m} {a b : Bit}
    (h : receive e x i a = receive e x j b) : i = j ∧ a = b := by
  have hf := congrFun h e
  simp only [receive, Function.update_self] at hf
  rw [channel, channel] at h
  have hg := congrArg (fun w => unpack e (checkBits w)) (add_left_cancel h)
  simp only [read_noise, Prod.mk.injEq] at hg
  exact ⟨hg.1,hf⟩

lemma bij (e : Addr m) : Function.Bijective (fun t : Code m × Addr m × Bit =>
    receive e t.1.val t.2.1 t.2.2) := by
  constructor
  · rintro ⟨x,i,a⟩ ⟨y,j,b⟩ h
    change receive e x.val i a = receive e y.val j b at h
    have hx : x = y := Subtype.ext (by
      rw [← recover e x i a, ← recover e y j b, h])
    subst y
    obtain ⟨rfl,rfl⟩ := unique_noise e _ h
    rfl
  · intro y
    let i := (unpack e (checkBits y)).1
    let b := (unpack e (checkBits y)).2
    let x := y - noise e i b
    have hx : checkBits x = 0 := by
      rw [show x = y - noise e i b from rfl, check_sub, all_checks, sub_self]
    refine ⟨(⟨x,hx⟩,i,y e), ?_⟩
    change receive e x i (y e) = y
    have he : x + unitBit i = y + b • unitBit e := by
      unfold x noise
      abel
    unfold receive
    rw [he]
    ext j
    by_cases h : j = e
    · subst j; simp
    · simp [Function.update_of_ne h, unitBit, Pi.single_eq_of_ne h]

lemma capacity (e : Addr m) : Nat.card (Code m) * 2^(m+1) = 2^(2^m) := by
  have h := Nat.card_congr (Equiv.ofBijective _ (bij e))
  have hb : Nat.card Bit = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_prod, Nat.card_prod, hb] at h
  unfold Word Addr at h
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fun, hb, Nat.card_fin] at h
  rw [pow_succ 2 m]
  exact h

lemma packing (e : Addr m) (M : Type) [Fintype M] (enc : M → Word m) (dec : Word m → M)
    (hdec : ∀ x i, dec (receive e (enc x) i 0) = x) :
    Fintype.card M ≤ Nat.card (Code m) := by
  let f := fun t : M × Addr m × Bit => receive e (enc t.1) t.2.1 t.2.2
  have hf : Function.Injective f := by
    rintro ⟨x,i,a⟩ ⟨y,j,b⟩ h
    change receive e (enc x) i a = receive e (enc y) j b at h
    have h0 := congrArg (fun w : Word m => dec (Function.update w e 0)) h
    simp only [receive, Function.update_idem] at h0
    change dec (receive e (enc x) i 0) = dec (receive e (enc y) j 0) at h0
    rw [hdec, hdec] at h0
    subst y
    obtain ⟨rfl,rfl⟩ := unique_noise e _ h
    rfl
  have h := Nat.card_le_card_of_injective f hf
  rw [← Nat.card_congr (Equiv.ofBijective _ (bij e)), Nat.card_prod, Nat.card_prod (Code m),
    Nat.card_eq_fintype_card (α := M)] at h
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos

end ShortCode
open ShortCode

theorem OMA.solution : type_of% @OMA.S_mse_107395.main := by
  intro m e
  refine ⟨recover e, bij e, capacity e, packing e, ?_⟩
  apply Nat.mul_right_cancel (show 0 < 2^(5+1) by norm_num)
  rw [capacity (0 : Addr 5)]
  norm_num
