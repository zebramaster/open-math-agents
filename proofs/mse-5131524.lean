import OMAStatements.S_mse_5131524

-- Credit: @zebramaster
open Filter OMA.S_mse_5131524

namespace ReductionProof
open Classical
local instance (p : Pr) : Fact p.val.Prime := ⟨p.property⟩

/-- Large-prime assertions are nonvacuous by Euclid's theorem. -/
lemma arbitrarily_large {P : Pr → Prop} (h : ∀ᶠ p in large, P p) (n : ℕ) :
    ∃ p : Pr, n ≤ p.val ∧ P p := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (eventually_comap.1 h)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max n m)
  exact ⟨⟨p,prime⟩, (le_max_left _ _).trans hp,
    hm p ((le_max_right _ _).trans hp) ⟨p,prime⟩ rfl⟩

lemma regular (x : ℚ) : ∀ᶠ p in large, integralAt p x := by
  filter_upwards [(eventually_gt_atTop x.den).comap (fun p : Pr => p.val)] with p hp
  intro h
  exact hp.not_ge (Nat.le_of_dvd x.den_pos ((ZMod.natCast_eq_zero_iff _ _).mp h))

lemma separate (x y : ℚ) : ∀ᶠ p in large, (x : F p) = (y : F p) → x = y := by
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [regular x, regular y, regular (x-y),
    (eventually_gt_atTop (x-y).num.natAbs).comap (fun p : Pr => p.val)] with p hx hy hd hp
  intro he
  have hn : ((x-y).num : F p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact fun hdiv => hp.not_ge (Nat.le_of_dvd
      (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (sub_ne_zero.mpr h))) hdiv)
  have hz : ((x-y : ℚ) : F p) ≠ 0 := by
    rw [Rat.cast_def]
    exact div_ne_zero hn hd
  exact (hz (by rw [Rat.cast_sub_of_ne_zero hx hy, he, sub_self])).elim

lemma closedDen {p : Pr} {x y z : ℚ} (hx : integralAt p x) (hy : integralAt p y)
    (hd : z.den ∣ x.den*y.den) : integralAt p z := by
  unfold integralAt at *
  simp only [Ne, ZMod.natCast_eq_zero_iff] at *
  exact fun h => (p.property.dvd_mul.mp (h.trans hd)).elim hx hy

lemma contained {a b : ℚ} {S : Finset (ℚ × ℚ)} (hS : (S : Set (ℚ × ℚ)) ⊆ curve a b)
    {p : Pr} (ha : integralAt p a) (hb : integralAt p b) :
    marked S p ⊆ affine a b p := by
  intro R hr
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hs,hx,_hy⟩ := Finset.mem_filter.mp hP
  have eq : P.2^2 = P.1^3 + a*P.1 + b := hS hs
  have hx3 : integralAt p (P.1^3) := by
    unfold integralAt
    rw [Rat.den_pow, Nat.cast_pow]
    exact pow_ne_zero _ hx
  have hm := closedDen ha hx (Rat.mul_den_dvd _ _)
  have hs' := closedDen hx3 hm (Rat.add_den_dvd _ _)
  have H := congrArg (fun r : ℚ => (r : F p)) eq
  rw [Rat.cast_pow, Rat.cast_add_of_ne_zero hs' hb, Rat.cast_add_of_ne_zero hx3 hm,
    Rat.cast_pow, Rat.cast_mul_of_ne_zero ha hx] at H
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H⟩

lemma distinguish (S : Finset (ℚ × ℚ)) :
    ∀ᶠ p in large, (marked S p).card = S.card := by
  have h1 : ∀ᶠ p in large, ∀ P ∈ S, chart p P := by
    rw [eventually_all_finset]
    exact fun P _ => (regular P.1).and (regular P.2)
  have h2 : ∀ᶠ p in large, ∀ P ∈ S, ∀ Q ∈ S, red p P = red p Q → P = Q := by
    rw [eventually_all_finset]
    intro P _
    rw [eventually_all_finset]
    intro Q _
    filter_upwards [separate P.1 Q.1, separate P.2 Q.2] with p h k
    exact fun he => Prod.ext (h (congrArg Prod.fst he)) (k (congrArg Prod.snd he))
  filter_upwards [h1,h2] with p hp hq
  unfold marked
  rw [Finset.filter_true_of_mem hp, Finset.card_image_iff]
  exact fun P hP Q hQ => hq P hP Q hQ

end ReductionProof
open ReductionProof

theorem OMA.solution : type_of% @OMA.S_mse_5131524.main := by
  classical
  intro a b S hS
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [regular a, regular b, distinguish S] with p ha hb he
    have hi := contained hS ha hb
    refine ⟨hi, he, ?_⟩
    have hc := Finset.card_sdiff_add_card_eq_card hi
    unfold count
    omega
  · intro h p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact h.exists_ne_map_eq_of_mapsTo
      (f := fun P => if chart p P then some (red p P) else none)
      (fun _ _ => Set.mem_univ _) (Set.finite_univ)
  · intro T hT hgood
    constructor
    · apply Finset.prod_congr rfl
      intro p hp
      have hi := contained hS (hgood p hp).1 (hgood p hp).2
      unfold recount count
      rw [Finset.union_eq_left.mpr hi]
    · apply Finset.prod_lt_prod_of_nonempty _ _ hT
      · intro p _
        have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
        unfold count
        positivity
      · intro p _
        have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
        apply div_lt_div_of_pos_right _ hp
        exact_mod_cast Nat.lt_succ_self (count a b p)
