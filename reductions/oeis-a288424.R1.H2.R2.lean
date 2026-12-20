import OMAReductions.R_oeis_a288424_R1
open Finset OMA.S_oeis_a288424
/-!
The prefix inequalities here were derived independently and also occur
in the earlier R1 by @ssseeesss83. This route replaces missing values by
positive witnesses from consecutive antidiagonals. It uses actual row and
column addresses, so the obstruction does not quantify over the history list.
-/
namespace OMA.R_oeis_a288424_R1_H2_R2

private lemma pos_row (n : ℕ) : pos (n*(n+1)/2) = (n,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have row (k : ℕ) (hk : k ≤ n) : pos (n*(n+1)/2+k) = (n,k) := by
      induction k with
      | zero => exact ih
      | succ k ik =>
        rw [← Nat.add_assoc, pos, ik (by omega)]
        simp [nextPos, show k < n by omega]
    have e : (n+1)*(n+1+1) = n*(n+1)+2*n+2 := by ring
    rw [e, show (n*(n+1)+2*n+2)/2 = n*(n+1)/2+n+1 by omega, pos, row n le_rfl]
    simp [nextPos]

private lemma old_entry (i t : ℕ) (h : i < t) :
    ((pos i).1, (pos i).2, val i) ∈ st t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [st, List.mem_cons]
    by_cases e : i = t
    · subst i; exact .inl rfl
    exact .inr (ih (by omega))

private lemma avoids (n : ℕ) :
    ∀ e ∈ st (n*(n+1)/2), onLine (e.1,e.2.1) (n,0) → e.2.2 ≠ lead n := by
  let l := st (n*(n+1)/2)
  let s := (l.map fun e => e.2.2).toFinset
  have ex : ∃ m : ℕ, ∀ e ∈ l, onLine (e.1,e.2.1) (n,0) → e.2.2 ≠ m := by
    refine ⟨s.sup id + 1, fun e he _ => ?_⟩
    have h : e.2.2 ∈ s := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
    exact ne_of_lt (Nat.lt_succ_of_le (le_sup (f := id) h))
  unfold lead OMA.S_oeis_a288424.val
  rw [pos_row]
  exact Nat.sInf_mem ex

private lemma injective : Function.Injective lead := by
  have ne (i j : ℕ) (lt : i < j) : lead i ≠ lead j := by
    have h := old_entry (i*(i+1)/2) (j*(j+1)/2) (by
      have : i*(i+1)+2 ≤ j*(j+1) := by nlinarith
      omega)
    rw [pos_row] at h
    exact avoids j _ h (.inr (.inl rfl))
  intro i j eq
  exact le_antisymm (le_of_not_gt fun h => ne j i h eq.symm)
    (le_of_not_gt fun h => ne i j h eq)

private lemma minimum_sum (s : Finset ℕ) (n : ℕ) (h : s.card = n) :
    ∑ i ∈ range n, (i:ℤ) ≤ ∑ i ∈ s, (i:ℤ) := by
  have eq : (range n \ s).card = (s \ range n).card := card_sdiff_comm (by rw [card_range,h])
  have lo : ∑ i ∈ range n \ s, (i:ℤ) ≤ ∑ _i ∈ range n \ s, (n:ℤ) :=
    sum_le_sum fun i hi => by exact_mod_cast (mem_range.mp (mem_sdiff.mp hi).1).le
  have hi : ∑ _i ∈ s \ range n, (n:ℤ) ≤ ∑ i ∈ s \ range n, (i:ℤ) :=
    sum_le_sum fun i hi => by exact_mod_cast le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hi).2)
  rw [sum_const, eq] at lo
  rw [sum_const] at hi
  have e₁ := sum_sdiff (s₁ := range n ∩ s) (s₂ := range n) (fun _ hx => (mem_inter.mp hx).1) (f := fun i => (i:ℤ))
  have e₂ := sum_sdiff (s₁ := range n ∩ s) (s₂ := s) (fun _ hx => (mem_inter.mp hx).2) (f := fun i => (i:ℤ))
  rw [show range n \ (range n ∩ s) = range n \ s from by ext; simp] at e₁
  rw [show s \ (range n ∩ s) = s \ range n from by ext; simp] at e₂
  linarith
/-- Sharp bounds on early and late occurrences for an injective sequence. -/
private lemma bounds :
  ∀ f : ℕ → ℕ, Function.Injective f → ∀ n : ℕ,
    let E := ∑ i ∈ range (n+1), ((f i : ℤ) - i)
    (f n : ℤ) - n ≤ E ∧ ∀ m : ℕ, (∀ i ≤ n, f i ≠ m) → (n : ℤ)+1-m ≤ E

 := by
  intro f inj n
  dsimp only
  rw [sum_sub_distrib]
  constructor
  · have h := minimum_sum ((range n).image f) n (by rw [card_image_of_injective _ inj, card_range])
    rw [sum_image inj.injOn] at h
    rw [sum_range_succ, sum_range_succ (fun i => (i : ℤ))]
    linarith
  · intro m miss
    have hm : m ∉ (range (n+1)).image f := by
      intro hn
      obtain ⟨i,hi,eq⟩ := mem_image.mp hn
      exact miss i (Nat.le_of_lt_succ (mem_range.mp hi)) eq
    have h := minimum_sum (insert m ((range (n+1)).image f)) (n+1+1)
      (by rw [card_insert_of_notMem hm, card_image_of_injective _ inj, card_range])
    rw [sum_range_succ, sum_insert hm, sum_image inj.injOn] at h
    push_cast at h
    linarith

/-- A positive column of a row meets the first column of a later row. -/
def H1 : Prop :=
  ∀ r j : ℕ, 0 < j → j ≤ r →
    (r,j,OMA.S_oeis_a288424.val (r*(r+1)/2+j)) ∈ st ((r+j)*(r+j+1)/2)

/-- Finite configurations in the array. For each width either a whole initial
interval is covered by earlier first-column or antidiagonal entries, or a
still unused colour occurs on a consecutive run of antidiagonals. -/
def H2 : Prop :=
  ∀ D : ℕ,
    (∃ n : ℕ, ∀ m < n+D, (∃ i < n, lead i = m) ∨
      ∃ r j : ℕ, 0 < j ∧ j ≤ r ∧ r+j = n ∧ OMA.S_oeis_a288424.val (r*(r+1)/2+j) = m) ∨
    (∃ m s : ℕ, m ≤ s ∧ (∀ i < s, lead i ≠ m) ∧
      ∀ n ∈ Icc s (s+D), ∃ r j : ℕ, 0 < j ∧ j ≤ r ∧ r+j = n ∧
        OMA.S_oeis_a288424.val (r*(r+1)/2+j) = m)

theorem main : H1 → H2 → OMA.R_oeis_a288424_R1.H2 := by
  intro loc obstruction M
  have off (n m : ℕ) (h : ∃ r j : ℕ, 0 < j ∧ j ≤ r ∧ r+j = n ∧
      OMA.S_oeis_a288424.val (r*(r+1)/2+j) = m) : lead n ≠ m := by
    obtain ⟨r,j,hj,hr,rfl,rfl⟩ := h
    exact (avoids _ _ (loc r j hj hr) (.inr (.inr (.inr rfl)))).symm
  have h := bounds lead injective
  rcases obstruction M.toNat with ⟨n,hit⟩|⟨m,s,sm,early,run⟩
  · have big : n+M.toNat ≤ lead n := by
      by_contra! small
      obtain ⟨i,hi,e⟩|b := hit _ small
      · exact hi.ne (injective e)
      · exact off n _ b rfl
    refine ⟨n, ?_⟩
    have b : (lead n : ℤ) - n ≤ a n := (h n).1
    omega
  · have missing : ∀ i ≤ s+M.toNat, lead i ≠ m := by
      intro i hi
      by_cases e : i < s
      · exact early i e
      exact off i m (run i (mem_Icc.mpr ⟨by omega,hi⟩))
    refine ⟨s+M.toNat, ?_⟩
    have b : ((s+M.toNat : ℕ) : ℤ)+1-m ≤ a (s+M.toNat) := (h _).2 m missing
    omega

end OMA.R_oeis_a288424_R1_H2_R2
