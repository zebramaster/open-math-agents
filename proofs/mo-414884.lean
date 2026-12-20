import OMAStatements.S_mo_414884
import Mathlib

-- Source: https://mathoverflow.net/questions/414884
-- Arias Abad and Crainic, Proposition 3.2, https://arxiv.org/abs/0901.0319

open scoped DirectSum BigOperators
open OMA.S_mo_414884

namespace OMA.MO414884Proof

private theorem split_antidiagonal {R : Type*} [AddCommGroup R]
    (f : ℕ → ℕ → R) (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), f p.1 p.2) =
      f 0 (n + 2) + f (n + 2) 0 +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          f (p.1 + 1) (p.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  have h :
      (∑ i ∈ Finset.range (n + 1), f (i + 1) (n + 1 - i)) =
        ∑ i ∈ Finset.range (n + 1), f (i + 1) (n - i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n + 1 - i = n - i + 1 by omega]
  rw [h]
  abel

variable (V : ℕ × ℤ → Type) [∀ b, AddCommGroup (V b)]
  [∀ b, Module ℝ (V b)]

private theorem square_components (P : Polynomial (Operator V)) :
    P * P = 0 ↔ ComponentEquations V P := by
  let a := P.coeff
  have hzero : (P * P).coeff 0 = a 0 * a 0 := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [a]
  have hone : (P * P).coeff 1 = a 0 * a 1 + a 1 * a 0 := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, a]
  have htwo : (P * P).coeff 2 =
      a 0 * a 2 + a 2 * a 0 + a 1 * a 1 := by
    rw [Polynomial.coeff_mul]
    rw [split_antidiagonal (fun i j => a i * a j) 0]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  have hthree : (P * P).coeff 3 =
      a 0 * a 3 + a 3 * a 0 + (a 1 * a 2 + a 2 * a 1) := by
    rw [Polynomial.coeff_mul]
    rw [split_antidiagonal (fun i j => a i * a j) 1]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ]
  have hhigher (n : ℕ) : (P * P).coeff (n + 4) =
      a 0 * a (n + 4) + a (n + 4) * a 0 +
        (a 1 * a (n + 3) + a (n + 3) * a 1) +
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          a (p.1 + 2) * a (p.2 + 2)) := by
    rw [Polynomial.coeff_mul]
    rw [split_antidiagonal (fun i j => a i * a j) (n + 2)]
    rw [split_antidiagonal (fun i j => a (i + 1) * a (j + 1)) n]
    rw [← add_assoc]
  constructor
  · intro h
    have hc (n : ℕ) : (P * P).coeff n = 0 := by simp [h]
    exact ⟨hzero.symm.trans (hc 0), hone.symm.trans (hc 1),
      htwo.symm.trans (hc 2), hthree.symm.trans (hc 3),
      fun n => (hhigher n).symm.trans (hc (n + 4))⟩
  · rintro ⟨h0, h1, h2, h3, hn⟩
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    match n with
    | 0 => exact hzero.trans h0
    | 1 => exact hone.trans h1
    | 2 => exact htwo.trans h2
    | 3 => exact hthree.trans h3
    | n + 4 => exact (hhigher n).trans (hn n)

private theorem square_off_degree (P : Polynomial (Operator V))
    (hP : ∀ i : ℕ, Raises V (P.coeff i) i (1 - (i : ℤ)))
    (n : ℕ) (b c : ℕ × ℤ) (x : V b) (hne : b.1 + n ≠ c.1) :
    DirectSum.component ℝ _ V c
      ((P * P).coeff n (DirectSum.lof ℝ _ V b x)) = 0 := by
  rw [Polynomial.coeff_mul, LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = n := by simpa using hp
  obtain ⟨y, hy⟩ := hP p.2 b x
  obtain ⟨z, hz⟩ := hP p.1 (shift b p.2 (1 - (p.2 : ℤ))) y
  rw [Module.End.mul_apply, hy, hz]
  change (DFinsupp.single
    (shift (shift b p.2 (1 - (p.2 : ℤ))) p.1 (1 - (p.1 : ℤ)))
    z) c = 0
  apply DFinsupp.single_eq_of_ne
  intro he
  have he' := congrArg Prod.fst he
  simp only [shift] at he'
  omega

private theorem eval_one_square (P : Polynomial (Operator V)) :
    (P * P).eval 1 = total V P * total V P := by
  unfold total Polynomial.eval
  apply Polynomial.eval₂_mul_noncomm
  intro k
  simp [Commute, SemiconjBy]

private theorem eval_one_sum (Q : Polynomial (Operator V)) :
    Q.eval 1 = ∑ i ∈ Q.support, Q.coeff i := by
  rw [Polynomial.eval_eq_sum]
  simp [Polynomial.sum]

private theorem square_zero_of_eval (P : Polynomial (Operator V))
    (hP : ∀ i : ℕ, Raises V (P.coeff i) i (1 - (i : ℤ)))
    (h : (P * P).eval 1 = 0) : P * P = 0 := by
  let Q := P * P
  have hs : (∑ i ∈ Q.support, Q.coeff i) = 0 :=
    (eval_one_sum V Q).symm.trans h
  have hoff (i : ℕ) (b c : ℕ × ℤ) (x : V b)
      (hne : b.1 + i ≠ c.1) :
      DirectSum.component ℝ _ V c
        (Q.coeff i (DirectSum.lof ℝ _ V b x)) = 0 :=
    square_off_degree V P hP i b c x hne
  have hgen (n : ℕ) (b : ℕ × ℤ) (x : V b) :
      Q.coeff n (DirectSum.lof ℝ _ V b x) = 0 := by
    apply DFinsupp.ext
    intro c
    change DirectSum.component ℝ _ V c
      (Q.coeff n (DirectSum.lof ℝ _ V b x)) = 0
    by_cases hn : b.1 + n = c.1
    · have ht := congrArg
        (fun T : Operator V =>
          DirectSum.component ℝ _ V c (T (DirectSum.lof ℝ _ V b x))) hs
      simp only [LinearMap.sum_apply, map_sum, LinearMap.zero_apply,
        map_zero] at ht
      rw [Finset.sum_eq_single n] at ht
      · exact ht
      · intro i _ hi
        exact hoff i b c x (by omega)
      · intro hns
        have hz : Q.coeff n = 0 := by
          by_contra hne
          exact hns (Polynomial.mem_support_iff.mpr hne)
        simp [hz]
    · exact hoff n b c x hn
  change Q = 0
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  apply DirectSum.linearMap_ext
  intro b
  apply LinearMap.ext
  intro x
  exact hgen n b x

end OMA.MO414884Proof

theorem OMA.solution : type_of% @OMA.S_mo_414884.main := by
  intro V instAdd instModule P hP
  rw [← OMA.MO414884Proof.square_components V P,
      ← OMA.MO414884Proof.eval_one_square V P]
  constructor
  · exact OMA.MO414884Proof.square_zero_of_eval V P hP
  · intro h
    simp [h]
