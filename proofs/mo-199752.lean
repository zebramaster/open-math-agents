import OMAStatements.S_mo_199752

-- Credit: @zebramaster
-- A unimodular change of basis preserves primitivity of both integral forms.
-- For m > H, use m X + 1 and (m+1) X + 1. The determinant is -1.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_199752.main := by
  dsimp only
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X]
  refine ⟨?_, ?_, ?_⟩
  · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [← C_1, natDegree_X_pow_add_C]
      decide
    · intro x
      simp only [Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_one]
      exact ne_of_gt (by positivity)
  · rw [← sq_sub_sq, ← map_pow, Complex.I_sq, map_neg, map_one, sub_neg_eq_add]
  · intro H
    let m : ℤ := (H : ℤ) + 1
    let u : ℂ := ((m : ℂ) + 1) * Complex.I - 1
    let v : ℂ := 1 - (m : ℂ) * Complex.I
    refine ⟨m, 1, m + 1, 1, u, v, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [m]
      omega
    · dsimp [m]
      omega
    · intro r s h
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp [u, v, Complex.mul_re, Complex.mul_im] at hr hi
      have hrs : (r : ℝ) = s := by linarith
      rw [hrs] at hi
      have hs : (s : ℝ) = 0 := by linarith
      rw [hs] at hrs
      exact ⟨by exact_mod_cast hrs, by exact_mod_cast hs⟩
    · simp only [u, v, Int.cast_add, Int.cast_one, map_sub, map_mul, map_add, map_one]
      ring
    · simp [u, v, map_sub, map_mul, map_add]
      ring
