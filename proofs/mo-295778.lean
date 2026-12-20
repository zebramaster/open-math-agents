import OMAStatements.S_mo_295778
import Mathlib

-- Source: https://mathoverflow.net/questions/295778
-- Dubrovin, Geometry of 2D topological field theories, §4.

open Polynomial OMA.S_mo_295778

theorem OMA.solution : type_of% @OMA.S_mo_295778.main := by
  intro n hn p _ hpdeg _ q h hcrit hsimple hinj hh
  have hq : Function.Injective q := by
    intro i j hij
    apply hinj
    exact congrArg (fun x : ℂ => p.eval x) hij
  have hfactor (j : Fin n) :
      (X - C (q j)) * canonicalDirection p (q j) =
        C ((p.derivative.derivative.eval (q j))⁻¹) * p.derivative := by
    have hdiv :
        (X - C (q j)) * (p.derivative /ₘ (X - C (q j))) =
          p.derivative := by
      have he := modByMonic_add_div p.derivative (X - C (q j))
      rw [modByMonic_X_sub_C_eq_C_eval, hcrit j, map_zero, zero_add] at he
      exact he
    unfold canonicalDirection
    rw [mul_left_comm, hdiv]
  have hfirst (j : Fin n) :
      canonicalDirection p (q j) +
        (X - C (q j)) * (canonicalDirection p (q j)).derivative =
        C ((p.derivative.derivative.eval (q j))⁻¹) *
          p.derivative.derivative := by
    have he := congrArg (fun f : ℂ[X] => f.derivative) (hfactor j)
    simpa only [derivative_mul, map_sub, derivative_X, derivative_C,
      sub_zero, one_mul, zero_mul, zero_add] using he
  have hsecond (j : Fin n) :
      (canonicalDirection p (q j)).derivative +
        ((canonicalDirection p (q j)).derivative +
          (X - C (q j)) * (canonicalDirection p (q j)).derivative.derivative) =
        C ((p.derivative.derivative.eval (q j))⁻¹) *
          p.derivative.derivative.derivative := by
    have he := congrArg (fun f : ℂ[X] => f.derivative) (hfirst j)
    simpa only [map_add, derivative_mul, map_sub, derivative_X, derivative_C,
      sub_zero, one_mul, zero_mul, zero_add] using he
  have hfirst_eval (i j : Fin n) :
      (canonicalDirection p (q j)).eval (q i) +
        (q i - q j) * (canonicalDirection p (q j)).derivative.eval (q i) =
        (p.derivative.derivative.eval (q j))⁻¹ *
          p.derivative.derivative.eval (q i) := by
    have he := congrArg (fun f : ℂ[X] => f.eval (q i)) (hfirst j)
    simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C] using he
  have hzero (i j : Fin n) (hij : i ≠ j) :
      (canonicalDirection p (q j)).eval (q i) = 0 := by
    have hd : q i - q j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hq h))
    have he := congrArg (fun f : ℂ[X] => f.eval (q i)) (hfactor j)
    simp only [eval_mul, eval_sub, eval_X, eval_C, hcrit i, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hone (j : Fin n) :
      (canonicalDirection p (q j)).eval (q j) = 1 := by
    have he := hfirst_eval j j
    simpa only [sub_self, zero_mul, add_zero,
      inv_mul_cancel₀ (hsimple j)] using he
  constructor
  · intro j
    constructor
    · have hder : p.derivative.natDegree ≤ p.natDegree - 1 :=
        natDegree_derivative_le p
      have hdne : canonicalDirection p (q j) ≠ 0 := by
        intro hz
        have he := hone j
        rw [hz, eval_zero] at he
        exact zero_ne_one he
      have hdeg :
          ((X - C (q j)) * canonicalDirection p (q j)).natDegree ≤
            p.derivative.natDegree := by
        rw [hfactor j]
        calc
          _ ≤ (C ((p.derivative.derivative.eval (q j))⁻¹)).natDegree +
                p.derivative.natDegree := natDegree_mul_le
          _ = _ := by rw [natDegree_C, zero_add]
      rw [natDegree_mul (X_sub_C_ne_zero (q j)) hdne,
        natDegree_X_sub_C] at hdeg
      omega
    · intro i
      by_cases hij : i = j
      · subst i
        rw [if_pos rfl, hone]
      · rw [if_neg hij, hzero i j hij]
  · intro i j
    by_cases hij : i = j
    · simp [deformationMatrix, hij]
    have hd : q i - q j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hq h))
    have ha := hsimple i
    have hb : h j ≠ 0 := by
      intro hz
      have he := hh j
      rw [hz, zero_pow (by decide : 2 ≠ 0)] at he
      exact (inv_ne_zero (hsimple j)) he.symm
    let D := canonicalDirection p (q j)
    let d := q i - q j
    let a := p.derivative.derivative.eval (q i)
    let b := p.derivative.derivative.derivative.eval (q i)
    let c := (p.derivative.derivative.eval (q j))⁻¹
    have hd' : d ≠ 0 := hd
    have ha' : a ≠ 0 := ha
    have he₁ : d * D.derivative.eval (q i) = c * a := by
      have he := hfirst_eval i j
      rw [hzero i j hij, zero_add] at he
      exact he
    have he₂ :
        D.derivative.eval (q i) +
          (D.derivative.eval (q i) +
            d * D.derivative.derivative.eval (q i)) = c * b := by
      have he := congrArg (fun f : ℂ[X] => f.eval (q i)) (hsecond j)
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at he
      exact he
    have hD₁ : D.derivative.eval (q i) = c * a / d := by
      apply (eq_div_iff hd').2
      rw [mul_comm]
      exact he₁
    have hD₂ :
        D.derivative.derivative.eval (q i) =
          (c * b - 2 * D.derivative.eval (q i)) / d := by
      apply (eq_div_iff hd').2
      linear_combination he₂
    have hv : hessianVariation p D (q i) = -2 * c * a / d ^ 2 := by
      change D.derivative.derivative.eval (q i) -
        b * (D.derivative.eval (q i) / a) = -2 * c * a / d ^ 2
      rw [hD₂, hD₁]
      field_simp
      ring
    have hc : c = h j ^ 2 := (hh j).symm
    have hf : frameVariation p D (q i) (h i) / h j =
        h i * h j / d ^ 2 := by
      change (-(h i * hessianVariation p D (q i)) / (2 * a)) / h j =
        h i * h j / d ^ 2
      rw [hv, hc]
      field_simp
    unfold deformationMatrix
    rw [if_neg hij, if_neg hij]
    change (p.eval (q j) - p.eval (q i)) *
        (frameVariation p D (q i) (h i) / h j) =
      (p.eval (q j) - p.eval (q i)) * (h i * h j) / d ^ 2
    rw [hf, ← mul_div_assoc]
