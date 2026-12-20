import OMAStatements.S_mo_38741
import Mathlib

-- Local equations for the Jacobian divisor, MathOverflow 38741.
namespace OMA.S_mo_38741

open Polynomial

variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ}

private lemma sameEquation (x y : (FractionRing R)ˣ) :
    cartierEquation R x = cartierEquation R y ↔ x / y ∈ regularUnits R :=
  QuotientGroup.eq_iff_div_mem

private lemma removeRegular (u : Rˣ) :
    cartierEquation R (Units.map (algebraMap R (FractionRing R)).toMonoidHom u) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨u, rfl⟩

-- The inverse matrix gives the inverse determinant without passing to the fraction field.
private def detUnit (P : (Matrix (Fin n) (Fin n) R)ˣ) : Rˣ :=
  Units.map Matrix.detMonoidHom P

omit [IsDomain R] in
private lemma detUnit_val (P : (Matrix (Fin n) (Fin n) R)ˣ) :
    (detUnit P).val = P.val.det := rfl

private lemma change_nonzero
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0)
    (P Q : (Matrix (Fin n) (Fin n) R)ˣ) :
    (P.val * M * Q.val).det ≠ 0 := by
  have hp : P.val.det ≠ 0 := (detUnit P).ne_zero
  have hq : Q.val.det ≠ 0 := (detUnit Q).ne_zero
  rw [Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hp hM) hq

private lemma change_jacobian
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0)
    (P Q : (Matrix (Fin n) (Fin n) R)ˣ) :
    jacobian (P.val * M * Q.val) (change_nonzero M hM P Q) =
      Units.map (algebraMap R (FractionRing R)).toMonoidHom (detUnit P) *
      jacobian M hM *
      Units.map (algebraMap R (FractionRing R)).toMonoidHom (detUnit Q) := by
  apply Units.ext
  change algebraMap R (FractionRing R) (P.val * M * Q.val).det =
    algebraMap R (FractionRing R) (detUnit P).val *
    algebraMap R (FractionRing R) M.det *
    algebraMap R (FractionRing R) (detUnit Q).val
  rw [detUnit_val, detUnit_val, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul]

-- Evaluation at the origin kills X but preserves units.
private lemma coordinate_not_regular :
    affineLineCoordinate ∉ regularUnits ℚ[X] := by
  rintro ⟨u, hu⟩
  have hval := congrArg Units.val hu
  have hX : u.val = X := by
    apply IsFractionRing.injective ℚ[X] (FractionRing ℚ[X])
    exact hval
  have hunit : IsUnit (X : ℚ[X]) := hX ▸ u.isUnit
  have hzero := hunit.map (evalRingHom (0 : ℚ))
  simp at hzero

private lemma identity_jacobian :
    jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp) = 1 := by
  apply Units.ext
  change algebraMap ℚ[X] (FractionRing ℚ[X]) (1 : Matrix (Fin 1) (Fin 1) ℚ[X]).det = 1
  rw [Matrix.det_one, map_one]

private lemma coordinate_obstruction :
    cartierEquation ℚ[X] (affineLineCoordinate / 1) ≠
      cartierEquation ℚ[X]
        (jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp)) := by
  rw [identity_jacobian, div_one]
  intro h
  have hreg := (sameEquation affineLineCoordinate 1).mp h
  rw [div_one] at hreg
  exact coordinate_not_regular hreg

end OMA.S_mo_38741

open OMA.S_mo_38741

theorem OMA.solution : type_of% @OMA.S_mo_38741.main := by
  refine ⟨?_, ?_, coordinate_obstruction⟩
  · intro R _ _ n M hM a b
    rw [sameEquation]
    have he : b / a / jacobian M hM = b / (a * jacobian M hM) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    rw [he]
  · intro R _ _ n M hM P Q
    refine ⟨change_nonzero M hM P Q, ?_⟩
    rw [change_jacobian M hM P Q, map_mul, map_mul, removeRegular, removeRegular]
    exact (congrArg (fun z => z * 1) (one_mul (cartierEquation R (jacobian M hM)))).trans
      (mul_one (cartierEquation R (jacobian M hM)))
