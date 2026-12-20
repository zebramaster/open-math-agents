import OMAStatements.S_mo_270403

-- Credit: @zebramaster
-- Statement: @bigdegenenergy, MathOverflow 270403 (sam).
-- Use the first two complex axes. Both Gram matrices are the identity,
-- and the complex determinant vanishes because the last column is zero.
open OMA.S_mo_270403

namespace FlatSlice

def incl {A : Type} [Zero A] (v : Fin 2 → A) : Fin 3 → A :=
  ![v 0, v 1, 0]

theorem incl_inj {A : Type} [Zero A] : Function.Injective (incl (A := A)) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

noncomputable def liftPlane : Coord 2 →L[ℝ] Coord 3 :=
  { toFun := incl
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> simp [incl]
    map_smul' := by
      intro a x
      funext i
      fin_cases i <;> simp [incl]
    cont := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_const }

noncomputable def frame (i : Fin 4) := liftPlane (positiveFrame i)

theorem gram :
    (fun i j : Fin 4 => metric (frame i) (frame j)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, metric, liftPlane, incl, positiveFrame, Fin.sum_univ_succ, Matrix.one_apply]

theorem calibrated : wedgeHalfSquare kahler frame = volume metric frame := by
  unfold volume
  rw [gram, Matrix.det_one, Real.sqrt_one]
  have e2 : positiveFrame 2 = ![(0, 0), (1, 0)] := rfl
  have e3 : positiveFrame 3 = ![(0, 0), (0, 1)] := rfl
  simp only [wedgeHalfSquare, frame, e2, e3]
  norm_num [kahler, liftPlane, incl, positiveFrame, Fin.sum_univ_succ]

theorem prod_calibrated :
    cayley (fun i => (frame i, 0)) =
      volume (fun (u v : Coord 3 × Coord 1) => metric u.1 v.1 + metric u.2 v.2)
        (fun i => (frame i, 0)) := by
  have hz : (Matrix.det (fun j k : Fin 4 =>
      let z := Fin.append (frame j) (0 : Coord 1) k
      Complex.mk z.1 z.2)) = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero 3
    intro i
    rfl
  have hk : kahler (0 : Coord 1) 0 = 0 := by simp [kahler]
  have hm : metric (0 : Coord 1) 0 = 0 := by simp [metric]
  unfold cayley
  rw [hz]
  simpa only [wedgeHalfSquare, volume, hk, hm, add_zero, Complex.zero_re] using calibrated

end FlatSlice

open FlatSlice

theorem OMA.solution : type_of% @OMA.S_mo_270403.main := by
  let j : Torus 2 → Torus 3 := incl
  have hj : Continuous j := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  have inj : Function.Injective j := incl_inj
  refine ⟨j, liftPlane, hj.isClosedEmbedding inj,
    (hj.prodMk (continuous_const (y := (0 : Torus 1)))).isClosedEmbedding ?_,
    incl_inj, ?_, calibrated, prod_calibrated⟩
  · intro x y h
    exact inj (congrArg Prod.fst h)
  · intro x
    funext i
    fin_cases i <;> rfl
