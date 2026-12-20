import OMAStatements.S_mo_270403
import Mathlib

-- Source: https://mathoverflow.net/questions/270403
-- The coordinate complex two-torus in the flat complex three-torus.

open OMA.S_mo_270403

theorem OMA.solution : type_of% @OMA.S_mo_270403.main := by
  let j : Torus 2 → Torus 3 := fun x => ![x 0, x 1, 0]
  let A : Coord 2 →ₗ[ℝ] Coord 3 :=
    { toFun := fun x => ![x 0, x 1, 0]
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        funext i
        fin_cases i <;> simp }
  let L : Coord 2 →L[ℝ] Coord 3 := A.toContinuousLinearMap
  have hL (x : Coord 2) : L x = ![x 0, x 1, 0] := by
    rfl
  have hj : Continuous j := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : Torus 2 => x 0)
      exact continuous_apply 0
    · change Continuous (fun x : Torus 2 => x 1)
      exact continuous_apply 1
    · change Continuous (fun _ : Torus 2 =>
        (0 : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
      exact continuous_const
  have hij : Function.Injective j := by
    intro x y h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  have hiL : Function.Injective L := by
    intro x y h
    rw [hL, hL] at h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  have hp : Continuous (fun t => (j t, (0 : Torus 1))) :=
    hj.prodMk continuous_const
  have hip : Function.Injective (fun t => (j t, (0 : Torus 1))) := by
    intro x y h
    exact hij (congrArg Prod.fst h)
  have hf0 : positiveFrame 0 = ![(1, 0), (0, 0)] := by rfl
  have hf1 : positiveFrame 1 = ![(0, 1), (0, 0)] := by rfl
  have hf2 : positiveFrame 2 = ![(0, 0), (1, 0)] := by rfl
  have hf3 : positiveFrame 3 = ![(0, 0), (0, 1)] := by rfl
  refine ⟨j, L, hj.isClosedEmbedding hij, hp.isClosedEmbedding hip,
    hiL, ?_, ?_, ?_⟩
  · intro x
    rw [hL]
    funext i
    fin_cases i <;> simp [j, quotientPoint]
    rfl
  · have hgram :
        (fun i k : Fin 4 =>
          metric (L (positiveFrame i)) (L (positiveFrame k))) =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      funext i k
      fin_cases i <;> fin_cases k <;>
        norm_num [hL, metric, positiveFrame, Fin.sum_univ_succ,
          Matrix.one_apply]
    unfold volume
    rw [hgram, Matrix.det_one, Real.sqrt_one]
    simp only [wedgeHalfSquare, hf0, hf1, hf2, hf3]
    norm_num [kahler, hL, Fin.sum_univ_succ]
  · let v : Fin 4 → Coord 3 × Coord 1 :=
      fun i => (L (positiveFrame i), 0)
    let M : Matrix (Fin 4) (Fin 4) ℂ := fun i k =>
      let z := Fin.append (v i).1 (v i).2 k
      Complex.mk z.1 z.2
    have hcol : ∀ i, M i 3 = 0 := by
      intro i
      change Complex.mk (0 : ℝ) (0 : ℝ) = 0
      rfl
    have hdet : M.det = 0 := by
      rw [Matrix.det_apply]
      apply Finset.sum_eq_zero
      intro σ _
      have hz : (∏ i, M (σ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) (hcol (σ 3))
      rw [hz, smul_zero]
    have hgram :
        (fun i k : Fin 4 =>
          metric (v i).1 (v k).1 + metric (v i).2 (v k).2) =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      funext i k
      fin_cases i <;> fin_cases k <;>
        norm_num [v, hL, metric, positiveFrame, Fin.sum_univ_succ,
          Matrix.one_apply]
    change wedgeHalfSquare
        (fun u w : Coord 3 × Coord 1 =>
          kahler u.1 w.1 + kahler u.2 w.2) v + M.det.re =
      Real.sqrt (Matrix.det (fun i k : Fin 4 =>
        metric (v i).1 (v k).1 + metric (v i).2 (v k).2))
    rw [hdet, hgram, Matrix.det_one, Real.sqrt_one]
    simp only [wedgeHalfSquare, v, hf0, hf1, hf2, hf3]
    norm_num [hL, kahler, Fin.sum_univ_succ]
