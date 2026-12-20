import OMAStatements.S_mo_120958

-- Credit: @zebramaster
-- The proposed coefficient identity fails in degree one for every
-- nontrivial model of the stated data. This concerns the displayed
-- convolution, without making a claim about the geometric mirror theorem.

open OMA.S_mo_120958 PowerSeries

namespace OMA.DegreeOne120958

private theorem first_ne_zero {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (D : QuinticMirrorData R) : coeff 1 D.Iseries ≠ 0 := by
  have nil : IsNilpotent D.H := ⟨4, D.hnil⟩
  have unit (m : ℕ) (hm : 1 ≤ m) : IsUnit (D.H + (m : R)) := by
    have hq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hu : IsUnit (m : R) := by
      simpa using (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ R)
    exact nil.isUnit_add_right_of_commute hu (Commute.all _ _)
  rw [D.I_coeff]
  apply smul_ne_zero
  · norm_num [Nat.factorial]
  apply IsUnit.ne_zero
  apply IsUnit.mul
  · exact IsUnit.prod_iff.mpr fun m hm => (unit m (Finset.mem_Icc.mp hm).1).pow _
  · exact IsUnit.ringInverse (IsUnit.prod_iff.mpr fun m hm => unit m (Finset.mem_Icc.mp hm).1)

private noncomputable def model : QuinticMirrorData ℚ where
  H := 0
  l := 0
  pt := 0
  hl := by norm_num
  hpt := by norm_num
  hnil := by norm_num
  Nd := fun _ => 1
  Jseries := 1
  J_coeff := by intro d; simp [coeff_one]
  Iseries := PowerSeries.mk fun d =>
    (((Nat.factorial (5 * d) : ℚ) / (Nat.factorial d) ^ 5) •
      ((∏ m ∈ Finset.Icc 1 (4 * d), (0 + (m : ℚ)) ^ 4) *
        Ring.inverse (∏ m ∈ Finset.Icc 1 (5 * d), (0 + (m : ℚ)))))
  I_coeff := by intro d; rw [coeff_mk]

private theorem obstruction {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (D : QuinticMirrorData R) (μ : PowerSeries R) (h0 : coeff 0 μ = 0) :
    coeff 1 D.Iseries ≠ ∑ d ∈ Finset.range (1 + 1),
      coeff d D.Jseries * coeff (1 - d) (μ ^ d) := by
  simpa [Finset.sum_range_succ, coeff_one, h0] using first_ne_zero D

theorem refute : ¬ (type_of% @OMA.S_mo_120958.main) := by
  intro claim
  obtain ⟨μ, h0, _, h⟩ := claim model
  exact obstruction model μ h0 (h 1)

end OMA.DegreeOne120958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120958.main) :=
  OMA.DegreeOne120958.refute
