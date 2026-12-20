import OMAStatements.S_mo_382443
import Mathlib

-- Source: https://mathoverflow.net/questions/382443
-- Coordinate normalization: Arana-Herrera and Athreya, Theorem 2.4.

open MeasureTheory
open scoped ENNReal BigOperators
open OMA.S_mo_382443

theorem OMA.solution : type_of% @OMA.S_mo_382443.main := by
  intro k scale center r _hscale _hfinite hr
  have formula (c : coordinateDomain k) (s : ℝ) (hs : 0 < s) :
      thurstonMeasure k scale (ball k c s) =
        scale * ENNReal.ofReal (2 * s) ^ k *
          ∏ i : Fin k, ENNReal.ofReal (s + min s (c.val (Sum.inl i))) := by
    let a : Coordinates k :=
      Sum.elim (fun i => max 0 (c.val (Sum.inl i) - s))
        (fun i => c.val (Sum.inr i) - s)
    let b : Coordinates k := fun j => c.val j + s
    let L : Set (Coordinates k) :=
      Set.pi Set.univ (fun j => Set.Ioc (a j) (b j))
    let U : Set (Coordinates k) :=
      Set.pi Set.univ (fun j => Set.Icc (a j) (b j))
    have hnorm (x : Coordinates k) :
        ‖x - c.val‖ ≤ s ↔
          ∀ j, c.val j - s ≤ x j ∧ x j ≤ c.val j + s := by
      rw [pi_norm_le_iff_of_nonneg hs.le]
      apply forall_congr'
      intro j
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor
      · rintro ⟨h₁, h₂⟩
        constructor <;> linarith
      · rintro ⟨h₁, h₂⟩
        constructor <;> linarith
    have hL : L ⊆ ball k c s := by
      intro x hx
      have hcoord (j : Fin k ⊕ Fin k) :
          a j < x j ∧ x j ≤ b j :=
        hx j (Set.mem_univ j)
      constructor
      · intro i
        have hp : 0 < x (Sum.inl i) := by
          have h := (hcoord (Sum.inl i)).1
          change max 0 (c.val (Sum.inl i) - s) < x (Sum.inl i) at h
          exact lt_of_le_of_lt (le_max_left _ _) h
        exact ⟨hp.le, fun he => (hp.ne' he).elim⟩
      · apply (hnorm x).2
        intro j
        refine ⟨?_, (hcoord j).2⟩
        cases j with
        | inl i =>
          have h := (hcoord (Sum.inl i)).1
          change max 0 (c.val (Sum.inl i) - s) < x (Sum.inl i) at h
          exact le_trans (le_max_right _ _) h.le
        | inr i =>
          exact (hcoord (Sum.inr i)).1.le
    have hU : ball k c s ⊆ U := by
      intro x hx j _
      have h := (hnorm x).1 hx.2 j
      refine ⟨?_, h.2⟩
      cases j with
      | inl i =>
        exact max_le (hx.1 i).1 h.1
      | inr i =>
        exact h.1
    have hLm : MeasurableSet L := by
      have he :
          L = ⋂ j : Fin k ⊕ Fin k,
            (fun x : Coordinates k => x j) ⁻¹' Set.Ioc (a j) (b j) := by
        ext x
        simp [L, Set.pi]
      rw [he]
      exact MeasurableSet.iInter fun j =>
        measurableSet_Ioc.preimage (measurable_pi_apply j)
    have hLd : L ⊆ coordinateDomain k := by
      intro x hx
      exact (hL hx).1
    have hvolL :
        volume L =
          ∏ j : Fin k ⊕ Fin k, ENNReal.ofReal (b j - a j) := by
      change (Measure.pi
        (fun _ : Fin k ⊕ Fin k => (volume : Measure ℝ)))
        (Set.pi Set.univ (fun j => Set.Ioc (a j) (b j))) = _
      rw [Measure.pi_pi]
      simp only [Real.volume_Ioc]
    have hvolU :
        volume U =
          ∏ j : Fin k ⊕ Fin k, ENNReal.ofReal (b j - a j) := by
      change (Measure.pi
        (fun _ : Fin k ⊕ Fin k => (volume : Measure ℝ)))
        (Set.pi Set.univ (fun j => Set.Icc (a j) (b j))) = _
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc]
    have hrestricted :
        (volume.restrict (coordinateDomain k)) (ball k c s) =
          ∏ j : Fin k ⊕ Fin k, ENNReal.ofReal (b j - a j) := by
      apply le_antisymm
      · calc
          _ ≤ volume (ball k c s) :=
            Measure.restrict_le_self _
          _ ≤ volume U := measure_mono hU
          _ = _ := hvolU
      · calc
          _ = volume L := hvolL.symm
          _ = (volume.restrict (coordinateDomain k)) L := by
            rw [Measure.restrict_apply hLm,
              Set.inter_eq_self_of_subset_left hLd]
          _ ≤ _ := measure_mono hL
    have hleft (i : Fin k) :
        b (Sum.inl i) - a (Sum.inl i) =
          s + min s (c.val (Sum.inl i)) := by
      change c.val (Sum.inl i) + s -
        max 0 (c.val (Sum.inl i) - s) = _
      rcases le_total s (c.val (Sum.inl i)) with h | h
      · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]
        ring
      · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right h]
        ring
    have hright (i : Fin k) :
        b (Sum.inr i) - a (Sum.inr i) = 2 * s := by
      change c.val (Sum.inr i) + s - (c.val (Sum.inr i) - s) = _
      ring
    unfold thurstonMeasure
    rw [Measure.smul_apply, hrestricted, Fintype.prod_sum_type]
    simp only [hleft, hright, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ac_rfl
  have hunit :
      thurstonMeasure k scale (ball k (zeroCenter k) 1) =
        scale * ENNReal.ofReal 2 ^ k := by
    rw [formula (zeroCenter k) 1 zero_lt_one]
    simp [zeroCenter]
  refine ⟨formula center r hr, ?_⟩
  rw [formula center r hr, hunit,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  ac_rfl
