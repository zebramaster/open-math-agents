import OMAStatements.S_mo_445570

/-!
# A path-space replacement estimate for martingale arrays

Source: https://mathoverflow.net/questions/445570
Credit: @zebramaster

At step i, all other coordinates in the hybrid path depend only on the
past row and future comparison increments. The conditional moment
identities eliminate the linear Taylor terms and expose the full
variance mismatch. Summing the truncated errors compares the two polygons.
The oscillation estimate then replaces the Brownian polygon by its path.
With bridge reflection, symmetric midpoint cancellation gives a quadratic
error. We remove the cubic part of the midpoint bound by dyadic refinement.
-/

open MeasureTheory Finset ProbabilityTheory
noncomputable section

namespace OMA.S_mo_445570

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem poly_cont (n : ℕ) (t : ℕ → Time) : Continuous (polygon n t) := by
  unfold polygon
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

private theorem ramp_le (t : ℕ → Time) (i : ℕ) : ‖ramp t i‖ ≤ 1 := by
  apply ((ramp t i).norm_le zero_le_one).mpr
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private def hybrid (n k : ℕ) (X Z : ℕ → Ω → ℝ) (ω : Ω) (j : ℕ) : ℝ :=
  if j < n then (if j < k then X j ω else Z j ω) else 0

private theorem split_poly (n i : ℕ) (hi : i < n) (t : ℕ → Time)
    (z d : ℕ → ℝ) (u : ℝ)
    (hz : ∀ j ∈ range n, z j = d j + if j = i then u else 0) :
    polygon n t z = polygon n t d + u • ramp t i := by
  calc
    _ = ∑ j ∈ range n, (d j • ramp t j + if j = i then u • ramp t j else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [hz j hj, add_smul]
      split <;> simp
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr hi)]
      rfl

private theorem hyb_meas (n k : ℕ) (X Z : ℕ → Ω → ℝ)
    (hx : ∀ j < n, Measurable (X j)) (hz : ∀ j < n, Measurable (Z j)) :
    Measurable (hybrid n k X Z) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j < n
  · by_cases h : j < k
    · simpa [hybrid, hj, h] using hx j hj
    · simpa [hybrid, hj, h] using hz j hj
  · simp [hybrid, hj, measurable_const]

private theorem others_meas (n i : ℕ) (hi : i < n) (X Z : ℕ → Ω → ℝ)
    (hx : ∀ j < n, Measurable (X j)) (hz : ∀ j < n, Measurable (Z j)) :
    Measurable (others n i X Z) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j < i
  · simpa [others, hj] using hx j (lt_trans hj hi)
  · by_cases hk : i < j ∧ j < n
    · simpa only [others, if_neg hj, if_pos hk] using hz j hk.2
    · simp only [others, if_neg hj, if_neg hk]
      exact measurable_const

private theorem bounded_int {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hb : ∃ c, ∀ ω, |f ω| ≤ c) : Integrable f μ := by
  obtain ⟨c, hc⟩ := hb
  exact (integrable_const c).mono' hf
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hc ω)

variable {h : Path → ℝ} {L C₂ C₃ : ℝ}

private theorem rem_le (hh : SmoothTest h L C₂ C₃) {r w : Path} (hr : ‖r‖ ≤ 1)
    {a b s : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ C₂)
    (hs : |h (w + s • r) - h w - a * s - b * s ^ 2| ≤ C₃ * |s| ^ 3) :
    |h (w + s • r) - h w - a * s - b * s ^ 2| ≤ d L C₂ C₃ s := by
  refine le_min hs ?_
  have ht := hh.lip (w + s • r) w
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at ht
  have hu : |h (w + s • r) - h w| ≤ L * |s| :=
    ht.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg s) hr) hh.nonneg)
  have hv : |a * s| ≤ L * |s| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hw : |b * s ^ 2| ≤ C₂ * s ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  calc
    _ ≤ |h (w + s • r) - h w - a * s| + |b * s ^ 2| := abs_sub _ _
    _ ≤ (L * |s| + L * |s|) + C₂ * s ^ 2 :=
      add_le_add ((abs_sub _ _).trans (add_le_add hu hv)) hw
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
private theorem d_int (hh : SmoothTest h L C₂ C₃) {U : Ω → ℝ}
    (hu : Integrable U μ) (hu2 : Integrable (fun ω => U ω ^ 2) μ) :
    Integrable (fun ω => d L C₂ C₃ (U ω)) μ := by
  have hd : Continuous (d L C₂ C₃) := by unfold d; fun_prop
  refine ((hu.abs.const_mul (2 * L)).add (hu2.const_mul C₂)).mono'
    (hd.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro ω
  have hn : 0 ≤ d L C₂ C₃ (U ω) :=
    le_min (mul_nonneg hh.nonneg₃ (pow_nonneg (abs_nonneg _) _))
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh.nonneg) (abs_nonneg _))
        (mul_nonneg hh.nonneg₂ (sq_nonneg _)))
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact min_le_right _ _

omit [IsProbabilityMeasure μ] in
private theorem weighted_int {D : Ω → ℕ → ℝ} (hd : Measurable D)
    {f : (ℕ → ℝ) → ℝ} (hf : Continuous f) {k : ℝ} (hb : ∀ z, |f z| ≤ k)
    {U : Ω → ℝ} (hu : Integrable U μ) :
    Integrable (fun ω => f (D ω) * U ω) μ := by
  refine hu.bdd_mul (c := k) (hf.measurable.comp hd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  exact (Real.norm_eq_abs _).trans_le (hb _)

/-- Compare the integral of a single replacement with its quadratic approximation.
The test functions a,b depend on the unaltered coordinates only. -/
private theorem one_side (hh : SmoothTest h L C₂ C₃)
    {D : Ω → ℕ → ℝ} (hd : Measurable D) {U V : Ω → ℝ}
    (hm : Moments μ D U V) (p : (ℕ → ℝ) → Path) (hp : Continuous p)
    (r : Path) (hr : ‖r‖ ≤ 1) (a b : Path → ℝ)
    (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ w, |a w| ≤ L) (hb : ∀ w, |b w| ≤ C₂)
    (ht : ∀ w : Path, ∀ s : ℝ,
        |h (w + s • r) - h w - a w * s - b w * s ^ 2| ≤ C₃ * |s| ^ 3)
    (hy : Integrable (fun ω => h (p (D ω) + U ω • r)) μ) :
    |(∫ ω, h (p (D ω) + U ω • r) ∂μ) - (∫ ω, h (p (D ω)) ∂μ) -
      ∫ ω, b (p (D ω)) * V ω ∂μ| ≤ ∫ ω, d L C₂ C₃ (U ω) ∂μ := by
  obtain ⟨hu, hu2, hw⟩ := hm
  have hz : Integrable (fun ω => h (p (D ω))) μ := by
    apply bounded_int (((hh.cont.comp hp).measurable.comp hd).aestronglyMeasurable)
    obtain ⟨c, hc⟩ := hh.bounded
    exact ⟨c, fun ω => hc _⟩
  have a0 := (hw (a ∘ p) (ca.comp hp) ⟨L, fun z => ha _⟩).1
  have b2 := (hw (b ∘ p) (cb.comp hp) ⟨C₂, fun z => hb _⟩).2
  have ia := weighted_int hd (ca.comp hp) (fun z => ha _) hu
  have ib := weighted_int hd (cb.comp hp) (fun z => hb _) hu2
  have aux : ‖∫ ω, h (p (D ω) + U ω • r) - h (p (D ω)) -
      (a ∘ p) (D ω) * U ω - (b ∘ p) (D ω) * U ω ^ 2 ∂μ‖ ≤
      ∫ ω, d L C₂ C₃ (U ω) ∂μ := by
    refine norm_integral_le_of_norm_le (d_int hh hu hu2) (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs]
    exact rem_le hh hr (ha _) (hb _) (ht _ _)
  rw [integral_sub ((hy.sub' hz).sub' ia) ib, integral_sub (hy.sub' hz) ia,
    integral_sub hy hz, a0, b2, sub_zero, Real.norm_eq_abs] at aux
  exact aux

omit [IsProbabilityMeasure μ] in
private theorem variance_term {D : Ω → ℕ → ℝ} (hd : Measurable D)
    {f : (ℕ → ℝ) → ℝ} (hf : Continuous f) (hb : ∀ z, |f z| ≤ C₂)
    {U V : Ω → ℝ} (hu : Integrable U μ) (hv : Integrable V μ) :
    |(∫ ω, f (D ω) * U ω ∂μ) - ∫ ω, f (D ω) * V ω ∂μ| ≤
      C₂ * ∫ ω, |U ω - V ω| ∂μ := by
  rw [← integral_sub (weighted_int hd hf hb hu) (weighted_int hd hf hb hv),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hu.sub' hv).abs).const_mul C₂)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

private theorem combine_errors {x y z u v a b c : ℝ}
    (hx : |x - z - u| ≤ a) (hy : |y - z - v| ≤ b) (hv : |u - v| ≤ c) :
    |x - y| ≤ c + (a + b) := by
  calc
    _ = |(u - v) + ((x - z - u) - (y - z - v))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hv ((abs_sub _ _).trans (add_le_add hx hy)))

variable {n : ℕ} {t : ℕ → Time} {X V : ℕ → Ω → ℝ} {W : Ω → Path} {R : Ω → ℝ}

private theorem hyb_int (hr : Row μ n t X V W R) (hh : SmoothTest h L C₂ C₃)
    (i : ℕ) :
    Integrable (fun ω => h (polygon n t (hybrid n i X (Y t W) ω))) μ := by
  have hm := hyb_meas n i X (Y t W) hr.xmeas hr.ymeas
  apply bounded_int (((hh.cont.comp (poly_cont n t)).measurable.comp hm).aestronglyMeasurable)
  obtain ⟨c, hc⟩ := hh.bounded
  exact ⟨c, fun ω => hc _⟩

omit [MeasurableSpace Ω] in
private theorem hybrid_right (t : ℕ → Time) (X Z : ℕ → Ω → ℝ)
    (i : ℕ) (hi : i < n) (ω : Ω) :
    polygon n t (hybrid n (i+1) X Z ω) =
      polygon n t (others n i X Z ω) + X i ω • ramp t i := by
  apply split_poly n i hi t
  intro j hj
  have hjn := mem_range.mp hj
  rcases lt_trichotomy j i with hji | he | hij
  · simp [hybrid, others, hjn, hji, hji.ne, Nat.lt_succ_of_lt hji]
  · subst j
    simp [hybrid, others, hi]
  · simp [hybrid, others, hjn, hij, hij.ne', Nat.not_lt.mpr hij, Nat.not_lt.mpr hij.le]

omit [MeasurableSpace Ω] in
private theorem hybrid_left (t : ℕ → Time) (X Z : ℕ → Ω → ℝ)
    (i : ℕ) (hi : i < n) (ω : Ω) :
    polygon n t (hybrid n i X Z ω) =
      polygon n t (others n i X Z ω) + Z i ω • ramp t i := by
  apply split_poly n i hi t
  intro j hj
  have hjn := mem_range.mp hj
  rcases lt_trichotomy j i with hji | he | hij
  · simp [hybrid, others, hjn, hji, hji.ne]
  · subst j
    simp [hybrid, others, hi]
  · simp [hybrid, others, hjn, hij, hij.ne', Nat.not_lt.mpr hij.le]

private theorem one_switch (hr : Row μ n t X V W R) (hh : SmoothTest h L C₂ C₃)
    (i : ℕ) (hi : i < n) :
    |(∫ ω, h (polygon n t (hybrid n (i+1) X (Y t W) ω)) ∂μ) -
      ∫ ω, h (polygon n t (hybrid n i X (Y t W) ω)) ∂μ| ≤
      C₂ * (∫ ω, |V i ω - step t i| ∂μ) +
      ((∫ ω, d L C₂ C₃ (X i ω) ∂μ) + ∫ ω, d L C₂ C₃ (Y t W i ω) ∂μ) := by
  obtain ⟨a, b, ca, cb, ha, hb, ht⟩ := hh.taylor (ramp t i) (ramp_le t i)
  have hd := others_meas n i hi X (Y t W) hr.xmeas hr.ymeas
  have ix := hyb_int hr hh (i+1)
  have iy := hyb_int hr hh i
  simp only [hybrid_right t X _ i hi] at ix
  simp only [hybrid_left t X _ i hi] at iy
  have bx := one_side hh hd (hr.xmom i hi) _ (poly_cont n t)
    _ (ramp_le t i) a b ca cb ha hb ht ix
  have by' := one_side hh hd (hr.ymom i hi) _ (poly_cont n t)
    _ (ramp_le t i) a b ca cb ha hb ht iy
  have bv := variance_term hd (cb.comp (poly_cont n t)) (fun z => hb _)
    (hr.vint i hi) (integrable_const (step t i))
  simp only [hybrid_right t X _ i hi, hybrid_left t X _ i hi]
  exact combine_errors bx by' bv

omit [MeasurableSpace Ω] in
private theorem begin_hybrid (n : ℕ) (t : ℕ → Time) (X Z : ℕ → Ω → ℝ) (ω : Ω) :
    polygon n t (hybrid n 0 X Z ω) = polygon n t (fun i => Z i ω) := by
  apply sum_congr rfl
  intro j hj
  simp [hybrid, mem_range.mp hj]

omit [MeasurableSpace Ω] in
private theorem end_hybrid (n : ℕ) (t : ℕ → Time) (X Z : ℕ → Ω → ℝ) (ω : Ω) :
    polygon n t (hybrid n n X Z ω) = polygon n t (fun i => X i ω) := by
  apply sum_congr rfl
  intro j hj
  simp only [hybrid, if_pos (mem_range.mp hj)]

private theorem brown_poly_int (hr : Row μ n t X V W R) (hh : SmoothTest h L C₂ C₃) :
    Integrable (fun ω => h (polygon n t (fun i => Y t W i ω))) μ := by
  simpa only [begin_hybrid] using hyb_int hr hh 0

private theorem brown_int (hr : Row μ n t X V W R) (hh : SmoothTest h L C₂ C₃) :
    Integrable (fun ω => h (W ω)) μ := by
  apply bounded_int ((hh.cont.comp_stronglyMeasurable hr.sample).aestronglyMeasurable)
  obtain ⟨c, hc⟩ := hh.bounded
  exact ⟨c, fun ω => hc _⟩

private theorem compare_polygons (hr : Row μ n t X V W R) (hh : SmoothTest h L C₂ C₃) :
    |(∫ ω, h (polygon n t (fun i => X i ω)) ∂μ) -
      ∫ ω, h (polygon n t (fun i => Y t W i ω)) ∂μ| ≤
      ∑ i ∈ range n, (C₂ * (∫ ω, |V i ω - step t i| ∂μ) +
        ((∫ ω, d L C₂ C₃ (X i ω) ∂μ) + ∫ ω, d L C₂ C₃ (Y t W i ω) ∂μ)) := by
  let F (k : ℕ) := ∫ ω, h (polygon n t (hybrid n k X (Y t W) ω)) ∂μ
  have hsum : |F n - F 0| ≤
      ∑ i ∈ range n, (C₂ * (∫ ω, |V i ω - step t i| ∂μ) +
        ((∫ ω, d L C₂ C₃ (X i ω) ∂μ) + ∫ ω, d L C₂ C₃ (Y t W i ω) ∂μ)) := by
    rw [← sum_range_sub F n]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    exact one_switch hr hh i (mem_range.mp hi)
  simpa only [F, end_hybrid, begin_hybrid] using hsum

-- An interpolated path stays within its maximum cell oscillation.
private theorem interp_error (n : ℕ) (t : ℕ → Time) (w : Path) (R : ℝ)
    (h0 : (t 0 : ℝ) = 0) (hn : (t n : ℝ) = 1)
    (ht : ∀ i < n, t i < t (i+1)) (hw : w (t 0) = 0) (hR : 0 ≤ R)
    (hmod : ∀ i < n, ∀ s u : Time, s ∈ Set.Icc (t i) (t (i+1)) →
      u ∈ Set.Icc (t i) (t (i+1)) → |w s - w u| ≤ R) :
    ‖(∑ i ∈ range n, (w (t (i+1)) - w (t i)) • ramp t i) - w‖ ≤ R := by
  apply (ContinuousMap.norm_le _ hR).mpr
  intro s
  simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, Real.norm_eq_abs]
  let f (i : ℕ) := (w (t (i+1)) - w (t i)) * ramp t i s
  have aux (j : ℕ) (hj : j ≤ n) :
      (t j ≤ s → ∑ i ∈ range j, f i = w (t j)) ∧
      (s ≤ t j → |(∑ i ∈ range j, f i) - w s| ≤ R) := by
    induction j with
    | zero =>
      have hmin : t 0 ≤ s := show (t 0 : ℝ) ≤ (s : ℝ) by rw [h0]; exact s.property.1
      refine ⟨fun _ => by simp [hw], fun hs => ?_⟩
      rw [le_antisymm hs hmin]
      simpa [hw] using hR
    | succ j ih =>
      obtain ⟨ih₁, ih₂⟩ := ih (Nat.le_of_succ_le hj)
      have hlt := ht j hj
      have hp : 0 < step t j := sub_pos.mpr hlt
      rw [sum_range_succ]
      constructor
      · intro hs
        have he : ramp t j s = 1 := by
          have h1 : 1 ≤ ((s : ℝ) - (t j : ℝ)) / step t j :=
            (one_le_div hp).mpr (sub_le_sub (show (t (j+1) : ℝ) ≤ (s : ℝ) from hs) le_rfl)
          simp [ramp, min_eq_left h1]
        rw [ih₁ (hlt.le.trans hs)]
        dsimp only [f]
        rw [he, mul_one]
        linarith
      · intro hs
        by_cases h : s ≤ t j
        · have he : ramp t j s = 0 := by
            have h1 : ((s : ℝ) - (t j : ℝ)) / step t j ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
            exact max_eq_left ((min_le_right _ _).trans h1)
          change |(∑ i ∈ range j, f i) + (w (t (j+1)) - w (t j)) * ramp t j s - w s| ≤ R
          rw [he, mul_zero, add_zero]
          exact ih₂ h
        · have hl := (lt_of_not_ge h).le
          have h₁ := abs_le.mp (hmod j hj (t j) s ⟨le_rfl, hlt.le⟩ ⟨hl, hs⟩)
          have h₂ := abs_le.mp (hmod j hj (t (j+1)) s ⟨hlt.le, le_rfl⟩ ⟨hl, hs⟩)
          have hpos : 0 ≤ ramp t j s := le_max_left _ _
          have hone : 0 ≤ 1 - ramp t j s :=
            sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
          rw [ih₁ hl, abs_le]
          dsimp only [f]
          constructor
          · linarith only [mul_le_mul_of_nonneg_left h₁.1 hone,
              mul_le_mul_of_nonneg_left h₂.1 hpos]
          · linarith only [mul_le_mul_of_nonneg_left h₁.2 hone,
              mul_le_mul_of_nonneg_left h₂.2 hpos]
  exact (aux n le_rfl).2 (show (s : ℝ) ≤ (t n : ℝ) by rw [hn]; exact s.property.2)


private theorem brown_error (hr : Row μ n t X V W R) (hh : SmoothTest h L C₂ C₃) :
    |(∫ ω, h (polygon n t (fun i => Y t W i ω)) ∂μ) - ∫ ω, h (W ω) ∂μ| ≤
      L * ∫ ω, R ω ∂μ := by
  rw [← integral_sub (brown_poly_int hr hh) (brown_int hr hh),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hr.rint.const_mul L) ((hr.zero.and hr.osc).mono ?_)
  intro ω hω
  rw [Real.norm_eq_abs]
  exact (hh.lip _ _).trans (mul_le_mul_of_nonneg_left
    (interp_error n t (W ω) (R ω) hr.start hr.finish hr.inc hω.1 hω.2.1 hω.2.2)
    hh.nonneg)


private theorem midpoint_bound {h : Path → ℝ} {L C₂ C₃ : ℝ}
    (hh : SmoothTest h L C₂ C₃) (x v : Path) :
    |h (x + v) + h (x - v) - 2 * h x| ≤ 2 * C₂ * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv, two_mul]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let r : Path := ‖v‖⁻¹ • v
  have hr : ‖r‖ ≤ 1 := by
    dsimp [r]
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ hv'.ne']
  obtain ⟨a, b, _, _, _, hb, ht⟩ := hh.taylor r hr
  have aux : ∀ k : ℕ, ∀ w : Path, ∀ s : ℝ, 0 ≤ s →
      |h (w + s • r) + h (w - s • r) - 2 * h w| ≤
        2 * C₂ * s ^ 2 + (1 / 2 : ℝ) ^ k * (2 * C₃ * s ^ 3) := by
    intro k
    induction k with
    | zero =>
      intro w s hs
      have hp := ht w s
      have hm := ht w (-s)
      rw [abs_of_nonneg hs, abs_le] at hp
      rw [neg_smul, ← sub_eq_add_neg, abs_neg, abs_of_nonneg hs, abs_le] at hm
      have hb' := abs_le.mp (hb w)
      have hu := mul_le_mul_of_nonneg_right hb'.2 (sq_nonneg s)
      have hl := mul_le_mul_of_nonneg_right hb'.1 (sq_nonneg s)
      rw [pow_zero, abs_le]
      constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2, hu, hl]
    | succ k ih =>
      intro w s hs
      have hhalf : 0 ≤ s / 2 := by linarith
      have hd : (s / 2) • r + (s / 2) • r = s • r := by
        rw [← add_smul, add_halves]
      have hp := ih (w + (s / 2) • r) (s / 2) hhalf
      have hm := ih (w - (s / 2) • r) (s / 2) hhalf
      have hz := abs_le.mp (ih w (s / 2) hhalf)
      rw [add_assoc, hd, add_sub_cancel_right, abs_le] at hp
      rw [sub_add_cancel, sub_sub, hd, abs_le] at hm
      rw [pow_succ (1 / 2 : ℝ) k, abs_le]
      constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2, hz.1, hz.2]
  have hr' : ‖v‖ • r = v := smul_inv_smul₀ hv'.ne' v
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by linarith) (show (1 / 2 : ℝ) < 1 by linarith)
  have hlim := (tendsto_const_nhds (x := 2 * C₂ * ‖v‖ ^ 2)).add
    (htend.mul_const (2 * C₃ * ‖v‖ ^ 3))
  have hle := ge_of_tendsto' hlim (fun k => aux k x ‖v‖ hv'.le)
  simpa only [hr', zero_mul, add_zero] using hle


omit [IsProbabilityMeasure μ] in
private theorem bridge_error (hr : Row μ n t X V W R) (hh : SmoothTest h L C₂ C₃)
    (hs : BridgeSymmetry μ n t W) (hi : Integrable (fun ω => R ω ^ 2) μ)
    (mid : ∀ x v : Path, |h (x + v) + h (x - v) - 2 * h x| ≤ 2 * C₂ * ‖v‖ ^ 2)
    (hpint : Integrable (fun ω => h (polygon n t (fun i => Y t W i ω))) μ)
    (hwint : Integrable (fun ω => h (W ω)) μ) :
    |(∫ ω, h (polygon n t (fun i => Y t W i ω)) ∂μ) - ∫ ω, h (W ω) ∂μ| ≤
      C₂ * ∫ ω, R ω ^ 2 ∂μ := by
  let _ : MeasurableSpace Path := borel Path
  let _ : BorelSpace Path := ⟨rfl⟩
  let p (ω : Ω) := polygon n t (fun i => Y t W i ω)
  let b (ω : Ω) := p ω - (W ω - p ω)
  have hb : IdentDistrib b W μ μ := hs
  have he : IdentDistrib (fun ω => h (b ω)) (fun ω => h (W ω)) μ μ := hb.comp hh.cont.measurable
  have hib := he.integrable_iff.mpr hwint
  let g (ω : Ω) := h (W ω) + h (b ω) - 2 * h (p ω)
  have hg : Integrable g μ := (hwint.add hib).sub (hpint.const_mul 2)
  have hbound : (∫ ω, |g ω| ∂μ) ≤ ∫ ω, (2 * C₂) * R ω ^ 2 ∂μ := by
    apply integral_mono_ae hg.abs (hi.const_mul _)
    filter_upwards [hr.zero, hr.osc] with ω hz hos
    have ha : ‖W ω - p ω‖ ≤ R ω := by
      rw [norm_sub_rev]
      exact interp_error n t (W ω) (R ω) hr.start hr.finish hr.inc hz hos.1 hos.2
    have hm := mid (p ω) (W ω - p ω)
    rw [add_sub_cancel] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ha 2) (mul_nonneg (by norm_num) hh.nonneg₂))
  rw [integral_const_mul] at hbound
  have htot : |∫ ω, g ω ∂μ| ≤ (2 * C₂) * ∫ ω, R ω ^ 2 ∂μ :=
    (abs_integral_le_integral_abs).trans hbound
  change |∫ ω, h (W ω) + h (b ω) - 2 * h (p ω) ∂μ| ≤ _ at htot
  have hj : Integrable (fun ω => h (W ω) + h (b ω)) μ := hwint.add hib
  have hk : Integrable (fun ω => 2 * h (p ω)) μ := hpint.const_mul 2
  rw [integral_sub hj hk,
    integral_add hwint hib, integral_const_mul, he.integral_eq] at htot
  change |(∫ ω, h (p ω) ∂μ) - ∫ ω, h (W ω) ∂μ| ≤ _
  rw [abs_le] at htot ⊢
  constructor <;> linarith

-- A fourth-moment control on the maximum cell oscillation suffices.
private theorem osc_rate {K : ℝ} (hk : 0 ≤ K)
    (h₂ : Integrable (fun ω => R ω ^ 2) μ) (h₄ : Integrable (fun ω => R ω ^ 4) μ)
    (hb : (n : ℝ) * (∫ ω, R ω ^ 4 ∂μ) ≤ K ^ 2) :
    Real.sqrt n * (∫ ω, R ω ^ 2 ∂μ) ≤ K := by
  let m := ∫ ω, R ω ^ 2 ∂μ
  have hi : Integrable (fun ω => 2 * m * R ω ^ 2) μ := h₂.const_mul _
  have hn : 0 ≤ ∫ ω, (R ω ^ 4 - 2 * m * R ω ^ 2) + m ^ 2 ∂μ := by
    apply integral_nonneg
    intro ω
    change 0 ≤ R ω ^ 4 - 2 * m * R ω ^ 2 + m ^ 2
    nlinarith [sq_nonneg (R ω ^ 2 - m)]
  have hj : Integrable (fun ω => R ω ^ 4 - 2 * m * R ω ^ 2) μ := h₄.sub hi
  rw [integral_add hj (integrable_const _), integral_sub h₄ hi,
    integral_const_mul, integral_const] at hn
  simp only [probReal_univ, one_smul] at hn
  have hs : m ^ 2 ≤ ∫ ω, R ω ^ 4 ∂μ := by
    change 0 ≤ (∫ ω, R ω ^ 4 ∂μ) - 2 * m * m + m ^ 2 at hn
    linarith
  have ht : (Real.sqrt n * m) ^ 2 ≤ K ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans hb
  exact le_of_sq_le_sq ht hk

omit [IsProbabilityMeasure μ] in
private theorem cubic_cap (hh : SmoothTest h L C₂ C₃)
    {U : Ω → ℝ} (hu : Integrable U μ) (hu₂ : Integrable (fun ω => U ω ^ 2) μ)
    (hu₃ : Integrable (fun ω => |U ω| ^ 3) μ) :
    (∫ ω, d L C₂ C₃ (U ω) ∂μ) ≤ C₃ * ∫ ω, |U ω| ^ 3 ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (d_int hh hu hu₂) (hu₃.const_mul _) fun _ => min_le_left _ _

end OMA.S_mo_445570

open OMA.S_mo_445570

theorem OMA.solution : type_of% @OMA.S_mo_445570.main := by
  intro Ω _ μ _ n t X V W R hr h L C₂ C₃ hh gap err
  refine ⟨(abs_sub_le _ _ _).trans (add_le_add (compare_polygons hr hh) (brown_error hr hh)), ?_⟩
  intro hs hi
  have hbridge := bridge_error hr hh hs hi (midpoint_bound hh)
    (brown_poly_int hr hh) (brown_int hr hh)
  have hq : gap ≤ err + C₂ * ∫ ω, R ω ^ 2 ∂μ :=
    (abs_sub_le _ _ _).trans (add_le_add (compare_polygons hr hh) hbridge)
  refine ⟨hq, ?_⟩
  intro A B K hk h₄ hr₄ hm
  have hn : 0 < n := by
    by_contra! hh0
    have he := hr.finish
    rw [Nat.eq_zero_of_le_zero hh0, hr.start] at he
    exact zero_ne_one he
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsn := Real.sqrt_pos.mpr hnr
  have he : Real.sqrt n * err ≤ C₂ * A + C₃ * B := by
    dsimp only [err]
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ range n, (C₂ * A + C₃ * B) / (n : ℝ) := by
        refine Finset.sum_le_sum fun i him => ?_
        have hi' := mem_range.mp him
        obtain ⟨hx, hy, hv, hxy⟩ := hm i hi'
        obtain ⟨hx₁, hx₂, _⟩ := hr.xmom i hi'
        obtain ⟨hy₁, hy₂, _⟩ := hr.ymom i hi'
        have hc := add_le_add (cubic_cap hh hx₁ hx₂ hx) (cubic_cap hh hy₁ hy₂ hy)
        rw [← mul_add] at hc
        apply (le_div_iff₀ hnr).mpr
        have hu := mul_le_mul_of_nonneg_left hc (mul_pos hnr hsn).le
        have hv' := mul_le_mul_of_nonneg_left hv hh.nonneg₂
        have hxy' := mul_le_mul_of_nonneg_left hxy hh.nonneg₃
        linarith only [hu, hv', hxy']
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hnr.ne']
  apply (le_div_iff₀ hsn).mpr
  have hp := mul_le_mul_of_nonneg_left hq hsn.le
  have hmom := mul_le_mul_of_nonneg_left (osc_rate hk hi h₄ hr₄) hh.nonneg₂
  linarith only [hp, he, hmom]
