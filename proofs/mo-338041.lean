import OMAStatements.S_mo_338041
import Mathlib

-- Source: https://mathoverflow.net/questions/338041
-- At a maximum of squared distance, the two coordinate accelerations
-- have strictly negative radial components.

open Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_338041

private theorem second_order_max_bound
    (f g : ℝ → ℝ) (d : ℝ)
    (hmax : IsLocalMax f 0)
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t)
    (hd : HasDerivAt g d 0) :
    d ≤ 0 := by
  have hg0 : g 0 = 0 :=
    hmax.hasDerivAt_eq_zero hg.self_of_nhds
  by_contra! hpos
  have hs : Tendsto (slope g 0) (𝓝[≠] (0 : ℝ)) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hsl : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope g 0 t :=
    hs.eventually (lt_mem_nhds hpos)
  have hright : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → 0 < g t := by
    filter_upwards [eventually_nhdsWithin_iff.mp hsl] with t ht hpt
    have h := ht (show t ∈ ({0} : Set ℝ)ᶜ from hpt.ne')
    rw [slope_def_field, hg0, sub_zero, sub_zero] at h
    exact (div_pos_iff_of_pos_right hpt).mp h
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      f t ≤ f 0 ∧ HasDerivAt f (g t) t ∧ (0 < t → 0 < g t) := by
    exact hmax.and (hg.and hright)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  let b := ε / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hI : ∀ t ∈ Icc (0 : ℝ) b,
      f t ≤ f 0 ∧ HasDerivAt f (g t) t ∧ (0 < t → 0 < g t) := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (by dsimp [b]; linarith)
  have hc : ContinuousOn f (Icc 0 b) := by
    intro t ht
    exact (hI t ht).2.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 b) := by
    intro t ht
    exact (hI t ⟨ht.1.le, ht.2.le⟩).2.1.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope f hb hc hdiff
  have ht' := hI t ⟨ht.1.le, ht.2.le⟩
  have hgt : 0 < g t := ht'.2.2 ht.1
  have hfb : f b ≤ f 0 := (hI b ⟨hb.le, le_rfl⟩).1
  rw [ht'.2.1.deriv, sub_zero] at heq
  have hnonpos : (f b - f 0) / b ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfb) hb.le
  linarith

private theorem radial_acceleration_bound
    (c : ℝ → Space) (p : Space)
    (hc : ContDiffAt ℝ 2 c 0)
    (hcp : c 0 = p)
    (hu : ‖deriv c 0‖ = 1)
    (hm : IsLocalMax (fun t => ⟪c t, c t⟫) 0) :
    ⟪p, deriv c 0⟫ = 0 ∧ ⟪p, deriv (deriv c) 0⟫ ≤ -1 := by
  let f : ℝ → ℝ := fun t => ⟪c t, c t⟫
  let g : ℝ → ℝ := fun t =>
    ⟪deriv c t, c t⟫ + ⟪c t, deriv c t⟫
  have hc' : ContDiffAt ℝ 1 (deriv c) 0 := by
    exact hc.derivWithin (by norm_num)
  have hdc : HasDerivAt c (deriv c 0) 0 :=
    (hc.differentiableAt (by norm_num)).hasDerivAt
  have hddc : HasDerivAt (deriv c) (deriv (deriv c) 0) 0 :=
    (hc'.differentiableAt (by norm_num)).hasDerivAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ c t := by
    filter_upwards [hc.eventually (by simp)] with t ht
    exact ht.differentiableAt (by norm_num)
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t := by
    filter_upwards [hnear] with t ht
    dsimp [f, g]
    simpa only [add_comm] using (ht.hasDerivAt.inner ℝ ht.hasDerivAt)
  have hg0 : g 0 = 0 :=
    hm.hasDerivAt_eq_zero hg.self_of_nhds
  have hrad : ⟪p, deriv c 0⟫ = 0 := by
    dsimp [g] at hg0
    rw [hcp, real_inner_comm p (deriv c 0)] at hg0
    linarith
  have hd : HasDerivAt g
      ((⟪deriv (deriv c) 0, c 0⟫ + ⟪deriv c 0, deriv c 0⟫) +
       (⟪deriv c 0, deriv c 0⟫ + ⟪c 0, deriv (deriv c) 0⟫)) 0 := by
    dsimp [g]
    simpa only [add_comm, add_left_comm, add_assoc] using!
      (hddc.inner ℝ hdc).add (hdc.inner ℝ hddc)
  have hbound := second_order_max_bound f g _ hm hg hd
  rw [hcp, real_inner_comm p (deriv (deriv c) 0),
      real_inner_self_eq_norm_sq, hu] at hbound
  exact ⟨hrad, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_338041.main := by
  rintro ⟨s, hs, hcompact, hsurface⟩
  have hcont : Continuous (fun x : Space => ⟪x, x⟫) :=
    continuous_id.inner continuous_id
  obtain ⟨p, hp, hmax⟩ :=
    hcompact.exists_isMaxOn hs hcont.continuousOn
  obtain ⟨U, V, X, hU, hzero, _, _, hXp, _, himage,
    hX, _, htan⟩ := hsurface p hp
  dsimp only at htan
  obtain ⟨hu, hv, _, a, b, hab⟩ := htan
  have hX0 : ContDiffAt ℝ 2 X (0, 0) :=
    hX.contDiffAt (hU.mem_nhds hzero)
  have hcurve :
      ∀ γ : ℝ → ℝ × ℝ, ContDiff ℝ 2 γ → γ 0 = (0, 0) →
        ContDiffAt ℝ 2 (X ∘ γ) 0 ∧
        IsLocalMax (fun t => ⟪X (γ t), X (γ t)⟫) 0 := by
    intro γ hγ hγ0
    constructor
    · have hx : ContDiffAt ℝ 2 X (γ 0) := by
        rw [hγ0]
        exact hX0
      exact hx.comp 0 hγ.contDiffAt
    · have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
        hγ.continuous.continuousAt.eventually
          (hU.mem_nhds (by rw [hγ0]; exact hzero))
      change ∀ᶠ t in 𝓝 (0 : ℝ),
        ⟪X (γ t), X (γ t)⟫ ≤ ⟪X (γ 0), X (γ 0)⟫
      filter_upwards [hmem] with t ht
      have him : X (γ t) ∈ X '' U := ⟨γ t, ht, rfl⟩
      rw [himage] at him
      rw [hγ0, hXp]
      exact hmax him.1
  obtain ⟨hc₁, hm₁⟩ :=
    hcurve (fun t => (t, 0)) (contDiff_id.prodMk contDiff_const) rfl
  obtain ⟨hc₂, hm₂⟩ :=
    hcurve (fun t => (0, t)) (contDiff_const.prodMk contDiff_id) rfl
  obtain ⟨hr₁, ha₁⟩ :=
    radial_acceleration_bound (firstCurve X) p hc₁ hXp hu hm₁
  obtain ⟨hr₂, ha₂⟩ :=
    radial_acceleration_bound (secondCurve X) p hc₂ hXp hv hm₂
  have heq := congrArg (fun w : Space => ⟪p, w⟫) hab
  rw [inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hr₁, hr₂] at heq
  linarith
