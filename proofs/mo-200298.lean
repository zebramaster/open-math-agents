import OMAStatements.S_mo_200298
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Source: https://mathoverflow.net/questions/200298
-- Credit: @zebramaster (Lean proof)
-- P. Thomas Fletcher, Geodesic Regression on Riemannian Manifolds, §3.1.

open OMA.S_mo_200298

open Filter Topology

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Y : Type} [MetricSpace Y]

-- A one-sided upper bound on distance gives an upper bound on the derivative
-- of half squared distance, even when the initial distance is zero.
private theorem ray_bound (c : E → Y) (z h g : E) (y : Y) (b : ℝ)
    (hg : HasGradientAt (fun u => dist (c u) y ^ 2 / 2) g z)
    (hupper : ∀ᶠ t : ℝ in 𝓝[>] 0,
      dist (c (z + t • h)) y ≤ dist (c z) y + t * b) :
    inner ℝ g h ≤ dist (c z) y * b := by
  let d := dist (c z) y
  have hpath : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add z)
  have hleft : HasDerivAt (fun t : ℝ => dist (c (z + t • h)) y ^ 2 / 2)
      (inner ℝ g h) 0 := by
    have hg' : HasGradientAt (fun u => dist (c u) y ^ 2 / 2) g (z + (0:ℝ) • h) := by
      simpa using hg
    exact hg'.hasFDerivAt.comp_hasDerivAt 0 hpath
  have hright : HasDerivAt (fun t : ℝ => (d + t * b) ^ 2 / 2) (d * b) 0 := by
    convert ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add d).pow 2).div_const 2 using 1
    all_goals first | rfl | ring
  apply le_of_tendsto_of_tendsto hleft.tendsto_slope_zero_right hright.tendsto_slope_zero_right
  filter_upwards [hupper, self_mem_nhdsWithin] with t ht hpos
  have ht0 : 0 < t := hpos
  simp only [zero_add, zero_smul, add_zero, zero_mul, smul_eq_mul, d]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ dist_nonneg ht 2) (by norm_num)) le_rfl) (inv_nonneg.mpr ht0.le)

-- Use the direction of steepest increase and the radial direction separately.
private theorem radial_gradient (c : E → Y) (z r : E) (y : Y)
    (hd : DifferentiableAt ℝ (fun u => dist (c u) y ^ 2 / 2) z)
    (hr : ‖r‖ = dist (c z) y)
    (hs : ∀ h : E, ∀ᶠ t : ℝ in 𝓝[>] 0, dist (c (z + t • h)) (c z) ≤ t * ‖h‖)
    (hm : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (c (z + t • r)) y = (1 - t) * dist (c z) y) :
    HasGradientAt (fun u => dist (c u) y ^ 2 / 2) (-r) z := by
  let g := gradient (fun u => dist (c u) y ^ 2 / 2) z
  have hg : HasGradientAt (fun u => dist (c u) y ^ 2 / 2) g z := hd.hasGradientAt
  have hgg := ray_bound c z g g y ‖g‖ hg (by
    filter_upwards [hs g] with t ht
    exact (dist_triangle _ (c z) y).trans (by linarith))
  have hgr := ray_bound c z r g y (-dist (c z) y) hg (by
    filter_upwards [hm] with t ht
    rw [ht]
    exact le_of_eq (by ring))
  rw [real_inner_self_eq_norm_sq, ← hr] at hgg
  rw [← hr] at hgr
  have hnorm : ‖g‖ ^ 2 ≤ ‖r‖ ^ 2 := by nlinarith [sq_nonneg (‖g‖ - ‖r‖)]
  have hzero : ‖g + r‖ = 0 := by
    have heq := norm_add_sq_real g r
    nlinarith [sq_nonneg ‖g + r‖]
  have hident : g = -r := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hzero)
  rw [← hident]
  exact hg

end

private theorem descent_along_ray
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {F : W → ℝ} {G w : W} (hF : HasGradientAt F G w) (d : W) (hd : inner ℝ G d < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, F (w + t • d) < F w := by
  have hp : HasDerivAt (fun t : ℝ => w + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add w)
  have hF' : HasGradientAt F G (w + (0 : ℝ) • d) := by simpa using hF
  have h : HasDerivAt (fun t : ℝ => F (w + t • d)) (inner ℝ G d) 0 := by
    exact HasFDerivAt.comp_hasDerivAt (l := F) (f := fun t : ℝ => w + t • d)
      (0 : ℝ) hF'.hasFDerivAt hp
  filter_upwards [h.tendsto_slope_zero_right.eventually (gt_mem_nhds hd),
    self_mem_nhdsWithin] with t ht ht0
  have hpos : 0 < t := ht0
  change t⁻¹ • (F (w + (0 + t) • d) - F (w + (0 : ℝ) • d)) < 0 at ht
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  by_contra! hle
  exact ht.not_ge (mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr hle))

private theorem pullback
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : Type} [MetricSpace Y] {n : ℕ} (x : Fin n → ℝ) (y : Fin n → Y)
    (decode : Fin n → E → Y) (expMap : Fin n → E × E → E)
    (A B : Fin n → E →L[ℝ] E) (r : Fin n → E)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (a b : W → E) (w : W) (U V : W →L[ℝ] E)
    (ha : HasFDerivAt a U w) (hb : HasFDerivAt b V w)
    (he : ∀ i, HasFDerivAt (expMap i) ((A i).coprod (B i)) (a w, x i • b w))
    (hl : ∀ i, HasGradientAt (fun z => dist (decode i z) (y i) ^ 2 / 2)
      (-r i) (expMap i (a w, x i • b w))) :
    HasGradientAt (fun s => energy x y decode expMap (a s) (b s))
      (U.adjoint (gp A r) + V.adjoint (gv x B r)) w := by
  let J (i : Fin n) := ((A i).coprod (B i)).comp (U.prod (x i • V))
  let D (i : Fin n) := (InnerProductSpace.toDual ℝ E (-r i)).comp (J i)
  have terms : ∀ i ∈ Finset.univ, HasFDerivAt
      (fun s => dist (decode i (expMap i (a s, x i • b s))) (y i) ^ 2 / 2) (D i) w := by
    intro i _
    have hv : HasFDerivAt (fun s => (a s, x i • b s)) (U.prod (x i • V)) w :=
      ha.prodMk (hb.const_smul (x i))
    exact (hl i).hasFDerivAt.comp w ((he i).comp w hv)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (HasFDerivAt.fun_sum terms).congr_fderiv ?_
  ext h
  simp only [D, J, gp, gv, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, inner_neg_left, sum_inner, real_inner_smul_left,
    map_smul, real_inner_smul_right, Finset.sum_add_distrib, Finset.sum_neg_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_200298.main := by
  intro E _ _ _ Y _ n x y decode expMap p v A B r he hr
  have hl : ∀ i, HasGradientAt (fun z => dist (decode i z) (y i) ^ 2 / 2)
      (-r i) (expMap i (p, x i • v)) := by
    intro i
    obtain ⟨hd, hlen, hs, hm⟩ := hr i
    exact radial_gradient _ _ _ _ hd hlen hs hm
  refine ⟨hl, ?_, ?_, ?_⟩
  · simpa [ContinuousLinearMap.adjoint_id] using pullback x y decode expMap A B r id (fun _ : E => v) p
      (ContinuousLinearMap.id ℝ E) 0 (hasFDerivAt_id p) (hasFDerivAt_const v p) he hl
  · simpa [ContinuousLinearMap.adjoint_id] using pullback x y decode expMap A B r (fun _ : E => p) id v
      0 (ContinuousLinearMap.id ℝ E) (hasFDerivAt_const p v) (hasFDerivAt_id v) he hl
  · intro W _ _ _ a b w U V h₁ h₂ ha hb
    subst p
    subst v
    have g := pullback x y decode expMap A B r a b w U V ha hb he hl
    refine ⟨g, ?_, ?_, ?_⟩
    · intro hm
      apply (InnerProductSpace.toDual ℝ W).injective
      rw [map_zero, ← g.hasFDerivAt.fderiv, hm.fderiv_eq_zero]
    · intro S _ hm d hd
      exact ⟨hm.hasFDerivWithinAt_nonneg g.hasFDerivAt.hasFDerivWithinAt hd,
        fun hn => hm.hasFDerivWithinAt_eq_zero g.hasFDerivAt.hasFDerivWithinAt hd hn⟩
    · intro S d hS hd
      exact hS.and (descent_along_ray g d hd)
