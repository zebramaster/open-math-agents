import OMAStatements.S_mo_209604
import Mathlib

-- Source: https://mathoverflow.net/questions/209604
-- Related construction: https://physics.stackexchange.com/questions/190222

open scoped BigOperators ContDiff
open OMA.S_mo_209604

theorem OMA.solution : type_of% @OMA.S_mo_209604.main := by
  intro n r gamma hgamma
  have hsmooth (f : smoothFields n r) : ContDiff ℝ ∞ f.val :=
    f.property
  have hdiff (f : smoothFields n r) (x : Spacetime n) :
      DifferentiableAt ℝ f.val x :=
    (hsmooth f).differentiable (by simp) x
  have hdirac (f : smoothFields n r) :
      ContDiff ℝ ∞ (diracValue gamma f.val) := by
    have hf : ContDiff ℝ (∞ + 1) f.val := by
      simpa using hsmooth f
    have hd : ContDiff ℝ ∞ (fderiv ℝ f.val) := by
      rw [contDiff_succ_iff_fderiv] at hf
      tauto
    have hterm (i : Fin (n + 1)) :
        ContDiff ℝ ∞ (fun x => gamma i (fderiv ℝ f.val x (axis i))) := by
      have hi : ContDiff ℝ ∞
          (fun x => fderiv ℝ f.val x (axis i)) :=
        hd.clm_apply contDiff_const
      exact ((gamma i).restrictScalars ℝ).contDiff.comp hi
    have hsum (s : Finset (Fin (n + 1))) :
        ContDiff ℝ ∞ (fun x => ∑ i ∈ s, gamma i (fderiv ℝ f.val x (axis i))) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact contDiff_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hterm i).add ih
    exact hsum Finset.univ
  let D : (smoothFields n r) →ₗ[ℂ] (smoothFields n r) :=
    { toFun := fun f => ⟨diracValue gamma f.val, hdirac f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        change diracValue gamma (f.val + g.val) x =
          diracValue gamma f.val x + diracValue gamma g.val x
        unfold diracValue
        rw [((hdiff f x).hasFDerivAt.add
          (hdiff g x).hasFDerivAt).fderiv]
        simp only [add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext x
        change diracValue gamma (c • f.val) x =
          c • diracValue gamma f.val x
        unfold diracValue
        rw [((hdiff f x).hasFDerivAt.const_smul c).fderiv]
        simp only [smul_apply, map_smul, Finset.smul_sum] }
  have hD (f : smoothFields n r) (x : Spacetime n) :
      (D f).val x = diracValue gamma f.val x := rfl
  refine ⟨D, hD, ?_, ?_⟩
  · -- Exponential time dependence is preserved by the Dirac operator.
    let p : Spacetime n →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let F : Spinor r → smoothFields n r := fun v =>
      ⟨fun x => Real.exp (p x) • v, by
        change ContDiff ℝ ∞ (fun x : Spacetime n => Real.exp (p x) • v)
        exact (Real.contDiff_exp.comp p.contDiff).smul contDiff_const⟩
    have hp (i : Fin (n + 1)) :
        p (axis i) = if i = 0 then 1 else 0 := by
      change axis i 0 = _
      simp [axis, eq_comm]
    have hF (v : Spinor r) : D (F v) = F (gamma 0 v) := by
      apply Subtype.ext
      funext x
      rw [hD]
      change diracValue gamma (fun y => Real.exp (p y) • v) x =
        Real.exp (p x) • gamma 0 v
      let L : ℝ →L[ℝ] Spinor r :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight v
      have hL (t : ℝ) : L t = t • v := rfl
      have he := (Real.hasDerivAt_exp (p x)).hasFDerivAt.comp x
        p.hasFDerivAt
      have hv := L.hasFDerivAt.comp x he
      have hder (i : Fin (n + 1)) :
          fderiv ℝ (fun y => Real.exp (p y) • v) x (axis i) =
            (p (axis i) * Real.exp (p x)) • v := by
        change fderiv ℝ (L ∘ (Real.exp ∘ p)) x (axis i) = _
        rw [hv.fderiv]
        simp [ContinuousLinearMap.comp_apply, hL, smul_eq_mul]
      unfold diracValue
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · rw [hder, hp, if_pos rfl, one_mul]
        exact ((gamma 0).restrictScalars ℝ).map_smul (Real.exp (p x)) v
      · intro i _ hi
        rw [hder, hp, if_neg hi, zero_mul, zero_smul, map_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    let v : Spinor r := fun _ => 1
    have hv : v ≠ 0 := by
      intro h
      have he := congrFun h (0 : Fin (r + 1))
      change (1 : ℂ) = 0 at he
      exact one_ne_zero he
    have hgg : gamma 0 (gamma 0 v) ≠ 0 := by
      intro h
      have hc := hgamma 0 0 v
      rw [h, zero_add] at hc
      apply hv
      simpa [metric] using hc.symm
    refine ⟨F v, ?_⟩
    rw [hF, hF]
    intro h
    have hz := congrArg
      (fun f : smoothFields n r => f.val (0 : Spacetime n)) h
    change Real.exp (p 0) • gamma 0 (gamma 0 v) = 0 at hz
    apply hgg
    simpa using hz
  · -- The square kernel is invariant under D.
    let K := LinearMap.ker (D.comp D)
    have hinv (f : K) : D f.val ∈ K := by
      have hf : D (D f.val) = 0 := LinearMap.mem_ker.mp f.property
      change D (D (D f.val)) = 0
      rw [hf, map_zero]
    let δ : K →ₗ[ℂ] K :=
      { toFun := fun f => ⟨D f.val, hinv f⟩
        map_add' := by
          intro f g
          apply Subtype.ext
          exact D.map_add f.val g.val
        map_smul' := by
          intro c f
          apply Subtype.ext
          exact D.map_smul c f.val }
    refine ⟨δ, fun _ => rfl, ?_⟩
    intro y hy
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hy
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change D (D f.val) = 0
    exact LinearMap.mem_ker.mp f.property
