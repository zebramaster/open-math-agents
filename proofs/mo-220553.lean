import OMAStatements.S_mo_220553
import Mathlib

-- Source: https://mathoverflow.net/questions/220553
-- The literal Hessian condition forces every tangent vector to vanish.

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open OMA.S_mo_220553

theorem OMA.solution : type_of% @OMA.S_mo_220553.main := by
  intro E instE instR M instM instChart instFD instT2 instSC instSmooth F hF p
  have hvzero : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x, v = 0 := by
    intro x v
    by_contra hv
    have hpos := hF.positive_hessian x v v hv hv
    let f : ℝ → ℝ := fun t => F ⟨x, v + t • v⟩
    let c : ℝ := F ⟨x, v⟩
    have heq : f =ᶠ[𝓝 (0 : ℝ)] (fun t => (1 + t) * c) := by
      filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
      have ht' : 0 < 1 + t := by linarith
      change F ⟨x, v + t • v⟩ = (1 + t) * F ⟨x, v⟩
      rw [← hF.homogeneous x v (1 + t) ht', add_smul, one_smul]
    have hd : deriv (fun t : ℝ => (1 + t) * c) = fun _ => c := by
      funext t
      have h := ((hasDerivAt_id' t).const_add (1 : ℝ)).mul_const c
      simp [h.deriv]
    have hd' : deriv f =ᶠ[𝓝 (0 : ℝ)] (fun _ => c) := by
      rw [← hd]
      exact heq.deriv
    have hzero : deriv (deriv f) 0 = 0 := by
      rw [hd'.deriv_eq]
      simp
    change 0 < deriv (deriv f) 0 at hpos
    exact (ne_of_gt hpos) hzero
  have : Subsingleton E := by
    constructor
    intro a b
    have ha : a = (0 : E) := hvzero p a
    have hb : b = (0 : E) := hvzero p b
    exact ha.trans hb.symm
  have hopen : IsOpen ({p} : Set M) := by
    have hsource : (chartAt E p).source = {p} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_singleton_iff.mpr
          ((chartAt E p).injOn hx (mem_chart_source E p) (Subsingleton.elim _ _))
      · intro hx
        have hx' : x = p := Set.mem_singleton_iff.mp hx
        subst x
        exact mem_chart_source E p
    rw [← hsource]
    exact (chartAt E p).open_source
  have hFzero : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x, F ⟨x, v⟩ = 0 := by
    intro x v
    rw [hvzero x v]
    have h := hF.homogeneous x 0 2 (by norm_num)
    rw [smul_zero] at h
    linarith
  have hspeed : ∀ g : ℝ → M, ∀ t : ℝ, speed F g t = 0 := by
    intro g t
    unfold speed
    exact hFzero _ _
  have hlength : ∀ g : ℝ → M, ∀ a b : ℝ, length F g a b = 0 := by
    intro g a b
    simp [length, hspeed]
  have hgeo : IsGeodesic F (Path.refl p) := by
    have hext : (Path.refl p).extend = fun _ : ℝ => p := by
      funext t
      rfl
    unfold IsGeodesic
    dsimp only
    rw [hext]
    refine ⟨contMDiff_const.contMDiffOn, ⟨0, ?_⟩, ?_⟩
    · intro t _
      exact hspeed _ _
    · intro t _
      refine ⟨1, by norm_num, ?_⟩
      intro a ha b hb hab η hη hηa hηb
      rw [hlength, hlength]
  have hconv : GeodesicallyConvex F ({p} : Set M) := by
    intro x hx y hy
    have hx' : x = p := Set.mem_singleton_iff.mp hx
    have hy' : y = p := Set.mem_singleton_iff.mp hy
    subst x
    subst y
    refine ⟨Path.refl p, ⟨hgeo, fun t => rfl⟩, ?_⟩
    intro γ hγ
    apply Path.ext
    funext t
    exact Set.mem_singleton_iff.mp (hγ.2 t)
  refine ⟨fun _ => {p}, fun _ => ⟨hopen, rfl, hconv⟩, ?_⟩
  intro V hV
  exact ⟨0, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hV)⟩
