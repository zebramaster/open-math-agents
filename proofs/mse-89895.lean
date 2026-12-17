import OMAStatements.S_mse_89895

-- Credit: @zebramaster
open Set OMA.S_mse_89895

namespace PanelProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slice (v : ℕ → E) (t h : ℝ) :
    baseHull (fun i => (v i,t,h)) = baseHull v ×ˢ {(t,h)} := by
  have hr : range (fun i => (v i,t,h)) = range v ×ˢ {(t,h)} := by
    ext ⟨x,y⟩
    simp [eq_comm]
  unfold baseHull
  rw [hr, convexHull_prod, convexHull_singleton, closure_prod_eq, closure_singleton]

lemma hull_le (D : Set E) (f : E → ℝ → ℝ) :
    closure (convexHull ℝ (epi D f)) ⊆ biEpi D f := by
  intro z hz L m c h
  let S : Set (E × ℝ × ℝ) := {p | L p.1 + m*p.2.1 + c ≤ p.2.2}
  have hc : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    linear_combination a * hx + b * hy - c * hab
  have hi : epi D f ⊆ S := fun p hp => (h _ hp.1 _).trans hp.2
  exact closure_minimal (convexHull_min hi hv) hc hz

/-- Amplify a separating functional while keeping the same supporting line in t. -/
lemma domain {v : ℕ → E} {D : Set E} {f : E → ℝ → ℝ}
    (hk : D ⊆ baseHull v) (m b : ℝ) (hb : ∀ x ∈ D, ∀ t, m*t + b ≤ f x t)
    {z : E × ℝ × ℝ} (hz : z ∈ biEpi D f) : z.1 ∈ baseHull v := by
  by_contra hx
  obtain ⟨L, u, hu, hl⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range v)).closure isClosed_closure hx
  let r := z.2.2 - (m*z.2.1 + b)
  let k := (|r| + 1) / (L z.1 - u)
  have hd := sub_pos.mpr hl
  have hp : 0 < k := by unfold k; positivity
  have he : k * (L z.1 - u) = |r| + 1 := div_mul_cancel₀ _ hd.ne'
  have hh := hz (k • L) m (b-k*u) (by
    intro x h t
    simp only [smul_apply, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left (hu x (hk h)) hp, hb x h t])
  simp only [smul_apply, smul_eq_mul] at hh
  have hr := le_abs_self r
  unfold r at hr he
  linarith

noncomputable def unitSeq (i : ℕ) : lp (fun _ : ℕ => ℝ) 2 :=
  lp.single 2 i 1

lemma example_vertices : vertices unitSeq := by
  constructor
  · apply LinearIndependent.affineIndependent
    rw [linearIndependent_iff']
    intro s g h i hi
    let e := lp.evalₗ (𝕜 := ℝ) (fun _ : ℕ => ℝ) 2 i
    have H := congrArg e h
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at H
    · rw [map_smul, show e (unitSeq i) = 1 by
        change (unitSeq i) i = 1
        simp [unitSeq, lp.single_apply], smul_eq_mul, mul_one] at H
      exact H
    · intro j _ hj
      rw [map_smul, show e (unitSeq j) = 0 by
        change (unitSeq j) i = 0
        simp [unitSeq, lp.single_apply, hj.symm], smul_zero]
  · refine ⟨1, one_pos, ?_⟩
    intro i j hij
    rw [dist_eq_norm]
    have H := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
      (unitSeq i - unitSeq j) i
    simpa [unitSeq, lp.single_apply, hij] using H

end PanelProof
open PanelProof

private theorem panelResult : type_of% @OMA.S_mse_89895.main := by
  intro E _ _ v D f φ m hv hd hk hs hf he
  have support (a : ℝ) (x : E) (h : x ∈ D) (t : ℝ) :
      m a*t + (φ a - m a*a) ≤ f x t := by
    apply le_trans _ (hf x h t)
    by_cases ht : t = a
    · subst t; linarith
    · linarith [hs a t ht]
  have lower (z : E × ℝ × ℝ) (hz : z ∈ biEpi D f) :
      z.1 ∈ baseHull v ∧ φ z.2.1 ≤ z.2.2 := by
    refine ⟨domain hk _ _ (support 0) hz, ?_⟩
    have H := hz 0 (m z.2.1) (φ z.2.1 - m z.2.1*z.2.1) (by
      intro x h t
      simpa using support z.2.1 x h t)
    simp only [zero_apply] at H
    linarith
  have fill (z : E × ℝ × ℝ) (h : z.1 ∈ baseHull v ∧ φ z.2.1 ≤ z.2.2) :
      z ∈ closure (convexHull ℝ (epi D f)) := by
    have hz : z ∈ baseHull (fun i => (v i,z.2.1,z.2.2)) := by
      rw [slice]
      exact ⟨h.1, rfl⟩
    refine closure_mono (convexHull_mono ?_) hz
    rintro _ ⟨i, rfl⟩
    exact ⟨hd ⟨i,rfl⟩, (he i z.2.1).le.trans h.2⟩
  have point (z : E × ℝ × ℝ) : z ∈ biEpi D f ↔
      z.1 ∈ baseHull v ∧ φ z.2.1 ≤ z.2.2 :=
    ⟨lower z, fun h => hull_le D f (fill z h)⟩
  refine ⟨Subset.antisymm (fun z hz => fill z (lower z hz)) (hull_le D f), point, ?_, ?_⟩
  · intro a
    constructor
    · obtain ⟨hi,d,hpos,hsep⟩ := hv
      refine ⟨AffineIndependent.of_comp (LinearMap.fst ℝ E (ℝ × ℝ)).toAffineMap hi,
        d, hpos, ?_⟩
      intro i j hij
      rw [Prod.dist_eq]
      exact (hsep i j hij).trans (le_max_left _ _)
    · unfold panels
      rw [slice]
      ext ⟨x,t,h⟩
      simp only [mem_ofPred_eq, point, mem_prod, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx,hh⟩,heq⟩
        have ht : t = a := by
          by_contra hn
          linarith [hs a t hn]
        exact ⟨hx, ht, by simpa [ht] using heq⟩
      · rintro ⟨hx,rfl,rfl⟩
        simp [hx]
  · rintro ⟨x,t,h⟩ hz
    refine ⟨t, ?_, ?_⟩
    · change (x,t,φ t) ∈ panels v φ t
      unfold panels
      rw [slice]
      exact ⟨(lower _ hz).1, rfl⟩
    · intro a ha
      unfold panels at ha
      rw [slice] at ha
      exact (congrArg Prod.fst (show (t,φ t) = (a,φ a) from ha.2)).symm

/-- A concrete instance on ℓ² × ℝ, with finite values only above unit vectors. -/
example (a : ℝ) :
    {z | z ∈ biEpi (range unitSeq) (fun _ t => t^2) ∧
      z.2.2 = a^2 + 2*a*(z.2.1-a)} = panels unitSeq (fun t => t^2) a := by
  exact ((panelResult unitSeq (range unitSeq) (fun _ t => t^2) (fun t => t^2)
    (fun a => 2*a) example_vertices (Subset.refl _)
    (fun _ h => subset_closure (subset_convexHull ℝ _ h))
    (by intro a t ht; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht)])
    (by intros; exact le_rfl) (by intros; rfl)).2.2.1 a).2

theorem OMA.solution : type_of% @OMA.S_mse_89895.main := panelResult
