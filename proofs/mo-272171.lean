import OMAStatements.S_mo_272171
import Mathlib

-- Source: https://mathoverflow.net/questions/272171
-- Semi-flat duality: https://arxiv.org/abs/1808.07305, §1.2.

open OMA.S_mo_272171

theorem OMA.solution : type_of% @OMA.S_mo_272171.main := by
  classical
  have hz (x : ℝ) :
      x ∈ AddSubgroup.zmultiples (1 : ℝ) ↔ ∃ n : ℤ, x = (n : ℝ) := by
    rw [AddSubgroup.mem_zmultiples_iff]
    simp [zsmul_eq_mul, eq_comm]
  have hmem (v : Plane) :
      v ∈ squareLattice ↔
        (∃ m : ℤ, v.1 = (m : ℝ)) ∧ (∃ n : ℤ, v.2 = (n : ℝ)) := by
    change (v.1 ∈ AddSubgroup.zmultiples (1 : ℝ) ∧
      v.2 ∈ AddSubgroup.zmultiples (1 : ℝ)) ↔ _
    rw [hz, hz]
  have hd : dualLattice squareLattice = squareLattice := by
    ext v
    constructor
    · intro hv
      change ∀ u ∈ squareLattice, ∃ k : ℤ, dot u v = (k : ℝ) at hv
      have h₁ : ((1, 0) : Plane) ∈ squareLattice := by
        rw [hmem]
        exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
      have h₂ : ((0, 1) : Plane) ∈ squareLattice := by
        rw [hmem]
        exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
      rw [hmem]
      constructor
      · simpa [dot] using hv (1, 0) h₁
      · simpa [dot] using hv (0, 1) h₂
    · intro hv
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (hmem v).mp hv
      change ∀ u ∈ squareLattice, ∃ k : ℤ, dot u v = (k : ℝ)
      intro u hu
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (hmem u).mp hu
      refine ⟨a * m + b * n, ?_⟩
      simp [dot, ha, hb, hm, hn]
  have hint (x y : ℝ) (hx : ∃ m : ℤ, x = (m : ℝ))
      (hy : ∃ n : ℤ, y = (n : ℝ))
      (h₁ : x - 1 < y) (h₂ : y < x + 1) : y = x := by
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    have ha : m - 1 < n := by exact_mod_cast h₁
    have hb : n < m + 1 := by exact_mod_cast h₂
    have he : n = m := by omega
    rw [he]
  let : DiscreteTopology squareLattice := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    let U : Set Plane :=
      Set.Ioo (x.val.1 - 1) (x.val.1 + 1) ×ˢ
      Set.Ioo (x.val.2 - 1) (x.val.2 + 1)
    have ho : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have he : (Subtype.val : squareLattice → Plane) ⁻¹' U = {x} := by
      ext y
      change ((x.val.1 - 1 < y.val.1 ∧ y.val.1 < x.val.1 + 1) ∧
        (x.val.2 - 1 < y.val.2 ∧ y.val.2 < x.val.2 + 1)) ↔ y = x
      constructor
      · rintro ⟨⟨ha, hb⟩, ⟨hc, hd'⟩⟩
        have hx := (hmem x.val).mp x.property
        have hy := (hmem y.val).mp y.property
        apply Subtype.ext
        exact Prod.ext (hint _ _ hx.1 hy.1 ha hb)
          (hint _ _ hx.2 hy.2 hc hd')
      · rintro rfl
        constructor <;> constructor <;> linarith
    rw [← he]
    exact ho.preimage continuous_subtype_val
  have hq : IsLocalHomeomorph (q squareLattice) := by
    unfold q
    apply IsCoveringMap.isLocalHomeomorph
    exact (squareLattice.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap
  have hi : IsLocalHomeomorph (id : Plane → Plane) := by
    exact (Homeomorph.refl Plane).isLocalHomeomorph
  have hf : IsLocalHomeomorph (fibredChart squareLattice) := by
    change IsLocalHomeomorph (Prod.map (id : Plane → Plane) (q squareLattice))
    rintro ⟨a, b⟩
    obtain ⟨e, he, h⟩ := hi a
    obtain ⟨f, hf, k⟩ := hq b
    exact ⟨e.prod f, ⟨he, hf⟩, by rw [h, k]; rfl⟩
  have hc : IsLocalHomeomorph (cotangentChart squareLattice) := by
    change IsLocalHomeomorph (Prod.map (q squareLattice) (id : Plane → Plane))
    rintro ⟨a, b⟩
    obtain ⟨e, he, h⟩ := hq a
    obtain ⟨f, hf, k⟩ := hi b
    exact ⟨e.prod f, ⟨he, hf⟩, by rw [h, k]; rfl⟩
  let I : Cover →ₗ[ℝ] Cover :=
    { toFun := fun v => (-v.2, v.1)
      map_add' := by
        intro u v
        ext <;> simp [add_comm]
      map_smul' := by
        intro c u
        ext <;> simp }
  let J : Cover →ₗ[ℝ] Cover :=
    { toFun := fun v => ((-v.1.2, v.1.1), (v.2.2, -v.2.1))
      map_add' := by
        intro u v
        ext <;> simp [add_comm]
      map_smul' := by
        intro c u
        ext <;> simp }
  let K : Cover →ₗ[ℝ] Cover := I.comp J
  have hpos : ∀ v : Cover, v ≠ 0 → 0 < metric v v := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hne
    change 0 < a * a + b * b + (c * c + d * d)
    by_contra! h
    have ha : a = 0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc' : c = 0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd' : d = 0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg a, sq_nonneg b, sq_nonneg c]
    apply hne
    simp [ha, hb, hc', hd']
  have hhk : FlatHyperkahler I J K := by
    refine ⟨hpos, ?_, ?_, ?_, ?_⟩
    · intro v
      refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [I, J, K]
    · intro v
      refine ⟨rfl, ?_⟩
      ext <;> simp [I, J, K]
    · intro u v
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [metric, dot, I, J, K] <;> ring
    · intro u v
      simp [metric, dot, omega, I]
      ring
  have hsf : SpecialFibers := by
    intro u v
    refine ⟨?_, ?_, ?_⟩
    · simp [omega, dot]
    · simp [volume, Complex.mul_re, Complex.mul_im]
    · simp [volume, Complex.mul_re, Complex.mul_im]
      ring
  let e : FibredSpace squareLattice ≃ₜ CotangentTotal squareLattice :=
    { toFun := fun v => (v.2, -v.1)
      invFun := fun v => (-v.2, v.1)
      left_inv := by
        intro v
        simp
      right_inv := by
        intro v
        simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let s : Cover ≃ₗ[ℝ] Cover :=
    { toFun := fun v => (v.2, -v.1)
      invFun := fun v => (-v.2, v.1)
      left_inv := by
        intro v
        simp
      right_inv := by
        intro v
        simp
      map_add' := by
        intro u v
        ext <;> simp [add_comm]
      map_smul' := by
        intro c u
        ext <;> simp }
  dsimp only
  rw [hd]
  refine ⟨rfl, hq, hf, hf, hc, ?_, ⟨I, J, K, hhk⟩, hsf, e, s, ?_, ?_⟩
  · intro ℓ a
    simpa using (hasFDerivAt_id (𝕜 := ℝ) a).add_const ℓ
  · intro v
    rfl
  · intro u v
    change omega (u.2, -u.1) (v.2, -v.1) = omega u v
    simp [omega, dot]
    ring
