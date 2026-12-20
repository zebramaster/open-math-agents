import OMAStatements.S_mo_386403
import Mathlib

-- Source: https://mathoverflow.net/questions/386403
-- The orbit of (3, 1) under signed coordinate permutations.
open OMA.S_mo_386403
open Set

theorem OMA.solution : type_of% @OMA.S_mo_386403.main := by
  classical
  let V : Set Plane :=
    {(3, 1), (3, -1), (-3, 1), (-3, -1),
     (1, 3), (1, -3), (-1, 3), (-1, -3)}
  have hfinite : V.Finite := by
    simp [V]
  have hnorm : ∀ p ∈ V, p.1 ^ 2 + p.2 ^ 2 = 10 := by
    intro p hp
    simp only [V, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hA : ((3, 1) : Plane) ∈ V := by simp [V]
  have hB : ((3, -1) : Plane) ∈ V := by simp [V]
  have hC : ((-3, 1) : Plane) ∈ V := by simp [V]
  have hD : ((1, 3) : Plane) ∈ V := by simp [V]

  -- Each vertex is uniquely exposed by its scalar product.
  have hext : (convexHull ℝ V).extremePoints ℝ = V := by
    apply Set.Subset.antisymm
    · exact extremePoints_convexHull_subset
    · intro p hp
      have hp10 := hnorm p hp
      let f : Plane →ₗ[ℝ] ℝ :=
        { toFun := fun z => p.1 * z.1 + p.2 * z.2
          map_add' := by
            intro x y
            simp only [Prod.fst_add, Prod.snd_add]
            ring
          map_smul' := by
            intro c x
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              RingHom.id_apply]
            ring }
      have hfp : f p = 10 := by
        change p.1 * p.1 + p.2 * p.2 = 10
        nlinarith
      let T : Set Plane := {z | f z ≤ 10 ∧ (f z = 10 → z = p)}
      have hVT : V ⊆ T := by
        intro z hz
        have hz10 := hnorm z hz
        change p.1 * z.1 + p.2 * z.2 ≤ 10 ∧
          (p.1 * z.1 + p.2 * z.2 = 10 → z = p)
        constructor
        · nlinarith [sq_nonneg (z.1 - p.1), sq_nonneg (z.2 - p.2)]
        · intro he
          apply Prod.ext
          · nlinarith [sq_nonneg (z.2 - p.2)]
          · nlinarith [sq_nonneg (z.1 - p.1)]
      have hconv : Convex ℝ T := by
        intro x hx y hy a b ha hb hab
        change f x ≤ 10 ∧ (f x = 10 → x = p) at hx
        change f y ≤ 10 ∧ (f y = 10 → y = p) at hy
        change f (a • x + b • y) ≤ 10 ∧
          (f (a • x + b • y) = 10 → a • x + b • y = p)
        simp only [map_add, map_smul, smul_eq_mul]
        have hax := mul_le_mul_of_nonneg_left hx.1 ha
        have hby := mul_le_mul_of_nonneg_left hy.1 hb
        constructor
        · linarith
        · intro he
          have hxp : a • x = a • p := by
            rcases ha.eq_or_lt with h | h
            · rw [← h, zero_smul, zero_smul]
            · have hfx : f x = 10 := by
                by_contra hne
                have hlt := mul_lt_mul_of_pos_left
                  (lt_of_le_of_ne hx.1 hne) h
                linarith
              rw [hx.2 hfx]
          have hyp : b • y = b • p := by
            rcases hb.eq_or_lt with h | h
            · rw [← h, zero_smul, zero_smul]
            · have hfy : f y = 10 := by
                by_contra hne
                have hlt := mul_lt_mul_of_pos_left
                  (lt_of_le_of_ne hy.1 hne) h
                linarith
              rw [hy.2 hfy]
          rw [hxp, hyp, ← add_smul, hab, one_smul]
      have hHT : convexHull ℝ V ⊆ T := convexHull_min hVT hconv
      have hseg : ∀ x ∈ convexHull ℝ V, ∀ y ∈ convexHull ℝ V,
          p ∈ openSegment ℝ x y → x = p ∧ y = p := by
        intro x hx y hy hs
        obtain ⟨a, b, ha, hb, hab, he⟩ := hs
        have hx' := hHT hx
        have hy' := hHT hy
        change f x ≤ 10 ∧ (f x = 10 → x = p) at hx'
        change f y ≤ 10 ∧ (f y = 10 → y = p) at hy'
        have hf := congrArg f he
        simp only [map_add, map_smul, smul_eq_mul, hfp] at hf
        constructor
        · apply hx'.2
          by_contra hne
          have hlt := mul_lt_mul_of_pos_left
            (lt_of_le_of_ne hx'.1 hne) ha
          have hle := mul_le_mul_of_nonneg_left hy'.1 hb.le
          linarith
        · apply hy'.2
          by_contra hne
          have hlt := mul_lt_mul_of_pos_left
            (lt_of_le_of_ne hy'.1 hne) hb
          have hle := mul_le_mul_of_nonneg_left hx'.1 ha.le
          linarith
      refine ⟨subset_convexHull ℝ V hp, ?_⟩
      intros
      exact (hseg _ (by assumption) _ (by assumption) (by assumption)).1

  -- Three of the vertices already affinely span the plane.
  have hspan : affineSpan ℝ V = ⊤ := by
    let S := affineSpan ℝ V
    have ha : ((3, 1) : Plane) ∈ S := subset_affineSpan ℝ V hA
    have hb : ((3, -1) : Plane) ∈ S := subset_affineSpan ℝ V hB
    have hc : ((-3, 1) : Plane) ∈ S := subset_affineSpan ℝ V hC
    apply top_unique
    intro z _
    have hx := S.smul_vsub_vadd_mem ((3 - z.1) / 6) hc ha ha
    have hy := S.smul_vsub_vadd_mem ((1 - z.2) / 2) hb ha hx
    have he :
        ((1 - z.2) / 2) • (((3, -1) : Plane) -ᵥ (3, 1)) +ᵥ
          (((3 - z.1) / 6) • (((-3, 1) : Plane) -ᵥ (3, 1)) +ᵥ
            ((3, 1) : Plane)) = z := by
      ext <;> simp [vsub_eq_sub, vadd_eq_add] <;> ring
    rw [he] at hy
    exact hy

  -- A line through a point on the circle has at most one other intersection.
  have hcol : ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
      p ≠ q → q ≠ r → p ≠ r →
      ¬ Collinear ℝ ({p, q, r} : Set Plane) := by
    intro p hp q hq r hr hpq hqr hpr h
    have hp10 := hnorm p hp
    have hq10 := hnorm q hq
    have hr10 := hnorm r hr
    obtain ⟨v, hv⟩ :=
      (collinear_iff_of_mem (k := ℝ)
        (show p ∈ ({p, q, r} : Set Plane) by simp)).mp h
    obtain ⟨a, ha⟩ := hv q (by simp)
    obtain ⟨b, hb⟩ := hv r (by simp)
    have hqa : q = a • v + p := by
      simpa [vadd_eq_add] using ha
    have hrb : r = b • v + p := by
      simpa [vadd_eq_add] using hb
    have ha0 : a ≠ 0 := by
      intro e
      apply hpq
      rw [hqa, e, zero_smul, zero_add]
    have hb0 : b ≠ 0 := by
      intro e
      apply hpr
      rw [hrb, e, zero_smul, zero_add]
    have hab : a ≠ b := by
      intro e
      apply hqr
      rw [hqa, hrb, e]
    have hv0 : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
      intro e
      have hvz : v = 0 := by
        ext
        · change v.1 = 0
          nlinarith [sq_nonneg v.2]
        · change v.2 = 0
          nlinarith [sq_nonneg v.1]
      apply hpq
      rw [hqa, hvz, smul_zero, zero_add]
    rw [hqa] at hq10
    rw [hrb] at hr10
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hq10 hr10
    have ea : a * (a * (v.1 ^ 2 + v.2 ^ 2) +
        2 * (v.1 * p.1 + v.2 * p.2)) = 0 := by
      nlinarith
    have eb : b * (b * (v.1 ^ 2 + v.2 ^ 2) +
        2 * (v.1 * p.1 + v.2 * p.2)) = 0 := by
      nlinarith
    have ea' := (mul_eq_zero.mp ea).resolve_left ha0
    have eb' := (mul_eq_zero.mp eb).resolve_left hb0
    have e : (a - b) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      linear_combination ea' - eb'
    exact (mul_ne_zero (sub_ne_zero.mpr hab) hv0) e

  -- Two generating reflections.
  let F : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun x => (-x.1, x.2)
      invFun := fun x => (-x.1, x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; simp [add_comm]
      map_smul' := by intro c x; simp }
  let J : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun x => (x.2, x.1)
      invFun := fun x => (x.2, x.1)
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  have hFmap : ∀ x ∈ V, F x ∈ V := by
    intro x hx
    simp only [V, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [F, V]
  have hJmap : ∀ x ∈ V, J x ∈ V := by
    intro x hx
    simp only [V, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [J, V]
  have hF : Symmetry V F := by
    constructor
    · intro p q
      change (-p.1 - -q.1) ^ 2 + (p.2 - q.2) ^ 2 = _
      unfold sqDist
      ring
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hFmap y hy
      · intro hx
        exact ⟨F x, hFmap x hx, by simp [F]⟩
  have hJ : Symmetry V J := by
    constructor
    · intro p q
      change (p.2 - q.2) ^ 2 + (p.1 - q.1) ^ 2 = _
      exact add_comm _ _
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hJmap y hy
      · intro hx
        exact ⟨J x, hJmap x hx, rfl⟩
  have hcomp : ∀ g h : Plane ≃ₗ[ℝ] Plane,
      Symmetry V g → Symmetry V h → Symmetry V (g.trans h) := by
    intro g h hg hh
    constructor
    · intro p q
      exact (hh.1 (g p) (g q)).trans (hg.1 p q)
    · change (fun x => h (g x)) '' V = V
      rw [← Set.image_image, hg.2, hh.2]
  have hinv : ∀ g : Plane ≃ₗ[ℝ] Plane,
      Symmetry V g → Symmetry V g.symm := by
    intro g hg
    constructor
    · intro p q
      simpa using (hg.1 (g.symm p) (g.symm q)).symm
    · calc
        g.symm '' V = g.symm '' (g '' V) := by rw [hg.2]
        _ = V := by
          rw [Set.image_image]
          simp
  let K := (J.trans F).trans J
  have hK : Symmetry V K := hcomp _ _ (hcomp _ _ hJ hF) hJ
  have horbit : ∀ p ∈ V, ∃ g : Plane ≃ₗ[ℝ] Plane,
      Symmetry V g ∧ g (3, 1) = p := by
    intro p hp
    simp only [V, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨J.trans J, hcomp _ _ hJ hJ, rfl⟩
    · exact ⟨K, hK, rfl⟩
    · exact ⟨F, hF, rfl⟩
    · exact ⟨F.trans K, hcomp _ _ hF hK, rfl⟩
    · exact ⟨J, hJ, rfl⟩
    · exact ⟨F.trans J, hcomp _ _ hF hJ, rfl⟩
    · exact ⟨K.trans J, hcomp _ _ hK hJ, rfl⟩
    · exact ⟨(F.trans K).trans J,
        hcomp _ _ (hcomp _ _ hF hK) hJ, rfl⟩
  have htrans : ∀ p ∈ V, ∀ q ∈ V,
      ∃ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g ∧ g p = q := by
    intro p hp q hq
    obtain ⟨g, hg, eg⟩ := horbit p hp
    obtain ⟨h, hh, eh⟩ := horbit q hq
    refine ⟨g.symm.trans h, hcomp _ _ (hinv g hg) hh, ?_⟩
    change h (g.symm p) = q
    rw [← eg, g.symm_apply_apply, eh]

  -- A nonzero invariant subspace contains both coordinate axes.
  have hirr : ∀ W : Submodule ℝ Plane,
      (∀ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g →
        ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_cases hw : W = ⊥
    · exact Or.inl hw
    right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    have hex : ∃ y ∈ W, y.1 ≠ 0 := by
      by_cases e : x.1 = 0
      · refine ⟨J x, hW J hJ x hx, ?_⟩
        change x.2 ≠ 0
        intro e'
        exact hx0 (Prod.ext e e')
      · exact ⟨x, hx, e⟩
    obtain ⟨y, hy, hy0⟩ := hex
    have he₁ : ((1, 0) : Plane) ∈ W := by
      have hm := W.smul_mem (2 * y.1)⁻¹
        (W.sub_mem hy (hW F hF y hy))
      have he : (2 * y.1)⁻¹ • (y - F y) = ((1, 0) : Plane) := by
        ext
        · change (2 * y.1)⁻¹ * (y.1 - -y.1) = 1
          rw [show y.1 - -y.1 = 2 * y.1 by ring]
          exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) hy0)
        · change (2 * y.1)⁻¹ * (y.2 - y.2) = 0
          simp
      rwa [he] at hm
    have he₂ : ((0, 1) : Plane) ∈ W := hW J hJ _ he₁
    apply top_unique
    intro z _
    have hm := W.add_mem (W.smul_mem z.1 he₁) (W.smul_mem z.2 he₂)
    have he : z.1 • ((1, 0) : Plane) + z.2 • ((0, 1) : Plane) = z := by
      ext <;> simp
    rwa [he] at hm

  -- The supporting lines x = 3 and x + y = 4 give unequal edges.
  let X : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let Y : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  have hedge₁ : Edge V (3, 1) (3, -1) := by
    refine ⟨hA, hB, by norm_num, X, 3, ?_, ?_, ?_⟩
    · intro e
      have he := LinearMap.congr_fun e ((1, 0) : Plane)
      change (1 : ℝ) = 0 at he
      norm_num at he
    · intro z hz
      change z.1 ≤ 3
      simp only [V, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num
    · ext z
      change (z ∈ V ∧ z.1 = 3) ↔ z ∈ ({(3, 1), (3, -1)} : Set Plane)
      constructor
      · rintro ⟨hz, he⟩
        simp only [V, mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (norm_num at he <;> norm_num)
      · simp only [mem_insert_iff, mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨hA, rfl⟩
        · exact ⟨hB, rfl⟩
  have hedge₂ : Edge V (3, 1) (1, 3) := by
    refine ⟨hA, hD, by norm_num, X + Y, 4, ?_, ?_, ?_⟩
    · intro e
      have he := LinearMap.congr_fun e ((1, 0) : Plane)
      change (1 : ℝ) + 0 = 0 at he
      norm_num at he
    · intro z hz
      change z.1 + z.2 ≤ 4
      simp only [V, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num
    · ext z
      change (z ∈ V ∧ z.1 + z.2 = 4) ↔ z ∈ ({(3, 1), (1, 3)} : Set Plane)
      constructor
      · rintro ⟨hz, he⟩
        simp only [V, mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (norm_num at he <;> norm_num)
      · simp only [mem_insert_iff, mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨hA, by norm_num⟩
        · exact ⟨hD, by norm_num⟩
  refine ⟨V, hfinite, hext, hspan, hcol, htrans, hirr,
    (3, 1), (3, -1), (3, 1), (1, 3), hedge₁, hedge₂, ?_⟩
  norm_num [sqDist]
