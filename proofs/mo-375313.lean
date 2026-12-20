import OMAStatements.S_mo_375313
import Mathlib

-- Source: https://mathoverflow.net/questions/375313
-- Iwasawa's identification via multiplicative Hilbert 90.

open OMA.S_mo_375313
open groupCohomology
open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_375313.main := by
  intro k K _ _ _ _ _ _
  classical
  let : FiniteDimensional k K :=
    Module.Finite.of_restrictScalars_finite ℚ k K
  let D := invariantDelta k K
  let U := integralGenerators k K
  let B := baseGenerators k K
  let N := U.map D
  let φ := (QuotientGroup.mk' N).comp D

  -- Hilbert 90 supplies a generator for every integral cocycle.
  have hD : Function.Surjective D := by
    intro f
    have hf : IsMulCocycle₁ f.val := f.property.1
    have h90 : ∃ x : Kˣ, ∀ σ : K ≃ₐ[k] K,
        f.val σ = (σ • x) / x := by
      obtain ⟨x, hx⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f.val hf
      exact ⟨x, fun σ => (hx σ).symm⟩
    obtain ⟨x, hx⟩ := h90
    have he : delta k K x = f.val := by
      funext σ
      exact (hx σ).symm
    have hmem : x ∈ invariantGenerators k K := by
      change delta k K x ∈ unitCocycles k K
      rw [he]
      exact f.property
    refine ⟨⟨x, hmem⟩, ?_⟩
    apply Subtype.ext
    exact he

  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨x, rfl⟩ := hD f
    exact ⟨x, rfl⟩

  -- A generator with trivial coboundary belongs to the fixed field.
  have hfixed : ∀ x : invariantGenerators k K,
      D x = 1 → x ∈ B := by
    intro x hx
    have hσ : ∀ σ : K ≃ₐ[k] K, σ (x.val : K) = (x.val : K) := by
      intro σ
      have he := congrFun
        (congrArg (fun f : unitCocycles k K => f.val) hx) σ
      change (σ • x.val) / x.val = 1 at he
      have hu : σ • x.val = x.val := div_eq_one.mp he
      exact congrArg (fun u : Kˣ => (u : K)) hu
    have hb : (x.val : K) ∈ (⊥ : IntermediateField k K) := by
      exact (IsGalois.mem_bot_iff_fixed _).mpr hσ
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hb
    have ha0 : a ≠ 0 := by
      intro h
      apply x.val.ne_zero
      rw [← ha, h, map_zero]
    change x.val ∈ (Units.map (algebraMap k K).toMonoidHom).range
    refine ⟨Units.mk0 a ha0, ?_⟩
    apply Units.ext
    exact ha

  -- Conversely, every base-field generator has trivial coboundary.
  have hbase : ∀ x : invariantGenerators k K,
      x ∈ B → D x = 1 := by
    intro x hx
    change x.val ∈ (Units.map (algebraMap k K).toMonoidHom).range at hx
    obtain ⟨a, ha⟩ := hx
    apply Subtype.ext
    funext σ
    change (σ • x.val) / x.val = 1
    apply div_eq_one.mpr
    rw [← ha]
    apply Units.ext
    change σ (algebraMap k K (a : k)) = algebraMap k K (a : k)
    exact σ.commutes (a : k)

  -- The kernel consists of products of integral and base generators.
  have hker : φ.ker = U ⊔ B := by
    apply le_antisymm
    · intro x hx
      have he : D x ∈ N := by
        apply (QuotientGroup.eq_one_iff (D x)).mp
        exact hx
      obtain ⟨u, hu, hux⟩ := he
      have hd : D (x / u) = 1 := by
        rw [map_div, hux]
        exact div_self' _
      have hb : x / u ∈ B := hfixed (x / u) hd
      have hu' : u ∈ U ⊔ B := (show U ≤ U ⊔ B from le_sup_left) hu
      have hb' : x / u ∈ U ⊔ B := (show B ≤ U ⊔ B from le_sup_right) hb
      simpa only [div_mul_cancel] using (U ⊔ B).mul_mem hb' hu'
    · apply sup_le
      · intro u hu
        change (QuotientGroup.mk' N) (D u) = 1
        apply (QuotientGroup.eq_one_iff (D u)).mpr
        exact ⟨u, hu, rfl⟩
      · intro x hx
        change (QuotientGroup.mk' N) (D x) = 1
        rw [hbase x hx, map_one]

  -- Apply the first isomorphism theorem and reverse the equivalence.
  change Nonempty ((unitCocycles k K ⧸ N) ≃*
    (invariantGenerators k K ⧸ (U ⊔ B)))
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)⟩
