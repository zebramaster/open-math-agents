import OMAStatements.S_mse_2302051

-- Credit: @zebramaster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mse_2302051

namespace LocalTests
universe u
variable {X Y : Scheme.{u}}

lemma detect {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g) : f = g := by
  have hb (x : X) : f x = g x := by
    let c := IsLocalRing.closedPoint (X.presheaf.stalk x)
    have hc : X.fromSpecStalk x c = x := Scheme.fromSpecStalk_closedPoint
    have he : f (X.fromSpecStalk x c) = g (X.fromSpecStalk x c) :=
      congrArg (fun p : Spec (X.presheaf.stalk x) ⟶ Y => p c) (h x)
    rwa [hc] at he
  apply Scheme.Hom.ext (TopCat.ext hb)
  intro U
  apply CommRingCat.hom_ext
  ext s
  apply TopCat.Presheaf.section_ext X.sheaf (g ⁻¹ᵁ U)
  intro x hx
  have he : (⟨f x, f.stalkMap x, inferInstance⟩ :
      Σ y, {p : Y.presheaf.stalk y ⟶ X.presheaf.stalk x // IsLocalHom p.hom}) =
      ⟨g x, g.stalkMap x, inferInstance⟩ := by
    apply (SpecToEquivOfLocalRing Y (X.presheaf.stalk x)).symm.injective
    change Spec.map (f.stalkMap x) ≫ Y.fromSpecStalk (f x) =
      Spec.map (g.stalkMap x) ≫ Y.fromSpecStalk (g x)
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk, h]
  obtain ⟨e,hs⟩ := SpecToEquivOfLocalRing_eq_iff.mp he
  change f.stalkMap x = _ ≫ g.stalkMap x at hs
  have heq (i : (g ⁻¹ᵁ U) ⟶ (f ⁻¹ᵁ U)) :
      (f.app U ≫ X.presheaf.map i.op) ≫ X.presheaf.germ (g ⁻¹ᵁ U) x hx =
      g.app U ≫ X.presheaf.germ (g ⁻¹ᵁ U) x hx := by
    rw [Category.assoc, TopCat.Presheaf.germ_res]
    erw [← Scheme.Hom.germ_stalkMap,
      ← Scheme.Hom.germ_stalkMap, hs, ← Category.assoc]
    erw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.germ_stalkSpecializes]
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (heq (homOfLE (show g ⁻¹ᵁ U ≤ f ⁻¹ᵁ U from fun z hz =>
      show f z ∈ U from (hb z).symm ▸ (show g z ∈ U from hz))))) s

lemma monoTest (f : X ⟶ Y) : Mono f ↔ ∀ (R : CommRingCat.{u}) [IsLocalRing R],
    Function.Injective (onPoints f R) := by
  constructor
  · intro _ R _ a b h
    exact (cancel_mono f).mp h
  · intro h
    constructor
    intro Z a b e
    apply detect
    intro z
    apply h (Z.presheaf.stalk z)
    simp only [onPoints, Category.assoc, e]

lemma localInverse (f : X ⟶ Y) [IsLocallyNoetherian Y] [LocallyOfFiniteType f]
    [Mono f] (h : ∀ (R : CommRingCat.{u}) [IsLocalRing R],
      Function.Surjective (onPoints f R)) : IsIso f := by
  have sec (y : Y) : ∃ U : Y.Opens, y ∈ U ∧ ∃ s : U.toScheme ⟶ X, s ≫ f = U.ι := by
    obtain ⟨p,hp⟩ := h (Y.presheaf.stalk y) (Y.fromSpecStalk y)
    obtain ⟨U,hy,s,_,hs⟩ := spread_out_of_isGermInjective' (𝟙 Y) f (x := y) p
      (by rw [Category.comp_id]; exact hp)
    exact ⟨U,hy,s,by simpa using hs⟩
  choose U hu s hs using sec
  have hU : TopologicalSpace.IsOpenCover U := by
    apply top_unique
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y,hu y⟩
  let W := Y.openCoverOfIsOpenCover U hU
  let a : ∀ i : W.I₀, W.X i ⟶ X := fun i => s i
  have ha (i : W.I₀) : a i ≫ f = W.f i := hs i
  have compat (i j : W.I₀) : pullback.fst (W.f i) (W.f j) ≫ a i =
      pullback.snd (W.f i) (W.f j) ≫ a j := by
    rw [← cancel_mono f, Category.assoc, Category.assoc, ha, ha]
    exact pullback.condition
  let t := W.glueMorphisms a compat
  have ht : t ≫ f = 𝟙 Y := by
    apply W.hom_ext
    intro i
    unfold t
    rw [← Category.assoc, W.ι_glueMorphisms, ha, Category.comp_id]
  exact ⟨t, (cancel_mono f).mp (by simp [ht]), ht⟩

end LocalTests
open LocalTests

theorem OMA.solution : type_of% @OMA.S_mse_2302051.main := by
  intro X Y f
  refine ⟨?_, monoTest f, ?_⟩
  · intro g
    constructor
    · rintro rfl R _
      rfl
    · intro h
      exact detect fun x => congrFun (h (X.presheaf.stalk x)) (X.fromSpecStalk x)
  · intro _ _
    constructor
    · intro _ R _
      exact Function.bijective_iff_has_inverse.mpr
        ⟨onPoints (inv f) R, fun p => by simp [onPoints], fun p => by simp [onPoints]⟩
    · intro h
      have : Mono f := (monoTest f).mpr fun R _ => (h R).1
      exact localInverse f fun R _ => (h R).2
