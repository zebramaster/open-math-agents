import OMAStatements.S_mo_252127
import Mathlib

-- Source: https://mathoverflow.net/questions/252127
-- Reference: arXiv:1207.1048, Theorem 6.1 and criterion (2.2).

open AlgebraicGeometry CategoryTheory Opposite
open OMA.S_mo_252127

universe u

private theorem classifyingMap_pullback
    (F : ModuliPresheaf.{u}) {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (y : F.obj (op (Spec (CommRingCat.of A)))) :
    yoneda.map (specMap f) ≫ classifyingMap F y =
      classifyingMap F (F.map (specMap f).op y) := by
  unfold classifyingMap
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change F.map (𝟙 _ ≫ specMap f).op y = _
  rw [Category.id_comp]

private theorem model_of_lift
    (F : ModuliPresheaf.{u}) {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x : F.obj (op (Spec (CommRingCat.of B)))) :
    HasLift F f x → HasModel F f x := by
  rintro ⟨y, hy⟩
  refine ⟨yonedaEquiv y, ?_⟩
  apply yonedaEquiv.symm.injective
  change classifyingMap F (F.map (specMap f).op (yonedaEquiv y)) =
    classifyingMap F x
  rw [← classifyingMap_pullback]
  unfold classifyingMap
  rw [Equiv.symm_apply_apply]
  exact hy

private theorem specMap_compose
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    specMap g ≫ specMap f = specMap (g.comp f) := by
  unfold specMap
  exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

theorem OMA.solution : type_of% @OMA.S_mo_252127.main := by
  intro F R K _ _ _ _ _ _ x hfinite hnone
  constructor
  · intro hlift
    exact hnone (model_of_lift F (algebraMap R K) x hlift)
  · obtain ⟨L, hL, hKL, hRL, htower, hfin, y, hy⟩ := hfinite
    refine ⟨L, hL, hKL, hRL, htower, hfin, ?_, ?_⟩
    · rw [specMap_compose, specMap_compose]
      have hcomp :
          (algebraMap (integralClosure R L) L).comp
              (algebraMap R (integralClosure R L)) =
            (algebraMap K L).comp (algebraMap R K) := by
        rw [← IsScalarTower.algebraMap_eq R (integralClosure R L) L,
            ← IsScalarTower.algebraMap_eq R K L]
      rw [hcomp]
    · refine ⟨classifyingMap F y, ?_⟩
      rw [classifyingMap_pullback, classifyingMap_pullback, hy]
