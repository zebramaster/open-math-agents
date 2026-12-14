import Mathlib

/-!
# A practical local-ring test for scheme morphisms
Source: https://math.stackexchange.com/questions/2302051 (Brian Shin)
Credit: @zebramaster

An application of testing on the local rings that occur as points of the
Zariski classifying topos. We work directly with functors of points.
Equality and monomorphisms can be tested on all local rings. For a locally
finite type morphism to a locally Noetherian scheme this also detects
isomorphisms. The latter test uses spreading out of local sections.
-/

namespace OMA.S_mse_2302051
open AlgebraicGeometry CategoryTheory
universe u

noncomputable def onPoints {X Y : Scheme.{u}} (f : X ⟶ Y) (R : CommRingCat.{u}) :
    (Spec R ⟶ X) → (Spec R ⟶ Y) := fun p => p ≫ f

theorem main : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    (∀ g : X ⟶ Y, f = g ↔ ∀ (R : CommRingCat.{u}) [IsLocalRing R],
      onPoints f R = onPoints g R) ∧
    (Mono f ↔ ∀ (R : CommRingCat.{u}) [IsLocalRing R],
      Function.Injective (onPoints f R)) ∧
    (∀ [IsLocallyNoetherian Y] [LocallyOfFiniteType f],
      IsIso f ↔ ∀ (R : CommRingCat.{u}) [IsLocalRing R],
        Function.Bijective (onPoints f R)) := by
  sorry

end OMA.S_mse_2302051
