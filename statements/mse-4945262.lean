import Mathlib

/-!
# Can integral homology localization be a mapping spectrum functor?
Source: https://math.stackexchange.com/questions/4945262 (Ben Steffan)
Credit: @zebramaster

The obstruction in point 4, in the homotopy category. Take S to be the
sphere, X n = KU/(n+2) and L to be integral homology localization. The
inputs are the cyclic groups π₀(X n), acyclicity of X n and rational
invariance of π₀ under L. We only need injectivity after rationalization.

If L(Z) were the mapping spectrum from a fixed Y to Z, mapping out of
the sphere would give [Y,Z] ≃ [S,L(Z)]. We even drop naturality here.
-/

namespace OMA.S_mse_4945262
open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [Preadditive C]

/-- Invert every nonzero integer in the group of maps out of S. -/
abbrev rationalMaps (S Z : C) :=
  LocalizedModule (nonZeroDivisors ℤ) (S ⟶ Z)

/-- The product survives localization although each factor dies.
Consequently no fixed source represents the indicated sets of maps. -/
theorem main : ∀ (S : C) (X : ℕ → C) [HasProduct X] (L : C ⥤ C)
    (cyclic : ∀ n, (S ⟶ X n) ≃+ ZMod (n+2))
    (acyclic : ∀ n, IsZero (L.obj (X n)))
    (rational : ∀ Z, Nonempty (rationalMaps S Z ↪ rationalMaps S (L.obj Z))),
    Nontrivial (rationalMaps S (∏ᶜ X)) ∧
    ¬ IsZero (L.obj (∏ᶜ X)) ∧
    (¬ ∃ Y : C, ∀ Z : C, Nonempty ((Y ⟶ Z) ≃ (S ⟶ L.obj Z))) ∧
    ¬ L.IsRightAdjoint := by
  sorry

end OMA.S_mse_4945262
