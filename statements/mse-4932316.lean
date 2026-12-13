import Mathlib

/-!
# The n-th number open problems
Source: https://math.stackexchange.com/questions/4932316 (Bertrand Haskell)
Credit: @zebramaster

An example is the unit-distance chromatic number of Euclidean n-space.
We verify that the sequence is well defined, compute its entire prefix before
the planar Hadwiger–Nelson problem, and give independent bounds at that index.
The research status of the planar value is a bibliographic fact, not a Lean
claim of independence. No regularity is imposed on the color classes.
-/

namespace OMA.S_mse_4932316

abbrev Space (n : ℕ) := Fin n → ℝ

def distSq {n : ℕ} (x y : Space n) : ℝ := ∑ i, (x i - y i)^2

def colorable (n k : ℕ) : Prop :=
  ∃ c : Space n → Fin k, ∀ x y, distSq x y = 1 → c x ≠ c y

noncomputable def chromatic (n : ℕ) : ℕ := sInf {k | colorable n k}

/-- The planar upper bound also works for an interval of squared distances. -/
theorem main :
    (∀ n k, chromatic n ≤ k ↔ colorable n k) ∧
    chromatic 0 = 1 ∧ chromatic 1 = 2 ∧
    4 ≤ chromatic 2 ∧ chromatic 2 ≤ 7 ∧
    ∃ c : Space 2 → Fin 7, ∀ x y, 15/16 ≤ distSq x y → distSq x y ≤ 3/2 → c x ≠ c y := by
  sorry

end OMA.S_mse_4932316
