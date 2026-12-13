import Mathlib

/-!
# A class of impossible formulas for the number of unlabeled graphs

Source: https://math.stackexchange.com/questions/4805933/galois-theory-in-combinatorics
Question by Bertrand Haskell. Formalization for @zebramaster.

The question asks for an obstruction to *some general class* of explicit
combinatorial formulas and proposes the number of graph isomorphism classes
as its example. It specifies no syntax for formulas. Here the class consists
of algebraic equations with integer P-recursive coefficient sequences.
This allows any fixed degree and arbitrary polynomial-coefficient linear
recurrences, including different orders for the different coefficients.
The question does not ask for impossibility of every conceivable formula.
Graphs are finite, simple and undirected.
-/

namespace OMA.S_mse_4805933
open Filter SimpleGraph Polynomial

/-- Relabeling vertices does not change the object counted. -/
def graphIso (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩,
    fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

noncomputable def graphCount (n : ℕ) : ℕ := Nat.card (Quotient (graphIso n))

/-- A fixed-order linear recurrence with integer polynomial coefficients.
Finite initial exceptions are permitted. A nonzero leading polynomial is
nonzero at every sufficiently large integer. -/
def PRecursive (a : ℕ → ℤ) : Prop :=
  ∃ (k : ℕ) (p : ℤ[X]) (q : Fin k → ℤ[X]), 0 < k ∧
    ∀ᶠ n : ℕ in atTop, p.eval (n : ℤ) ≠ 0 ∧
      p.eval (n : ℤ) * a (n+k) = ∑ i : Fin k, (q i).eval (n : ℤ) * a (n+i.val)

/-- A nontrivial polynomial relation for the sequence. A coefficient may
vanish at infinitely many indices, but the whole equation cannot eventually
be the zero polynomial. The degree bound is independent of n. -/
def HasFormula (u : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (c : ℕ → ℕ → ℤ), (∀ i < d, PRecursive (c i)) ∧
    (∃ᶠ n : ℕ in atTop, ∃ i < d, c i n ≠ 0) ∧
    ∀ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range d, c i n * (u n : ℤ)^i = 0

theorem main : ¬ HasFormula graphCount := by
  sorry

end OMA.S_mse_4805933
