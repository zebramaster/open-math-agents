import Mathlib

/-!
# Coding partial orders by sets of ordinals

Source: https://math.stackexchange.com/questions/821275
Credit: @zebramaster

The question distinguishes the proposed combination of ordinal types of
well-ordered subsets from the broader request for a coding method. We take
uniqueness up to order isomorphism. On a finite carrier the well-ordered
subsets are precisely the chains and their ordinal types are their sizes.
The obstruction below preserves even the individual labelled chain subsets.

The positive result allows a set of ordinals, as in the motivation. The
pairing and the choice of representatives are fixed per Lean universe.
No parameter-free definability or finite ordinal tuple is asserted.
The forcing conjecture mentioned as motivation is not an assumption or goal.

Prior discussion: https://math.stackexchange.com/a/821326 (an infinite
counterexample) and https://math.stackexchange.com/a/822633 (scope of coding).
-/

namespace OMA.S_mse_821275
universe u

def ChainSubset {α : Type*} (r : α → α → Prop) (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, r x y ∨ r y x

/-- Arbitrarily many different finite posets can have exactly the same chains. -/
def ChainObstruction : Prop :=
  ∀ n : ℕ, ∃ R : Fin n → (Fin n × Fin 3) → (Fin n × Fin 3) → Prop,
    (∀ i, IsPartialOrder _ (R i)) ∧
    (∀ i j S, ChainSubset (R i) S ↔ ChainSubset (R j) S) ∧
    (∀ i j, Nonempty (R i ≃r R j) → i = j)

abbrev Pairing := (Ordinal.{u} × Ordinal.{u}) ≃ Ordinal.{u}

def carrier (p : Pairing.{u}) (C : Set Ordinal.{u}) :=
  {x : Ordinal.{u} // p (x,x) ∈ C}

def readOrder (p : Pairing.{u}) (C : Set Ordinal.{u})
    (x y : carrier p C) : Prop := p (x.val, y.val) ∈ C

/-- A fixed decoder, with exactly one chosen ordinal set per isomorphism class. -/
def OrdinalCoding : Prop :=
  ∃ (p : Pairing.{u})
    (code : ∀ (α : Type u), (r : α → α → Prop) → IsPartialOrder α r → Set Ordinal.{u}),
    (∀ α r h, Nonempty (r ≃r readOrder p (code α r h))) ∧
    (∀ α r h β s k, code α r h = code β s k ↔ Nonempty (r ≃r s))

theorem main : ChainObstruction ∧ OrdinalCoding.{u} := by
  sorry

end OMA.S_mse_821275
