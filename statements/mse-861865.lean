import Mathlib

/-!
# A combinatorics research topic: nested guards on triangle systems
Source: https://math.stackexchange.com/questions/861865 (Ozera)
Credit: @zebramaster

The question invites a combinatorial project, including solved topics.
Following the art-gallery suggestion in the comments, consider the triangles
of a 2-tree. Start with a triangle and add a fresh vertex on any existing
edge. This is a discrete coverage problem, with guards at vertices and
coverage by incidence. There is no geometric visibility assumption.
-/

namespace OMA.S_mse_861865

open Finset
abbrev Faces := Finset (Finset ℕ)

inductive Built : ℕ → Faces → Prop
  | start : Built 3 {{0,1,2}}
  | attach {n : ℕ} {F : Faces} (h : Built n F) {T : Finset ℕ} (ht : T ∈ F)
      {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) :
      Built (n+1) (insert {a,b,n} F)

def covers (k : ℕ) (F : Faces) (G : Finset ℕ) : Prop :=
  ∀ T ∈ F, k ≤ (T ∩ G).card

/-- One can upgrade the first guard set without relocating any guard.
A single example for each size forces both budgets even without nesting. -/
theorem main :
    (∀ n F, Built n F → ∃ A B : Finset ℕ,
      A ⊆ B ∧ B ⊆ range n ∧ covers 1 F A ∧ covers 2 F B ∧
      A.card ≤ n / 3 ∧ B.card ≤ 2*n / 3) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ F, Built n F ∧
      (∀ G, covers 1 F G → n / 3 ≤ G.card) ∧
      (∀ G, covers 2 F G → 2*n / 3 ≤ G.card)) := by
  sorry

end OMA.S_mse_861865
