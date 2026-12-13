-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Base
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Golay

structure Core where
  vs : Finset ℕ
  star : ℕ → Finset ℕ
  other : ℕ → ℕ → ℕ
  label : ℕ → Finset Wire
  deg : ∀ v ∈ vs, (star v).card = 3
  adj : ∀ v ∈ vs, ∀ e ∈ star v, other v e ∈ vs
  ne : ∀ v ∈ vs, ∀ e ∈ star v, other v e ≠ v
  flip : ∀ v ∈ vs, ∀ e ∈ star v, e ∈ star (other v e)
  rev : ∀ v ∈ vs, ∀ e ∈ star v, other (other v e) e = v
  ends : ∀ v ∈ vs, ∀ e ∈ star v, ∀ u ∈ vs, e ∈ star u → u = v ∨ u = other v e
  two : ∀ e, (label e).card ≤ 2
  disj : ∀ e f, e ≠ f → Disjoint (label e) (label f)
  total : (∑ v ∈ vs, ∑ e ∈ star v, (label e).card) = 46

namespace Core
variable (G : Core)
def w (e : ℕ) := (G.label e).card
def s (v : ℕ) := ∑ e ∈ G.star v, G.w e
def x (v e : ℕ) := G.s (G.other v e) - G.w e
def edges (U : Finset ℕ) := U.biUnion G.star
def marks (U : Finset ℕ) := (G.edges U).biUnion G.label
def cost (U : Finset ℕ) := 2 * (G.edges U).card - 3 * U.card

structure Cuts (ψ : State) : Prop where
  strong : Strong ψ
  cut : ∀ U ⊆ G.vs, HasCut ψ (G.marks U) (G.cost U)

structure Ext (e u f g : ℕ) : Prop where
  mem : u ∈ G.vs
  start : e ∈ G.star u
  step : f ∈ G.star u
  diff : f ≠ e
  cheap : G.w f ≤ 1
  one : G.x u f = 1
  last : g ∈ G.star (G.other u f)
  fresh : g ≠ f
  two : G.x (G.other u f) g = 2

structure Rules : Prop where
  single : ∀ v ∈ G.vs, G.s v ≤ 3
  pair : ∀ v ∈ G.vs, ∀ e ∈ G.star v, G.s v + G.x v e ≤ 4
  triple : ∀ v ∈ G.vs, ∀ e ∈ G.star v, ∀ f ∈ G.star v, e ≠ f →
    G.s v + G.x v e + G.x v f ≤ 5
  unique : ∀ v ∈ G.vs, ∀ e ∈ G.star v, G.s v = 2 → (∀ i ∈ G.star v, G.w i ≤ 1) →
    G.x v e = 2 → ∀ u f g u' f' g', G.Ext e u f g → G.Ext e u' f' g' →
    u = u' ∧ f = f' ∧ g = g'

end Core
end Golay
