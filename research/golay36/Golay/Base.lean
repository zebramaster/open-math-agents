-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

noncomputable section
namespace Golay
open scoped BigOperators
abbrev Wire := Fin 23
abbrev Bits := Wire → ZMod 2
abbrev State := Bits → ℂ

def mix (s : Finset Wire) (x y : Bits) : Bits := fun i => if i ∈ s then x i else y i

def HasCut (ψ : State) (s : Finset Wire) (b : ℕ) : Prop :=
  ∃ f g : Bits → Fin (2^b) → ℂ, ∀ x y, ψ (mix s x y) = ∑ i, f x i * g y i

structure Strong (ψ : State) : Prop where
  small : ∀ (s : Finset Wire) (b : ℕ), HasCut ψ s b →
    min 6 (min s.card (23 - s.card)) ≤ b
  overlap : ∀ (s t : Finset Wire), s.card = 7 → t.card = 7 →
    HasCut ψ s 6 → HasCut ψ t 6 → 4 ≤ (s ∩ t).card → s = t
end Golay
