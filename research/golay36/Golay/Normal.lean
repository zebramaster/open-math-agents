-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Net
namespace Golay.TN

structure Regular (ψ : State) (V : Finset ℕ) (L : Graph) : Prop extends Valid ψ V L where
  full : ∀ v ∈ V, deg L v = 3
  simple : ∀ e ∈ L, ∃ x y : ℕ, x ≠ y ∧ e.pins = [x,y]

end Golay.TN
