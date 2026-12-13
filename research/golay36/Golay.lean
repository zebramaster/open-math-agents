-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Layers

namespace Golay

/-- The parity constraints in the output condition select exactly 2^11 basis states. -/
theorem dual_size : Nat.card (LinearMap.ker generator.mulVecLin) = 2048 := by
  classical
  have h := generator.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, rank_generator, Module.finrank_pi, Fintype.card_fin] at h
  have dim : Module.finrank Binary (LinearMap.ker generator.mulVecLin) = 11 := by omega
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Binary), ZMod.card, dim]
  decide

end Golay
