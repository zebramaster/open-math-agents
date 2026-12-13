-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Net
import Golay.Circuit
namespace Golay.TN

def Raw (L : Graph) : Prop := ∀ e ∈ L, e.lab.Nonempty → e.pins.length ≤ 1
def Fits (ψ : State) (m : ℕ) : Prop :=
  ∃ V L, Valid ψ V L ∧ Raw L ∧ fee V L ≤ 2*m

end Golay.TN
