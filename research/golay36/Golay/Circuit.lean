-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Base
noncomputable section
namespace Golay

abbrev OneQ := ZMod 2 → ZMod 2 → ℂ
def localGate (u : OneQ) (i : Wire) (ψ : State) : State :=
  fun x => ∑ a : ZMod 2, u (x i) a * ψ (Function.update x i a)

def cnot (i j : Wire) (ψ : State) : State :=
  fun x => ψ (Function.update x j (x j + x i))

def input (a : Wire → ZMod 2 → ℂ) : State := fun x => ∏ i, a i (x i)

inductive Built : State → ℕ → Prop
  | start (a) : Built (input a) 0
  | localOp {ψ n} (i : Wire) (u : OneQ) (prev : Built ψ n) : Built (localGate u i ψ) n
  | control {ψ n} (i j : Wire) (ne : i ≠ j) (prev : Built ψ n) : Built (cnot i j ψ) (n+1)

end Golay
