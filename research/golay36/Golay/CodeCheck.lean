-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Base
import Mathlib.Tactic.FinCases

namespace Golay

/-- XOR of the selected shifts of the binary polynomial with coefficients
    at 0, 2, 4, 5, 6, 10 and 11. -/
def packed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => packed k x ^^^ (if x.testBit k then 3189 * 2^k else 0)

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => pop k x + (x.testBit k).toNat

/- Split the exhaustive kernel evaluation into 16 blocks of 256 words
to keep memory use bounded. -/
set_option maxHeartbeats 5000000 in
private theorem packed_blocks : ∀ (x : Fin 16) (y : Fin 256), let n := x.val * 256 + y.val;
    n = 0 ∨ 7 ≤ pop 23 (packed 12 n) := by
  intro x
  fin_cases x <;> decide +kernel

theorem checkPacked : ∀ x : Fin 4096, x.val = 0 ∨ 7 ≤ pop 23 (packed 12 x.val) := by
  intro x
  have h := packed_blocks ⟨x.val / 256, by omega⟩ ⟨x.val % 256, by omega⟩
  dsimp only at h
  rw [show x.val / 256 * 256 + x.val % 256 = x.val by omega] at h
  exact h

end Golay
