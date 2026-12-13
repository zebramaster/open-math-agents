-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.ChargeLoads
import Golay.ChargeTwo

namespace Golay.Core
open Charge

/-- At each vertex the excess incident weight is covered by net outgoing transfers. -/
private lemma local_account (G : Core) (h : G.Rules) (v : ℕ) (hv : v ∈ G.vs) :
    27 * (G.s v : ℤ) - 51 ≤ ∑ i ∈ G.star v, net G v i := by
  have hs := h.single v hv
  have cases : G.s v = 0 ∨ G.s v = 1 ∨ G.s v = 2 ∨ G.s v = 3 := by omega
  rcases cases with hz | ho | ht | hh
  · have := load_zero h hv hz
    omega
  · have := load_one h hv ho
    omega
  · have := load_two h hv ht
    omega
  · have := load_three h hv hh
    omega

/-- There are 46 incident marks, counting each output at both ends of its edge.
The transfers sum to zero, giving 27 · 46 ≤ 51 · |V|. -/
theorem account (G : Core) (h : G.Rules) : 1_242 ≤ 51 * G.vs.card := by
  have hsum := Finset.sum_le_sum (local_account G h)
  have ht : (∑ v ∈ G.vs, G.s v) = 46 := G.total
  rw [balanced, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ht,
    Finset.sum_const, nsmul_eq_mul] at hsum
  omega

end Golay.Core
