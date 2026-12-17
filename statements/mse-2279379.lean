import Mathlib

/-!
# Verified bounds for cycles of the 3x+1 map
Source: https://math.stackexchange.com/questions/2279379 (Yuval Levental)
Credit: @zebramaster

A quantitative answer to the request for verified progress on cycles.
We use the unaccelerated map in the question. Length counts individual
steps, not runs of odd steps. The period need not be minimal. Neither a
computational verification range nor the Collatz conjecture is assumed.
-/

namespace OMA.S_mse_2279379

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3*x + 1

def odds (x n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => (step^[i]) x % 2 = 1).card

/-- Two unconditional alternatives for every positive closed orbit. -/
theorem main : ∀ (x n : ℕ) (hx : 0 < x) (hn : 0 < n) (hc : (step^[n]) x = x),
    ((∃ i < n, (step^[i]) x < 2^71) ∨
      (72057431991 ≤ odds x n ∧ 186265759595 ≤ n)) ∧
    ((∃ i < n, (step^[i]) x < 2^100) ∨
      (3332857981044265 ≤ odds x n ∧ 8615312901228647 ≤ n)) := by
  sorry

end OMA.S_mse_2279379
