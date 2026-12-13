import Mathlib

/-!
# OEIS A357314: second smallest palindromic continuation of the concatenation

Source: https://oeis.org/A357314
Credit: Sudharsan Rajendiran

a(1) = 1; for n ≥ 2, a(n) is the second smallest number `k` such that `k > a(n-1)` and the decimal
concatenation of a(1), ..., a(n-1), k is a palindrome. The OEIS entry (Gleb Ivanov, Sep 2022)
conjectures that the number of decimal digits A055642(a(n)) equals the tribonacci number
A000073(n+2) for all `n ≥ 1` (A000073: 0, 0, 1, 1, 2, 4, 7, 13, ...). The second claim identifies
the concatenated digits with A305393, the first differences of A140102. We use the greedy
definition from https://oeis.org/A305393 and statements/oeis-a305393.lean. We require a greedy
pair to exist and prove the digit identity for every such pair. Each N-digit prefix must agree
from some stage onwards, starting at the very first digit.

Conventions: the decimal string of `x` is the list `(Nat.digits 10 x).reverse` (most significant digit
first); the concatenation of a list of numbers is the `flatMap` of these strings; a palindrome is a
digit list equal to its reverse. `terms m` is the list [a(1), ..., a(m+1)], and the second smallest
admissible `k` is `Nat.nth P 1` (0-indexed).
-/

namespace OMA.S_oeis_a357314

/-- The decimal digits of `x`, most significant first. -/
def dstr (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- The decimal concatenation of the numbers in `l`, as a digit list. -/
def concat (l : List ℕ) : List ℕ := l.flatMap dstr

/-- `k` is admissible after the terms `l`: it exceeds the last term and the concatenation of
`l` followed by `k` is a palindrome. -/
def Admissible (l : List ℕ) (k : ℕ) : Prop :=
  l.getLastD 0 < k ∧ (concat (l ++ [k])).reverse = concat (l ++ [k])

/-- `terms m` is the list `[a(1), ..., a(m+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => terms m ++ [Nat.nth (Admissible (terms m)) 1]

/-- A357314(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

/-- The tribonacci numbers A000073: 0, 0, 1, 1, 2, 4, 7, 13, ... -/
def trib : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => trib (n + 2) + trib (n + 1) + trib n

namespace A305393

/-- Numbers already taken in `{Y(0)} ∪ {X(k), Y(k) | 1 ≤ k < n}`. -/
def Used (X Y : ℕ → ℕ) (n m : ℕ) : Prop :=
  m = Y 0 ∨ ∃ k, 1 ≤ k ∧ k < n ∧ (m = X k ∨ m = Y k)

/-- Differences forbidden for `Y(n) - X(n)` from earlier rows `1 ≤ k < n`. -/
def Forbidden (X Y : ℕ → ℕ) (n d : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k < n ∧ (d = Y k - X k ∨ d = Y k + X k)

/-- Exact greedy recurrence defining `X = A140100` and `Y = A140101`. -/
def IsGreedyPair (X Y : ℕ → ℕ) : Prop :=
  Y 0 = 0 ∧ X 1 = 1 ∧ Y 1 = 2 ∧
    ∀ n, 2 ≤ n →
      IsLeast {x | 0 < x ∧ ¬ Used X Y n x} (X n) ∧
        IsLeast {y | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} (Y n)

/-- First differences of `A140102`, `a(n) = (Y(n + 1) - X(n + 1)) - (Y(n) - X(n))` (`n ≥ 1`). -/
def a (X Y : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Y (n + 1) - X (n + 1)) - (Y n - X n)

end A305393

/-- The digit lengths are Tribonacci numbers and the concatenation is A305393. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (Nat.digits 10 (a n)).length = trib (n + 2)) ∧
    (∃ X Y : ℕ → ℕ, A305393.IsGreedyPair X Y) ∧
    ∀ X Y : ℕ → ℕ, A305393.IsGreedyPair X Y → ∀ N : ℕ,
      ∃ start : ℕ, ∀ m : ℕ, start ≤ m →
        (concat (terms m)).take N =
          (List.range N).map (fun i => A305393.a X Y (i + 1)) := by
  sorry

end OMA.S_oeis_a357314
