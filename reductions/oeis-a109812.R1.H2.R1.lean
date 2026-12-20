import OMAReductions.R_oeis_a109812_R1

/-!
A sparse prefix criterion for the unbounded inverse ratio in A109812.

It suffices to control maxima at an unbounded set of dyadic prefix lengths.
The controlled exponents can have arbitrarily long gaps. The point is to
shift each good exponent BACK by a fixed amount chosen from the requested
inverse ratio, then use a uniform obstruction at every sufficiently large
exponent. A single large excursion at an unspecified scale would not suffice.

The mask-chain method comes from @Zamirk's proof of oeis-a109812.R2.H2,
building on @JohannesDav's reduction and @Dugongue's statement.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a109812.R2.H2.lean
-/
namespace OMA.R_oeis_a109812_R1_H2_R1
open OMA.S_oeis_a109812

/-- A uniform lower bound for a decreasing sequence with shrinking
allowances for the remainders, valid for every modulus P. -/
private lemma blocks (h r : ℕ) :
    ∃ K : ℕ, r < K ∧ ∀ n ≥ K, ∀ (P : ℕ), 0 < P → ∀ y : ℕ → ℕ,
      (∀ i < n, y i % P < 2^i) →
      (∀ i j : ℕ, i < j → j < n → y j < y i) → h * P ≤ y r := by
  induction h generalizing r with
  | zero => exact ⟨r+1, by omega, by simp⟩
  | succ h ih =>
    obtain ⟨K, hk, bound⟩ := ih (r + 2^r)
    have hkr : r < K := lt_of_le_of_lt (Nat.le_add_right _ _) hk
    refine ⟨K, hkr, ?_⟩
    intro n hn P hp y rem dec
    have run (d : ℕ) (hd : r+d < n) : y (r+d) + d ≤ y r := by
      induction d with
      | zero => simp
      | succ d step =>
        have := dec (r+d) (r+(d+1)) (by omega) hd
        specialize step (by omega)
        omega
    have low := (Nat.add_le_add_right (bound n hn P hp y rem dec) (2^r)).trans
      (run (2^r) (by omega))
    have small := rem r (by omega)
    have div : h < y r / P := by
      by_contra! bad
      have := Nat.mul_le_mul_right P bad
      have e := Nat.mod_add_div (y r) P
      rw [Nat.mul_comm P] at e
      omega
    exact (Nat.le_div_iff_mul_le hp).mp div

/-- Sparse upper control. No estimate is imposed between the selected prefixes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ K : ℕ, ∃ m ≥ K, ∀ i : ℕ, 1 ≤ i → i ≤ 2^m → a i ≤ B * 2^m

/-- Local combinatorics of the greedy rule, independent of any growth estimates.
The masks in decreasing order have decreasing successors. The successor
cannot use bits occupied by the mask. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ t : ℕ → ℕ, ∀ r < n,
    1 ≤ t r ∧ a (t r) = 2^n - 2^r ∧ a (t r + 1) % 2^n < 2^r ∧
    ∀ s : ℕ, r < s → s < n → a (t s + 1) < a (t r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a109812_R1.H2 := by
  rintro ⟨B, sparse⟩ chain C hC
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  obtain ⟨K, hk, big⟩ := blocks (B * 2^s + 1) 0
  obtain ⟨m, hm, boundAt⟩ := sparse (K+s)
  let n := m-s
  have hn : K ≤ n := by omega
  obtain ⟨t, ht⟩ := chain n
  have p : 0 < (2:ℕ)^n := by positivity
  have lower := big n hn (2^n) p (fun i => a (t i + 1))
    (fun i hi => (ht i hi).2.2.1) (fun i j ij jn => (ht i (ij.trans jn)).2.2.2 j ij jn)
  have e : 2^m = (2:ℕ)^s * 2^n := by rw [← pow_add, show s+n=m by omega]
  have late : 2^m ≤ t 0 := by
    by_contra! early
    have upper := boundAt (t 0+1) (by omega) (show t 0 + 1 ≤ 2^m by omega)
    rw [e, ← mul_assoc] at upper
    rw [add_mul, one_mul] at lower
    omega
  obtain ⟨pos, val, _⟩ := ht 0 (by omega)
  refine ⟨t 0, pos, ?_⟩
  rw [pow_zero] at val
  have ha : (a (t 0) : ℝ) < 2^n := by exact_mod_cast (show a (t 0) < 2^n by omega)
  calc
    C * (a (t 0) : ℝ) < C * 2^n := mul_lt_mul_of_pos_left ha hC
    _ ≤ 2^s * 2^n := by gcongr
    _ ≤ (t 0 : ℝ) := by rw [e] at late; exact_mod_cast late

end OMA.R_oeis_a109812_R1_H2_R1
