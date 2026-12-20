import OMAReductions.R_oeis_a006512_R3_H1_R1
import Mathlib

/-!
A quantitative form of the central binomial coefficient argument.
The small-factor estimate follows Mathlib.NumberTheory.Bertrand
(Patrick Stevens and Bolton Bailey, Apache 2.0). We retain every prime
in (n, 2n] and use the slack in the exponent to count them.
-/

open Nat Finset

namespace ShiftedPrimeCount

private theorem upper (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2*n) ^ (sqrt (2*n)) * 4 ^ (2*n/3) *
      (2*n) ^ ((Ioc n (2*n)).filter Nat.Prime).card := by
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  let S := (range (2*n/3+1)).filter Nat.Prime
  let T := (Ioc n (2*n)).filter Nat.Prime
  have h2 : 1 ≤ 2*n := by omega
  have split : centralBinom n = (∏ p ∈ S, f p) * ∏ p ∈ T, f p := by
    have dis : Disjoint S T := by
      apply disjoint_left.mpr
      intro p hp ht
      simp only [S,T,mem_filter,mem_range,mem_Ioc] at hp ht
      omega
    rw [← prod_union dis,← n.prod_pow_factorization_centralBinom]
    symm
    apply prod_subset
    · intro p hp
      simp only [S,T,mem_union,mem_filter,mem_range,mem_Ioc] at hp ⊢
      omega
    intro p hp h
    by_cases pr : p.Prime
    · simp only [S,T,mem_union,mem_filter,mem_range,mem_Ioc,pr,and_true] at h hp
      have pn : p ≤ n := by omega
      have e : 2*n < 3*p := by omega
      exact (congrArg (p ^ ·)
        (factorization_centralBinom_of_two_mul_self_lt_three_mul hn pn e)).trans (pow_zero _)
    · simp [f,factorization_eq_zero_of_not_prime _ pr]
  have small : (∏ p ∈ S, f p) ≤ (2*n) ^ sqrt (2*n) * 4 ^ (2*n/3) := by
    rw [← prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (prod_le_prod' (fun p _ => (?_ : f p ≤ 2*n))).trans ?_
      · exact pow_factorization_choose_le h2
      rw [prod_const]
      apply pow_right_mono₀ h2
      have sub : S.filter (· ≤ sqrt (2*n)) ⊆ Icc 1 (sqrt (2*n)) := by
        intro p hp
        obtain ⟨ps,le⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_filter.mp ps).2.one_lt.le,le⟩
      simpa using card_le_card sub
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (prod_le_prod' (fun p hp => (?_ : f p ≤ p))).trans ?_
      · obtain ⟨ps,gt⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (mem_filter.mp ps).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp gt))
      exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
        (mem_filter.mp hp).2.one_lt.le
  rw [split]
  apply Nat.mul_le_mul small
  simpa [T] using (prod_le_prod' (s := T) (f := f) (g := fun _ => 2*n)
    (fun _ _ => pow_factorization_choose_le h2))


private theorem count (z : ℕ) (hz : 100 ≤ z) :
    z ^ 5 ≤ 60 * (Nat.log 2 (z + 1) + 1) *
      ((Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter Nat.Prime).card := by
  let n := z^5/2-1
  let L := Nat.log 2 (z+1)+1
  let t := ((Ioc n (2*n)).filter Nat.Prime).card
  have z5 : 100 ≤ z^5 := hz.trans (Nat.le_self_pow (by decide) z)
  have hn : 4 ≤ n := by unfold n; omega
  have hz' : 2*n ≤ z^5 := by unfold n; omega
  have sn : sqrt (2*n) ≤ z^3 := by
    have h6 : 2*n ≤ (z^3)^2 := by
      rw [← pow_mul]
      exact hz'.trans (Nat.pow_le_pow_right (by omega) (by decide))
    simpa [sq] using Nat.sqrt_le_sqrt h6
  have hL : L ≤ z+2 := by unfold L; have := Nat.log_le_self 2 (z+1); omega
  have lift2 : 2*n ≤ 2^(5*L) := by
    rw [mul_comm 5, pow_mul]
    exact hz'.trans (Nat.pow_le_pow_left (by
      have h : z+1 < 2^L := Nat.lt_pow_succ_log_self (by decide) (z+1)
      omega) _)
  have ub := upper n (by omega)
  have cmp : (2:ℕ)^(2*n) < 2^(5*L*(1+sqrt (2*n)) + 2*(2*n/3) + 5*L*t) := by
    calc
      _ = 4^n := by rw [pow_mul]; rfl
      _ < n * centralBinom n := four_pow_lt_mul_centralBinom n hn
      _ ≤ 2^(5*L) * ((2^(5*L))^sqrt (2*n) * 4^(2*n/3) * (2^(5*L))^t) :=
        Nat.mul_le_mul ((show n ≤ 2*n by omega).trans lift2)
          (ub.trans (Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lift2 _))
            (Nat.pow_le_pow_left lift2 _)))
      _ = _ := by
        rw [show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_mul,← pow_mul,
          ← mul_assoc,← mul_assoc,← pow_add,← pow_add,← pow_add]
        congr 1
        ring
  have expo := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp cmp
  have loss : 6 * (5*L*(1+sqrt (2*n))) ≤ z^5 := by
    have b : 1+sqrt (2*n) ≤ 2*z^3 := by
      have := Nat.le_self_pow (by decide : 3 ≠ 0) z
      omega
    have a' : L ≤ z+2 := hL
    have := Nat.mul_le_mul a' b
    nlinarith only [this, Nat.mul_le_mul_right (z^4) hz, Nat.mul_le_mul_right (z^3) hz]
  have final : z^5 ≤ 60 * L * t := by
    have : z^5 ≤ 2*n+3 := by unfold n; omega
    rw [show 60 * L * t = 12 * (5*L*t) by ring]
    omega
  apply final.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  simp only [mem_filter,mem_Ioc,n] at hx ⊢
  exact ⟨by omega,hx.2⟩

end ShiftedPrimeCount

theorem OMA.solution : OMA.R_oeis_a006512_R3_H1_R1.H1 :=
  ⟨60,100,by decide,ShiftedPrimeCount.count⟩
