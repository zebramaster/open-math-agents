import OMAReductions.R_oeis_a376084_R2
import Mathlib

-- Proof of oeis-a376084.R2.H1
-- Credit: @zebramaster

/-!
# Chebyshev Lower Bound for `n`-Digit Primes (`oeis-a376084.R2.H1`)

We prove `∃ c > 0, ∀ᶠ n in atTop, c * 10 ^ n ≤ n * A006879 n` with `c = 1 / 6`, using only
elementary central binomial coefficient bounds:
1. Upper bound `θ(x) ≤ (2 log 2) * x` for all `x : ℕ`, by strong induction using
   `C(2m + 1, m) ≤ 4^m` and `C(2m, m) ≤ 4^m`.
2. Lower bound `ψ(2m) ≥ (2 log 2) * m - log(2m + 1)` for all `m ≥ 1`, from
   `4^m ≤ (2m + 1) * C(2m, m)` and `p ^ (C(2m, m).factorization p) ≤ 2m`.
3. Prime-power gap `ψ(x) - θ(x) ≤ √x * log x` for all `x ≥ 1`.
4. Combining at `x = 10^(n-1)` and `y = 10^n` gives
   `θ(10^n) - θ(10^(n-1)) ≥ (4/5) (log 2) * 10^n - log(10^n + 1) - √(10^n) * log(10^n) ≥ (1/2) * 10^n`
   for all sufficiently large `n`, hence `(1/6) * 10^n ≤ n * A006879 n`.
-/

namespace OMA.P_oeis_a376084_R2_H1

open OMA.S_oeis_a376084 Filter
open scoped BigOperators

private noncomputable def theta (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log (p : ℝ)

private noncomputable def psi (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (Nat.log p x : ℝ) * Real.log (p : ℝ)

private lemma choose_two_mul_le_four_pow (m : ℕ) : Nat.choose (2 * m) m ≤ 4 ^ m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
  have hle : Nat.choose (2 * m) m ≤ ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have h4 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  omega

private lemma choose_two_mul_add_one_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rwa [hsub] at this
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hle : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    calc Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)
        = ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k := by
            rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k :=
            Finset.sum_le_sum_of_subset hsub
  have h2 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
  omega

private lemma four_pow_le_mul_choose (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hle : ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k ≤
      ∑ _k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m :=
    Finset.sum_le_sum (fun k _ => by
      have h := Nat.choose_le_middle k (2 * m)
      have hd : 2 * m / 2 = m := by omega
      rwa [hd] at h)
  have h4 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  omega

private lemma prime_dvd_choose_of_gt {m n p : ℕ} (hp : p.Prime)
    (h1 : n - m < p) (h2 : m < p) (h3 : p ≤ n) :
    p ∣ Nat.choose n m := by
  have hEq : Nat.choose n m * m.factorial * (n - m).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hdn : p ∣ n.factorial := hp.dvd_factorial.mpr h3
  rw [← hEq] at hdn
  have hnd1 : ¬ p ∣ m.factorial := by
    rw [hp.dvd_factorial]
    omega
  have hnd2 : ¬ p ∣ (n - m).factorial := by
    rw [hp.dvd_factorial]
    omega
  have h12 : p ∣ Nat.choose n m * m.factorial :=
    (hp.dvd_mul.mp hdn).resolve_right hnd2
  exact (hp.dvd_mul.mp h12).resolve_right hnd1

private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {M : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ M) :
    (∏ p ∈ S, p) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hps_prime : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hqp : q.Prime := hps_prime q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd))
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_insert_self p s))
      (ih hps_prime (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private lemma theta_sub_le_of_choose_dvd {a b : ℕ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hdvd : ∀ p : ℕ, p.Prime → a < p → p ≤ b → p ∣ M) :
    theta b - theta a ≤ Real.log (M : ℝ) := by
  let S := (Finset.Ioc a b).filter Nat.Prime
  have hdiff : theta b - theta a = ∑ p ∈ S, Real.log (p : ℝ) := by
    have hunion : (Finset.Icc 1 b).filter Nat.Prime =
        (Finset.Icc 1 a).filter Nat.Prime ∪ S := by
      ext p
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, hpb⟩, hp⟩
        by_cases hpa : p ≤ a
        · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
      · rintro (⟨⟨h1, hpa⟩, hp⟩ | ⟨⟨hap, hpb⟩, hp⟩)
        · exact ⟨⟨h1, le_trans hpa hab⟩, hp⟩
        · exact ⟨⟨by omega, hpb⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) S := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    unfold theta
    rw [hunion, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  have hprod_dvd : (∏ p ∈ S, p) ∣ M :=
    prod_primes_dvd_of_forall_dvd
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
        rcases Finset.mem_Ioc.mp hI with ⟨h1, h2⟩
        exact hdvd p hpr h1 h2)
  have hprod_le : (∏ p ∈ S, p) ≤ M := Nat.le_of_dvd hM hprod_dvd
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hlog_sum : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog_sum]
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hprod_le)

private lemma theta_upper (x : ℕ) : theta x ≤ 2 * Real.log 2 * (x : ℝ) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hx : x ≤ 2
    · interval_cases x
      · simp [theta]
      · have hS : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
        unfold theta
        rw [hS, Finset.sum_empty]
        push_cast; linarith
      · have hS : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
        unfold theta
        rw [hS, Finset.sum_singleton]
        push_cast; linarith
    · by_cases hev : x % 2 = 0
      · let m := x / 2
        have hxm : x = 2 * m := by omega
        have hm_pos : 0 < m := by omega
        have hstep : theta (2 * m) - theta m ≤ Real.log ((4 ^ m : ℕ) : ℝ) := by
          calc theta (2 * m) - theta m
              ≤ Real.log ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
                refine theta_sub_le_of_choose_dvd (by omega) (Nat.choose_pos (by omega)) ?_
                intro p hp h1 h2
                exact prime_dvd_choose_of_gt hp (by omega) h1 h2
            _ ≤ Real.log ((4 ^ m : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
                  (Nat.cast_le.mpr (choose_two_mul_le_four_pow m))
        have hlog4 : Real.log ((4 ^ m : ℕ) : ℝ) = 2 * Real.log 2 * (m : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
          have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
            push_cast; ring
          push_cast; rw [this]; ring
        have hih := ih m (by omega)
        rw [hxm]
        push_cast
        linarith
      · let m := x / 2
        have hxm : x = 2 * m + 1 := by omega
        have hm_pos : 0 < m := by omega
        have hstep : theta (2 * m + 1) - theta (m + 1) ≤ Real.log ((4 ^ m : ℕ) : ℝ) := by
          calc theta (2 * m + 1) - theta (m + 1)
              ≤ Real.log ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) := by
                refine theta_sub_le_of_choose_dvd (by omega) (Nat.choose_pos (by omega)) ?_
                intro p hp h1 h2
                exact prime_dvd_choose_of_gt hp (by omega) (by omega) h2
            _ ≤ Real.log ((4 ^ m : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
                  (Nat.cast_le.mpr (choose_two_mul_add_one_le_four_pow m))
        have hlog4 : Real.log ((4 ^ m : ℕ) : ℝ) = 2 * Real.log 2 * (m : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
          have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
            push_cast; ring
          push_cast; rw [this]; ring
        have hih := ih (m + 1) (by omega)
        rw [hxm]
        push_cast at hih ⊢
        linarith

private lemma psi_lower {m : ℕ} (hm : 1 ≤ m) :
    Real.log 2 * (2 * m : ℝ) - Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ psi (2 * m) := by
  let S := (Finset.Icc 1 (2 * m)).filter Nat.Prime
  have hC_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hC_le_prod : Nat.choose (2 * m) m ≤ ∏ p ∈ S, p ^ Nat.log p (2 * m) := by
    have hfac : Nat.choose (2 * m) m =
        ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
          p ^ (Nat.choose (2 * m) m).factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hC_pos.ne']
      rfl
    rw [hfac]
    have hsub : (Nat.choose (2 * m) m).primeFactors ⊆ S := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ Nat.choose (2 * m) m := Nat.dvd_of_mem_primeFactors hp
      have hle_C : p ≤ Nat.choose (2 * m) m := Nat.le_of_dvd hC_pos hdvd
      have hdvd_f : p ∣ (2 * m).factorial :=
        dvd_trans hdvd ⟨m.factorial * (2 * m - m).factorial, by
          rw [← mul_assoc]
          exact (Nat.choose_mul_factorial_mul_factorial (by omega)).symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hpr.dvd_factorial.mp hdvd_f⟩, hpr⟩
    calc ∏ p ∈ (Nat.choose (2 * m) m).primeFactors, p ^ (Nat.choose (2 * m) m).factorization p
        ≤ ∏ p ∈ (Nat.choose (2 * m) m).primeFactors, p ^ Nat.log p (2 * m) := by
          refine Finset.prod_le_prod' (fun p hp => ?_)
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          refine Nat.pow_le_pow_right hpr.pos ?_
          exact Nat.factorization_choose_le_log (p := p) (n := 2 * m) (k := m)
      _ ≤ ∏ p ∈ S, p ^ Nat.log p (2 * m) := by
          refine Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => ?_)
          exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos
  have h4_le : 4 ^ m ≤ (2 * m + 1) * ∏ p ∈ S, p ^ Nat.log p (2 * m) :=
    le_trans (four_pow_le_mul_choose m) (Nat.mul_le_mul_left _ hC_le_prod)
  have hprod_pos : 0 < ∏ p ∈ S, p ^ Nat.log p (2 * m) :=
    Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
  have hlog_ineq : Real.log ((4 ^ m : ℕ) : ℝ) ≤
      Real.log ((2 * m + 1 : ℕ) : ℝ) + Real.log ((∏ p ∈ S, p ^ Nat.log p (2 * m) : ℕ) : ℝ) := by
    rw [← Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr hprod_pos.ne'), ← Nat.cast_mul]
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h4_le)
  have hlog4 : Real.log ((4 ^ m : ℕ) : ℝ) = Real.log 2 * (2 * m : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    push_cast; rw [this]; ring
  have hlog_prod : Real.log ((∏ p ∈ S, p ^ Nat.log p (2 * m) : ℕ) : ℝ) = psi (2 * m) := by
    rw [Nat.cast_prod, Real.log_prod]
    · unfold psi
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero)
  linarith

private lemma psi_sub_theta_le {x : ℕ} (hx : 1 ≤ x) :
    psi x - theta x ≤ (Nat.sqrt x : ℝ) * Real.log (x : ℝ) := by
  let S := (Finset.Icc 1 x).filter Nat.Prime
  let S₀ := (Finset.Icc 1 (Nat.sqrt x)).filter Nat.Prime
  have hdiff : psi x - theta x = ∑ p ∈ S, ((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ) := by
    unfold psi theta
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => by ring)
  rw [hdiff]
  have hsub : ∑ p ∈ S, ((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ) =
      ∑ p ∈ S₀, ((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, le_trans h2 (Nat.sqrt_le_self x)⟩, hpr⟩
    · intro p hpS hpS₀
      rcases Finset.mem_filter.mp hpS with ⟨hI, hpr⟩
      have hgt : Nat.sqrt x < p := by
        by_contra hle
        push Not at hle
        exact hpS₀ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩, hpr⟩)
      have hlt_sq : x < p ^ 2 := by
        have h1 := Nat.lt_succ_sqrt x
        have h2 : Nat.sqrt x + 1 ≤ p := hgt
        nlinarith
      have hlog_eq : Nat.log p x = 1 := by
        apply le_antisymm
        · by_contra hgt1
          push Not at hgt1
          have hpow : p ^ 2 ≤ x :=
            le_trans (Nat.pow_le_pow_right hpr.pos hgt1) (Nat.pow_log_le_self p (by omega))
          omega
        · exact Nat.le_log_of_pow_le hpr.one_lt (by
            simpa using (Finset.mem_Icc.mp hI).2)
      simp [hlog_eq]
  rw [hsub]
  calc ∑ p ∈ S₀, ((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)
      ≤ ∑ _p ∈ S₀, Real.log (x : ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hpow : (p ^ Nat.log p x : ℝ) ≤ (x : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self p (by omega)
        have hlog_le : (Nat.log p x : ℝ) * Real.log (p : ℝ) ≤ Real.log (x : ℝ) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hpr.pos) _) hpow
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
        nlinarith
    _ = (S₀.card : ℝ) * Real.log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt x : ℝ) * Real.log (x : ℝ) := by
        have hcard : S₀.card ≤ Nat.sqrt x := by
          calc S₀.card ≤ (Finset.Icc 1 (Nat.sqrt x)).card := Finset.card_filter_le _ _
            _ = Nat.sqrt x := by simp
        have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlogx_nn

private lemma log_ten_lt_three : Real.log (10 : ℝ) < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [← h3]
  nlinarith [sq_nonneg (Real.exp 1)]

private lemma theta_gap_le_A006879 {n : ℕ} (hn : 1 ≤ n) :
    theta (10 ^ n) - theta (10 ^ (n - 1)) ≤ (A006879 n : ℝ) * ((n : ℝ) * Real.log 10) := by
  let S := (Finset.Ioc (10 ^ (n - 1)) (10 ^ n)).filter Nat.Prime
  have hdiff : theta (10 ^ n) - theta (10 ^ (n - 1)) = ∑ p ∈ S, Real.log (p : ℝ) := by
    have hle : 10 ^ (n - 1) ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have hunion : (Finset.Icc 1 (10 ^ n)).filter Nat.Prime =
        (Finset.Icc 1 (10 ^ (n - 1))).filter Nat.Prime ∪ S := by
      ext p
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, hpb⟩, hp⟩
        by_cases hpa : p ≤ 10 ^ (n - 1)
        · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
      · rintro (⟨⟨h1, hpa⟩, hp⟩ | ⟨⟨hap, hpb⟩, hp⟩)
        · exact ⟨⟨h1, le_trans hpa hle⟩, hp⟩
        · exact ⟨⟨le_trans (Nat.one_le_pow _ _ (by decide)) (le_of_lt hap), hpb⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 1 (10 ^ (n - 1))).filter Nat.Prime) S := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    unfold theta
    rw [hunion, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  have hcard_le : S.card ≤ A006879 n := by
    let T : Set ℕ := {p : ℕ | p.Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n}
    have hTfin : T.Finite := (Set.finite_Iio (10 ^ n)).subset (fun p hp => hp.2.2)
    have hsub : (S : Set ℕ) ⊆ T := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      rcases Finset.mem_Ioc.mp hI with ⟨h1, h2⟩
      have hne : p ≠ 10 ^ n := by
        intro hEq
        subst hEq
        have hnot : ¬ (10 ^ n).Prime := by
          have hdvd : 2 ∣ 10 ^ n := dvd_pow (by decide) (by omega)
          intro hpr'
          rcases hpr'.eq_one_or_self_of_dvd 2 hdvd with h | h
          · omega
          · have : 10 ≤ 10 ^ n := by
              calc 10 = 10 ^ 1 := by ring
                _ ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
            omega
        exact hnot hpr
      exact ⟨hpr, le_of_lt h1, lt_of_le_of_ne h2 hne⟩
    have := Set.ncard_le_ncard hsub hTfin
    rw [Set.ncard_coe_finset] at this
    exact this
  have hlog_pos : 0 ≤ (n : ℝ) * Real.log 10 := by
    have : 0 ≤ Real.log (10 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  calc ∑ p ∈ S, Real.log (p : ℝ)
      ≤ ∑ _p ∈ S, ((n : ℝ) * Real.log 10) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
        have hle : (p : ℝ) ≤ (10 : ℝ) ^ n := by
          exact_mod_cast (Finset.mem_Ioc.mp hI).2
        have := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hle
        rwa [Real.log_pow] at this
    _ = (S.card : ℝ) * ((n : ℝ) * Real.log 10) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A006879 n : ℝ) * ((n : ℝ) * Real.log 10) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hlog_pos

end OMA.P_oeis_a376084_R2_H1

theorem OMA.solution : OMA.R_oeis_a376084_R2.H1 := by
  refine ⟨1 / 6, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨12, fun n hn => ?_⟩
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog10 : Real.log (10 : ℝ) < 3 := OMA.P_oeis_a376084_R2_H1.log_ten_lt_three
  have hy_eq : 10 ^ n = 2 * (5 * 10 ^ (n - 1)) := by
    have hsplit : 10 ^ n = 10 * 10 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    omega
  have hm_pos : 1 ≤ 5 * 10 ^ (n - 1) := by
    have : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hpsi_lo := OMA.P_oeis_a376084_R2_H1.psi_lower hm_pos
  rw [← hy_eq] at hpsi_lo
  have hgap := OMA.P_oeis_a376084_R2_H1.psi_sub_theta_le (Nat.one_le_pow n 10 (by decide))
  have hth_hi := OMA.P_oeis_a376084_R2_H1.theta_upper (10 ^ (n - 1))
  have hA := OMA.P_oeis_a376084_R2_H1.theta_gap_le_A006879 (by omega : 1 ≤ n)
  have hlog_y : Real.log ((10 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 10 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hlog_yp1 : Real.log ((10 ^ n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * 3 + 1 := by
    have hle : ((10 ^ n + 1 : ℕ) : ℝ) ≤ 2 * ((10 ^ n : ℕ) : ℝ) := by
      have : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
      exact_mod_cast (show 10 ^ n + 1 ≤ 2 * 10 ^ n by omega)
    have h1 : Real.log ((10 ^ n + 1 : ℕ) : ℝ) ≤ Real.log (2 * ((10 ^ n : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) hle
    have h2 : Real.log (2 * ((10 ^ n : ℕ) : ℝ)) = Real.log 2 + (n : ℝ) * Real.log 10 := by
      rw [Real.log_mul (by norm_num) (by positivity), hlog_y]
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hpow_split : ((10 ^ n : ℕ) : ℝ) = 10 * ((10 ^ (n - 1) : ℕ) : ℝ) := by
    have hsplit : 10 ^ n = 10 * 10 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    exact_mod_cast hsplit
  have herr : Real.log ((10 ^ n + 1 : ℕ) : ℝ) +
      (Nat.sqrt (10 ^ n) : ℝ) * Real.log ((10 ^ n : ℕ) : ℝ) ≤
      (0.05 : ℝ) * ((10 ^ n : ℕ) : ℝ) := by
    have hlog_nn : 0 ≤ Real.log ((10 ^ n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_pow n 10 (by decide))
    have hlog_bd : Real.log ((10 ^ n : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      rw [hlog_y]; nlinarith
    have hsq2 : Nat.sqrt (10 ^ n) * (100 * n) ≤ 10 ^ n := by
      have hsub : ∀ k : ℕ, 12 ≤ k → (100 * k) ^ 2 ≤ 10 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk12 : 12 ≤ k
          · have := ih hk12
            have hstep : (100 * (k + 1)) ^ 2 ≤ 10 * (100 * k) ^ 2 := by nlinarith
            rw [pow_succ 10 k]
            nlinarith
          · have : k = 11 := by omega
            subst this
            norm_num
      have hsqn : Nat.sqrt (10 ^ n) ^ 2 ≤ 10 ^ n := Nat.sqrt_le' (10 ^ n)
      have hlinn : (100 * n) ^ 2 ≤ 10 ^ n := hsub n hn
      nlinarith
    have hbd : (Nat.sqrt (10 ^ n) : ℝ) * (100 * (n : ℝ)) ≤ ((10 ^ n : ℕ) : ℝ) := by
      exact_mod_cast hsq2
    have hsqrt_err : (Nat.sqrt (10 ^ n) : ℝ) * Real.log ((10 ^ n : ℕ) : ℝ) ≤
        (0.04 : ℝ) * ((10 ^ n : ℕ) : ℝ) := by
      nlinarith
    have hlog_err : Real.log ((10 ^ n + 1 : ℕ) : ℝ) ≤ (0.01 : ℝ) * ((10 ^ n : ℕ) : ℝ) := by
      have hlin3 : 100 * (3 * n + 1) ≤ 10 ^ n := by
        have hsub : ∀ k : ℕ, 12 ≤ k → 100 * (3 * k + 1) ≤ 10 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk12 : 12 ≤ k
            · have := ih hk12; rw [pow_succ]; omega
            · have : k = 11 := by omega
              rw [this]; norm_num
        exact hsub n hn
      have : (100 : ℝ) * (3 * (n : ℝ) + 1) ≤ ((10 ^ n : ℕ) : ℝ) := by exact_mod_cast hlin3
      linarith
    linarith
  have hmain : (0.5 : ℝ) * ((10 ^ n : ℕ) : ℝ) ≤
      OMA.P_oeis_a376084_R2_H1.theta (10 ^ n) -
      OMA.P_oeis_a376084_R2_H1.theta (10 ^ (n - 1)) := by
    have h1 : Real.log 2 * (2 * ((5 * 10 ^ (n - 1) : ℕ) : ℝ)) =
        Real.log 2 * ((10 ^ n : ℕ) : ℝ) := by
      rw [hpow_split]; push_cast; ring
    have hpos_y : (0 : ℝ) < ((10 ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by decide : 0 < 10)
    nlinarith
  have hfinal : (0.5 : ℝ) * ((10 ^ n : ℕ) : ℝ) ≤
      (OMA.S_oeis_a376084.A006879 n : ℝ) * ((n : ℝ) * 3) := by
    have h3 : (OMA.S_oeis_a376084.A006879 n : ℝ) * ((n : ℝ) * Real.log 10) ≤
        (OMA.S_oeis_a376084.A006879 n : ℝ) * ((n : ℝ) * 3) := by
      have hnn : 0 ≤ (OMA.S_oeis_a376084.A006879 n : ℝ) * (n : ℝ) := by positivity
      nlinarith
    linarith
  have h10cast : (10 : ℝ) ^ n = ((10 ^ n : ℕ) : ℝ) := by push_cast; rfl
  rw [h10cast]
  linarith
