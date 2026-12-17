import OMAStatements.S_mse_2279379

-- Credit: @zebramaster
open OMA.S_mse_2279379

namespace CycleBound
open Real
-- Expand at 1/5 and 1/7 to enclose log(3/2) and log(4/3).
set_option maxHeartbeats 4000000 in
lemma logs :
    693147180559945309417232121458176568 / 10^36 < log 2 ∧
    log 2 < 693147180559945309417232121458176569 / 10^36 ∧
    1098612288668109691395245236922525704 / 10^36 < log 3 ∧
    log 3 < 1098612288668109691395245236922525705 / 10^36 := by
  have a := Real.sum_range_le_log_div (x := 1/5) (by norm_num) (by norm_num) 27
  have b := Real.log_div_le_sum_range_add (x := 1/5) (by norm_num) (by norm_num) 27
  have c := Real.sum_range_le_log_div (x := 1/7) (by norm_num) (by norm_num) 23
  have d := Real.log_div_le_sum_range_add (x := 1/7) (by norm_num) (by norm_num) 23
  rw [show (1+(1:ℝ)/5)/(1-1/5) = 3/2 by norm_num,
    log_div (by norm_num) (by norm_num)] at a b
  rw [show (1+(1:ℝ)/7)/(1-1/7) = 2^2/3 by norm_num,
    log_div (by norm_num) (by norm_num), log_pow] at c d
  norm_num [Finset.sum_range_succ] at a b c d
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma odd_log {x M : ℕ} (hm : 0 < M) (hx : M ≤ x) :
    log x + log 3 ≤ log (3*(x:ℝ)+1) ∧
    log (3*(x:ℝ)+1) ≤ log x + log 3 + 1 / (3*(M:ℝ)) := by
  have h : 0 < (M:ℝ) := by exact_mod_cast hm
  have he : (M:ℝ) ≤ x := by exact_mod_cast hx
  have hp : 0 < (x:ℝ) := h.trans_le he
  have e : log (3*(x:ℝ)+1) = log 3 + log x + log (1 + 1/(3*(x:ℝ))) := by
    rw [← log_mul (by norm_num) hp.ne', ← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [e]
  have ha : 0 ≤ log (1 + 1/(3*(x:ℝ))) := log_nonneg (by simp)
  have hb := log_le_sub_one_of_pos (show 0 < 1 + 1/(3*(x:ℝ)) by positivity)
  have hc : 1/(3*(x:ℝ)) ≤ 1/(3*(M:ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
  constructor <;> linarith

lemma walk (x M n : ℕ) (hm : 0 < M) (hs : ∀ i < n, M ≤ (step^[i]) x) :
    log x + odds x n * (log 3 + log 2) ≤ log ((step^[n]) x) + n * log 2 ∧
    log ((step^[n]) x) + n * log 2 ≤
      log x + odds x n * (log 3 + log 2 + 1/(3*(M:ℝ))) := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (fun i hi => hs i (by omega))
    let y := (step^[n]) x
    have hy : M ≤ y := hs n (by omega)
    change log x + _ ≤ log (y:ℝ) + _ at hl
    change log (y:ℝ) + _ ≤ _ at hu
    have ho : odds x (n+1) = odds x n + if y % 2 = 1 then 1 else 0 := by
      simp [odds, Finset.range_add_one, Finset.filter_insert, y, apply_ite Finset.card]
      split <;> simp
    rw [ho, Function.iterate_succ_apply']
    change _ ≤ log ((step y):ℝ) + _ ∧ log ((step y):ℝ) + _ ≤ _
    by_cases h : y % 2 = 0
    · have he : (y:ℝ) = 2 * (step y:ℝ) := by
        exact_mod_cast (show y = 2 * step y by simp [step,h]; omega)
      have hp : 0 < (step y:ℝ) := by
        exact_mod_cast (show 0 < step y by simp [step,h]; omega)
      have heq := congrArg log he
      rw [log_mul (by norm_num) hp.ne'] at heq
      simp only [h, zero_ne_one, if_false, add_zero, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
    · have ho' : y % 2 = 1 := by omega
      obtain ⟨ha,hb⟩ := odd_log hm hy
      simp only [step, one_ne_zero, if_false, ho', if_true, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        Nat.cast_ofNat]
      constructor <;> linarith

/-- Adjacent fractions force a lower bound on numerator and denominator. -/
lemma gap (a b c d n k : ℕ) (det : b*c = a*d + 1)
    (lo : a*k < b*n) (hi : d*n < c*k) : b+d ≤ k ∧ a+c ≤ n := by
  constructor
  · nlinarith only [Nat.mul_le_mul_left d (Nat.succ_le_of_lt lo),
      Nat.mul_le_mul_left b (Nat.succ_le_of_lt hi), congrArg (fun t => t*k) det]
  · nlinarith only [Nat.mul_le_mul_left c (Nat.succ_le_of_lt lo),
      Nat.mul_le_mul_left a (Nat.succ_le_of_lt hi), congrArg (fun t => t*n) det]

lemma bound (x n M a b c d : ℕ) (hn : 0 < n) (hc : (step^[n]) x = x)
    (hm : 0 < M) (det : b*c = a*d+1)
    (lo : a * log 2 < b * (log 3 + log 2))
    (hi : d * (log 3 + log 2 + 1/(3*(M:ℝ))) < c * log 2) :
    (∃ i < n, (step^[i]) x < M) ∨ (b+d ≤ odds x n ∧ a+c ≤ n) := by
  by_cases h : ∃ i < n, (step^[i]) x < M
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨hl,hu⟩ := walk x M n hm h
  rw [hc] at hl hu
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hk : 0 < (odds x n : ℝ) := by
    by_contra! he
    have hz : (odds x n : ℝ) = 0 := le_antisymm he (by positivity)
    rw [hz, zero_mul] at hu
    linarith [mul_pos (show (0:ℝ) < n by exact_mod_cast hn) hp]
  apply gap a b c d _ _ det
  · have h1 : (a:ℝ)*odds x n < (b:ℝ)*n := by
      apply lt_of_mul_lt_mul_right _ hp.le
      linarith only [mul_lt_mul_of_pos_right lo hk, mul_le_mul_of_nonneg_left hl
        (show 0 ≤ (b:ℝ) by positivity)]
    exact_mod_cast h1
  · have h2 : (d:ℝ)*n < (c:ℝ)*odds x n := by
      apply lt_of_mul_lt_mul_right _ hp.le
      linarith only [mul_lt_mul_of_pos_right hi hk, mul_le_mul_of_nonneg_left hu
        (show 0 ≤ (d:ℝ) by positivity)]
    exact_mod_cast h2

end CycleBound
open CycleBound

theorem OMA.solution : type_of% @OMA.S_mse_2279379.main := by
  intro x n _hx hn hc
  obtain ⟨h1,h2,h3,h4⟩ := logs
  constructor
  · apply bound x n (2^71) 169239080334 65470613321 17026679261 6586818670 hn hc
    · norm_num
    · norm_num
    · norm_num; linarith
    · norm_num; linarith
  · apply bound x n (2^100) 1250127478260940 483615324366283 7365185422967707 2849242656677982 hn hc
    · norm_num
    · norm_num
    · norm_num; linarith
    · norm_num; linarith
