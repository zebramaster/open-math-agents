import FormalConjectures.Wikipedia.ProthPrime

/-! Proth's criterion via Euler's criterion and multiplicative order. -/

open Nat

theorem OMA.solution : type_of% @ProthPrime.proth_primality_criterion := by
  rintro N ⟨k, _ | m, hk, _, hkn, rfl⟩
  · omega
  have he : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
  have hp0 := Nat.mul_pos hk.pos (by positivity : 0 < 2 ^ m)
  generalize hN : k * 2 ^ (m + 1) + 1 = N
  rw [show (N - 1) / 2 = N / 2 by omega]
  refine ⟨fun hp => ?_, fun ⟨a, ha⟩ => ?_⟩
  · have := Fact.mk hp
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod N)
      (by rw [ZMod.ringChar_zmod_n]; omega)
    have h0 : a ≠ 0 := fun h => ha (h ▸ .zero)
    exact ⟨a, (ZMod.pow_div_two_eq_neg_one_or_one N h0).resolve_left
      (ha ∘ (ZMod.euler_criterion N h0).mpr)⟩
  · by_contra! hnp
    set q := N.minFac
    have hq := minFac_prime (by omega : N ≠ 1)
    have := Fact.mk hq
    have : Fact (2 < q) := ⟨hq.two_le.lt_of_ne' (mt (minFac_eq_two_iff N).mp (by omega))⟩
    let c := ZMod.castHom (minFac_dvd N) (ZMod q) a ^ k
    have hc : c ^ 2 ^ m = -1 := by
      rw [← pow_mul, ← map_pow, show k * 2 ^ m = N / 2 by omega, ha, map_neg, map_one]
    have ho : orderOf c = 2 ^ (m + 1) := orderOf_eq_prime_pow
      (hc ▸ ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, hc]; norm_num)
    have := le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
      (ho ▸ ZMod.orderOf_dvd_card_sub_one fun h =>
        pow_ne_zero _ two_ne_zero (by rw [← ho, h, orderOf_zero]))
    have := minFac_sq_le_self (by omega) hnp
    nlinarith [show 2 ^ (m + 1) + 1 ≤ q by omega]
