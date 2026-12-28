-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.CodeBounds

noncomputable section
namespace Golay
open Matrix Module

/-- A cut expansion with 2^b terms bounds the size of every nonzero
constant-diagonal submatrix with vanishing off-diagonal entries. -/
private theorem diagonal_size {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : Finset Wire} {b : ℕ} {a : ℂ} (ha : a ≠ 0)
    (h : HasCut (target a) s b) (x y : ι → Bits)
    (hdiag : ∀ v w, target a (mix s (x v) (y w)) = if v = w then a else 0) :
    Fintype.card ι ≤ 2 ^ b := by
  classical
  obtain ⟨f, g, hfg⟩ := h
  let A : Matrix ι (Fin (2^b)) ℂ := Matrix.of fun v i => f (x v) i
  let B : Matrix (Fin (2^b)) ι ℂ := Matrix.of fun i w => g (y w) i
  have hmul : A * B = Matrix.diagonal (fun _ : ι => a) := by
    ext v w
    rw [Matrix.mul_apply, Matrix.diagonal_apply, ← hdiag, hfg]
    rfl
  have bound := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [hmul, Matrix.rank_diagonal] at bound
  simpa [ha] using bound

private theorem mix_pad (s : Finset Wire) (x : ↥s → Binary) (y : ↥sᶜ → Binary) :
    mix s (pad s x) (pad sᶜ y) = pad s x + pad sᶜ y := by
  ext i
  by_cases hi : i ∈ s <;> simp [mix, hi]

def syndromes (s : Finset Wire) : Submodule Binary Message :=
  LinearMap.range (slice s).mulVecLin

/-- Every common syndrome of the two halves labels a row and a column.
Paired labels give a codeword exactly when they agree. -/
theorem common_syndrome_bound {s : Finset Wire} {b : ℕ} {a : ℂ} (ha : a ≠ 0)
    (h : HasCut (target a) s b) :
    finrank Binary ↥(syndromes s ⊓ syndromes sᶜ) ≤ b := by
  classical
  let I := syndromes s ⊓ syndromes sᶜ
  let := Fintype.ofFinite I
  have left (v : I) : ∃ x, (slice s) *ᵥ x = v.val := v.property.1
  have right (v : I) : ∃ y, (slice sᶜ) *ᵥ y = -v.val :=
    (syndromes sᶜ).neg_mem v.property.2
  choose x hx using left
  choose y hy using right
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  have hc : Fintype.card I = 2 ^ finrank Binary I := by
    rw [Module.card_eq_pow_finrank (K := Binary), ZMod.card]
  rw [← hc]
  refine diagonal_size ha h (fun v => pad s (x v)) (fun v => pad sᶜ (y v)) ?_
  intro v w
  rw [target, mix_pad, Matrix.mulVec_add, pad_mulVec, pad_mulVec, hx, hy, ← sub_eq_add_neg]
  simp only [sub_eq_zero, Subtype.val_inj]

theorem cut_rank {s : Finset Wire} {b : ℕ} {a : ℂ} (ha : a ≠ 0)
    (h : HasCut (target a) s b) :
    (slice s).rank + (slice sᶜ).rank ≤ 12 + b := by
  have bound := common_syndrome_bound ha h
  have top := (syndromes s ⊔ syndromes sᶜ).finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at top
  change finrank Binary (syndromes s) + finrank Binary (syndromes sᶜ) ≤ _
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add top bound

private theorem dim_le {w k j t : ℕ}
    (bound : (w - k) * 2 ^ j ≤ w) (excess : w < (w - k) * 2 ^ (t+1)) : j ≤ t := by
  by_contra! hyp
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) hyp
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left _ hp).trans bound)) excess

private theorem shortD_zero {s : Finset Wire} (hk : s.card ≤ 7) :
    finrank Binary (shortD s) ≤ 0 := by
  apply dim_le (shortD_bound s)
  change 16 < (16 - s.card) * 2
  omega

private theorem small_side {s : Finset Wire} {b : ℕ} (hk : s.card ≤ 11)
    (h : (slice s).rank + (slice sᶜ).rank ≤ 12 + b) : min 6 s.card ≤ b := by
  have hc := shortC_rank s
  have hd := shortD_rank s
  have boundC : finrank Binary (shortC s) ≤ 2 := by
    apply dim_le (shortC_bound s)
    change 14 < (14 - s.card) * 8
    omega
  have boundD : finrank Binary (shortD s) ≤ 1 := by
    apply dim_le (shortD_bound s)
    change 16 < (16 - s.card) * 4
    omega
  by_cases hk10 : 10 ≤ s.card
  · omega
  have boundC' : finrank Binary (shortC s) ≤ 1 := by
    apply dim_le (shortC_bound s)
    change 14 < (14 - s.card) * 4
    omega
  by_cases hk8 : 8 ≤ s.card
  · omega
  have boundD' := shortD_zero (s := s) (by omega)
  by_cases hk7 : 7 ≤ s.card
  · omega
  have boundC'' : finrank Binary (shortC s) ≤ 0 := by
    apply dim_le (shortC_bound s)
    change 14 < (14 - s.card) * 2
    omega
  omega

theorem small_cut {s : Finset Wire} {b : ℕ} {a : ℂ} (ha : a ≠ 0)
    (h : HasCut (target a) s b) : min 6 (min s.card (23 - s.card)) ≤ b := by
  have hr := cut_rank ha h
  by_cases hs : s.card ≤ 11
  · have := small_side hs hr
    omega
  · have hsc : sᶜ.card = 23 - s.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have := small_side (s := sᶜ) (b := b) (by omega) (by rw [compl_compl, Nat.add_comm]; exact hr)
    omega

/-- A seven-site cut behind six bonds is the support of a weight-seven
word in the row space. -/
theorem heptad_of_cut {s : Finset Wire} {a : ℂ} (ha : a ≠ 0) (hs : s.card = 7)
    (h : HasCut (target a) s 6) : ∃ u, sites (generatorᵀ.mulVecLin u) = s := by
  have hr := cut_rank ha h
  have hc := shortC_rank s
  have hd := shortD_rank s
  have hz := shortD_zero hs.le
  have hn : shortC s ≠ ⊥ := by
    intro he
    have heq := Submodule.finrank_eq_zero.mpr he
    omega
  obtain ⟨u, hu, hn'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨u, Finset.eq_of_subset_of_card_le (shortC_sites hu) (hs.le.trans (distance_C u hn'))⟩

private theorem sites_sub (x y : Bits) :
    sites (x - y) ⊆ (sites x \ sites y) ∪ (sites y \ sites x) := by
  intro i hi
  rw [mem_sites, Pi.sub_apply] at hi
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_sites]
  exact (show ∀ a b : Binary, a - b ≠ 0 →
    (a ≠ 0 ∧ ¬ b ≠ 0) ∨ (b ≠ 0 ∧ ¬ a ≠ 0) by decide) _ _ hi

theorem overlap_cut {s t : Finset Wire} {a : ℂ} (ha : a ≠ 0)
    (hs : s.card = 7) (ht : t.card = 7)
    (hs' : HasCut (target a) s 6) (ht' : HasCut (target a) t 6)
    (hst : 4 ≤ (s ∩ t).card) : s = t := by
  obtain ⟨u, hu⟩ := heptad_of_cut ha hs hs'
  obtain ⟨v, hv⟩ := heptad_of_cut ha ht ht'
  by_cases he : u = v
  · rw [← hu, ← hv, he]
  have low := distance_C (u - v) (sub_ne_zero.mpr he)
  rw [map_sub] at low
  have upper := (Finset.card_le_card (sites_sub (generatorᵀ.mulVecLin u)
    (generatorᵀ.mulVecLin v))).trans (Finset.card_union_le _ _)
  have bound := low.trans upper
  rw [hu, hv] at bound
  have hst' := Finset.card_sdiff_add_card_inter s t
  have hts' := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at hts'
  omega

/-- All the cut hypotheses needed by the circuit bound, for the prescribed
Golay state and any nonzero common amplitude. -/
theorem strong_target (a : ℂ) (ha : a ≠ 0) : Strong (target a) where
  small _ _ := small_cut ha
  overlap _ _ := overlap_cut ha

end Golay
