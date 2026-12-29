import OMAReductions.R_opg_kneser_poulsen_conjecture_R2

-- Proof of step opg-kneser-poulsen-conjecture.R2.H1
-- Credit: @zebramaster

/-!
Zero- and one-dimensional Kneser-Poulsen theorem for nonempty unit-ball families

For `n = 0` and `m ≥ 1`, `EuclideanSpace ℝ (Fin 0)` is a subsingleton, so both unions of closed
unit balls equal `Set.univ` and have identical measure.

For `n = 1`, composing `(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm` with
`MeasurableEquiv.funUnique (Fin 1) ℝ` identifies `EuclideanSpace ℝ (Fin 1)` measure-preservingly
and isometrically with `ℝ`, sending each closed unit ball `closedBall x 1` to the closed interval
`Set.Icc (x 0 - 1) (x 0 + 1)`. Sorting the centers `q` via `Tuple.sort` gives a monotone sequence
`b 0 ≤ b 1 ≤ ... ≤ b (m - 1)` whose union of length-2 intervals has exact Lebesgue measure
`ENNReal.ofReal 2 + ∑ k ∈ range (m - 1), ENNReal.ofReal (min 2 (b (k + 1) - b k))`.
Applying the same permutation to `p` gives centers `a 0, ..., a (m - 1)` with
`|a (k + 1) - a k| ≤ b (k + 1) - b k`, and subadditivity on successive set differences
`Icc (a (k + 1) - 1) (a (k + 1) + 1) \ Icc (a k - 1) (a k + 1)` bounds the volume of the union
above by `ENNReal.ofReal 2 + ∑ k ∈ range (m - 1), ENNReal.ofReal (min 2 |a (k + 1) - a k|)`.
-/

open MeasureTheory Metric Set Finset

namespace OMA.Proof_opg_kneser_poulsen_conjecture_R2_H1

private lemma volume_Icc_sdiff_Icc_le (x y : ℝ) :
    volume (Icc (y - 1) (y + 1) \ Icc (x - 1) (x + 1)) ≤
      ENNReal.ofReal (min 2 |y - x|) := by
  by_cases h2 : 2 ≤ |y - x|
  · rw [min_eq_left h2]
    calc volume (Icc (y - 1) (y + 1) \ Icc (x - 1) (x + 1))
        ≤ volume (Icc (y - 1) (y + 1)) := measure_mono Set.sdiff_subset
      _ = ENNReal.ofReal ((y + 1) - (y - 1)) := Real.volume_Icc
      _ = ENNReal.ofReal 2 := by ring_nf
  · push Not at h2
    rw [min_eq_right h2.le]
    rcases le_or_gt x y with hxy | hyx
    · have hsub : Icc (y - 1) (y + 1) \ Icc (x - 1) (x + 1) ⊆ Ioc (x + 1) (y + 1) := by
        intro t ht
        rcases ht with ⟨⟨hy1, hy2⟩, hnx⟩
        refine ⟨?_, hy2⟩
        by_contra hle
        push Not at hle
        exact hnx ⟨by linarith, hle⟩
      calc volume (Icc (y - 1) (y + 1) \ Icc (x - 1) (x + 1))
          ≤ volume (Ioc (x + 1) (y + 1)) := measure_mono hsub
        _ = ENNReal.ofReal ((y + 1) - (x + 1)) := Real.volume_Ioc
        _ = ENNReal.ofReal |y - x| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
            ring_nf
    · have hsub : Icc (y - 1) (y + 1) \ Icc (x - 1) (x + 1) ⊆ Ico (y - 1) (x - 1) := by
        intro t ht
        rcases ht with ⟨⟨hy1, hy2⟩, hnx⟩
        refine ⟨hy1, ?_⟩
        by_contra hle
        push Not at hle
        exact hnx ⟨hle, by linarith⟩
      calc volume (Icc (y - 1) (y + 1) \ Icc (x - 1) (x + 1))
          ≤ volume (Ico (y - 1) (x - 1)) := measure_mono hsub
        _ = ENNReal.ofReal ((x - 1) - (y - 1)) := Real.volume_Ico
        _ = ENNReal.ofReal |y - x| := by
            rw [abs_of_neg (sub_neg.mpr hyx)]
            ring_nf

private lemma volume_biUnion_Icc_le (a : ℕ → ℝ) :
    ∀ r : ℕ,
      volume (⋃ k ∈ Finset.range (r + 1), Icc (a k - 1) (a k + 1)) ≤
        ENNReal.ofReal 2 +
          ∑ k ∈ Finset.range r, ENNReal.ofReal (min 2 |a (k + 1) - a k|) := by
  intro r
  induction r with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.mem_singleton, iUnion_iUnion_eq_left,
      Finset.range_zero, Finset.sum_empty, add_zero]
    rw [Real.volume_Icc]
    have h : (a 0 + 1) - (a 0 - 1) = 2 := by ring
    rw [h]
  | succ r ih =>
    let U := ⋃ k ∈ Finset.range (r + 1), Icc (a k - 1) (a k + 1)
    have hsplit : (⋃ k ∈ Finset.range (r + 2), Icc (a k - 1) (a k + 1)) ⊆
        U ∪ (Icc (a (r + 1) - 1) (a (r + 1) + 1) \ Icc (a r - 1) (a r + 1)) := by
      intro t ht
      rw [mem_iUnion₂] at ht
      obtain ⟨k, hk, htk⟩ := ht
      rw [Finset.mem_range] at hk
      by_cases hkr : k < r + 1
      · left
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkr, htk⟩
      · have hkeq : k = r + 1 := by omega
        subst hkeq
        by_cases htr : t ∈ Icc (a r - 1) (a r + 1)
        · left
          exact mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_self r), htr⟩
        · right
          exact ⟨htk, htr⟩
    calc volume (⋃ k ∈ Finset.range (r + 2), Icc (a k - 1) (a k + 1))
        ≤ volume (U ∪ (Icc (a (r + 1) - 1) (a (r + 1) + 1) \ Icc (a r - 1) (a r + 1))) :=
          measure_mono hsplit
      _ ≤ volume U + volume (Icc (a (r + 1) - 1) (a (r + 1) + 1) \ Icc (a r - 1) (a r + 1)) :=
          measure_union_le _ _
      _ ≤ (ENNReal.ofReal 2 +
            ∑ k ∈ Finset.range r, ENNReal.ofReal (min 2 |a (k + 1) - a k|)) +
            ENNReal.ofReal (min 2 |a (r + 1) - a r|) :=
          add_le_add ih (volume_Icc_sdiff_Icc_le (a r) (a (r + 1)))
      _ = ENNReal.ofReal 2 +
            ∑ k ∈ Finset.range (r + 1), ENNReal.ofReal (min 2 |a (k + 1) - a k|) := by
          rw [Finset.sum_range_succ, add_assoc]

private lemma mono_le_of_step (b : ℕ → ℝ) :
    ∀ r : ℕ, (∀ k < r, b k ≤ b (k + 1)) → ∀ k ≤ r, b k ≤ b r := by
  intro r
  induction r with
  | zero =>
    intro _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact le_rfl
  | succ r ih =>
    intro hmono k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact (ih (fun j hj => hmono j (Nat.lt_succ_of_lt hj)) k (by omega)).trans
        (hmono r (Nat.lt_succ_self r))

private lemma volume_biUnion_Icc_eq_of_mono (b : ℕ → ℝ) :
    ∀ r : ℕ, (∀ k < r, b k ≤ b (k + 1)) →
      volume (⋃ k ∈ Finset.range (r + 1), Icc (b k - 1) (b k + 1)) =
        ENNReal.ofReal 2 +
          ∑ k ∈ Finset.range r, ENNReal.ofReal (min 2 (b (k + 1) - b k)) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [zero_add, Finset.range_one, Finset.mem_singleton, iUnion_iUnion_eq_left,
      Finset.range_zero, Finset.sum_empty, add_zero]
    rw [Real.volume_Icc]
    have h : (b 0 + 1) - (b 0 - 1) = 2 := by ring
    rw [h]
  | succ r ih =>
    intro hmono
    have hmono_r : ∀ k < r, b k ≤ b (k + 1) := fun k hk => hmono k (Nat.lt_succ_of_lt hk)
    have hle_chain : ∀ k ≤ r, b k ≤ b r := mono_le_of_step b r hmono_r
    have hbr : b r ≤ b (r + 1) := hmono r (Nat.lt_succ_self r)
    let U := ⋃ k ∈ Finset.range (r + 1), Icc (b k - 1) (b k + 1)
    let I := Icc (b (r + 1) - 1) (b (r + 1) + 1)
    have hU_le : ∀ t ∈ U, t ≤ b r + 1 := by
      intro t ht
      rw [mem_iUnion₂] at ht
      obtain ⟨k, hk, htk⟩ := ht
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hbk := hle_chain k hkr
      linarith [htk.2]
    have hU_union : (⋃ k ∈ Finset.range (r + 2), Icc (b k - 1) (b k + 1)) = U ∪ (I \ U) := by
      ext t
      constructor
      · intro ht
        rw [mem_iUnion₂] at ht
        obtain ⟨k, hk, htk⟩ := ht
        rw [Finset.mem_range] at hk
        by_cases hkr : k < r + 1
        · exact Or.inl (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkr, htk⟩)
        · have hkeq : k = r + 1 := by omega
          subst hkeq
          by_cases htU : t ∈ U
          · exact Or.inl htU
          · exact Or.inr ⟨htk, htU⟩
      · intro ht
        rcases ht with htU | ⟨htI, _⟩
        · rw [mem_iUnion₂] at htU ⊢
          obtain ⟨k, hk, htk⟩ := htU
          exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), htk⟩
        · exact mem_iUnion₂.mpr ⟨r + 1, Finset.mem_range.mpr (Nat.lt_succ_self (r + 1)), htI⟩
    have hD_info : MeasurableSet (I \ U) ∧
        volume (I \ U) = ENNReal.ofReal (min 2 (b (r + 1) - b r)) := by
      by_cases hgap : 2 < b (r + 1) - b r
      · have hD_eq : I \ U = I := by
          ext t
          constructor
          · exact fun ht => ht.1
          · intro htI
            refine ⟨htI, fun htU => ?_⟩
            have hle := hU_le t htU
            have hge := htI.1
            linarith
        rw [hD_eq, min_eq_left hgap.le]
        refine ⟨measurableSet_Icc, ?_⟩
        rw [Real.volume_Icc]
        have h : (b (r + 1) + 1) - (b (r + 1) - 1) = 2 := by ring
        rw [h]
      · push Not at hgap
        have hD_eq : I \ U = Ioc (b r + 1) (b (r + 1) + 1) := by
          ext t
          constructor
          · rintro ⟨⟨ht1, ht2⟩, htU⟩
            refine ⟨?_, ht2⟩
            by_contra hle
            push Not at hle
            apply htU
            refine mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_self r), ?_, hle⟩
            linarith
          · rintro ⟨ht1, ht2⟩
            refine ⟨⟨by linarith, ht2⟩, fun htU => ?_⟩
            linarith [hU_le t htU]
        rw [hD_eq, min_eq_right hgap]
        refine ⟨measurableSet_Ioc, ?_⟩
        rw [Real.volume_Ioc]
        have h : (b (r + 1) + 1) - (b r + 1) = b (r + 1) - b r := by ring
        rw [h]
    rw [hU_union, measure_union disjoint_sdiff_self_right hD_info.1, ih hmono_r, hD_info.2,
      Finset.sum_range_succ, add_assoc]

private lemma dist_euclidean_fin1 (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

private lemma kneser_poulsen_le_one :
    OMA.R_opg_kneser_poulsen_conjecture_R2.H1 := by
  intro n m hn hm p q hdist
  have hn01 : n = 0 ∨ n = 1 := by omega
  rcases hn01 with rfl | rfl
  · let i₀ : Fin m := ⟨0, by omega⟩
    have hEq_univ : ∀ f : Fin m → EuclideanSpace ℝ (Fin 0),
        (⋃ i, closedBall (f i) 1) = univ := by
      intro f
      ext x
      simp only [mem_iUnion, mem_closedBall, mem_univ, iff_true]
      refine ⟨i₀, ?_⟩
      have hx : x = f i₀ := by
        ext j
        exact Fin.elim0 j
      rw [hx, dist_self]
      norm_num
    rw [hEq_univ p, hEq_univ q]
  · let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e x = x 0 := fun _ => rfl
    have he_mp : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
    have hvol_eq : ∀ f : Fin m → EuclideanSpace ℝ (Fin 1),
        volume (⋃ i, closedBall (f i) 1) = volume (⋃ i, Icc ((f i) 0 - 1) ((f i) 0 + 1)) := by
      intro f
      have hpre : (⋃ i, closedBall (f i) 1) = e ⁻¹' (⋃ i, Icc ((f i) 0 - 1) ((f i) 0 + 1)) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, mem_closedBall, Set.mem_Icc, he_apply,
          dist_euclidean_fin1, abs_le]
        constructor
        · rintro ⟨i, hi1, hi2⟩
          exact ⟨i, by linarith, by linarith⟩
        · rintro ⟨i, hi1, hi2⟩
          exact ⟨i, by linarith, by linarith⟩
      rw [hpre, he_mp.measure_preimage_emb e.measurableEmbedding]
    rw [hvol_eq p, hvol_eq q]
    let σ : Fin m ≃ Fin m := Tuple.sort (fun i => (q i) 0)
    have hσ_mono : Monotone (fun i : Fin m => (q (σ i)) 0) :=
      Tuple.monotone_sort (fun i => (q i) 0)
    let r : ℕ := m - 1
    have hmr : r + 1 = m := by omega
    let a : ℕ → ℝ := fun k => if hk : k < m then (p (σ ⟨k, hk⟩)) 0 else 0
    let b : ℕ → ℝ := fun k => if hk : k < m then (q (σ ⟨k, hk⟩)) 0 else 0
    have hU_p : (⋃ i : Fin m, Icc ((p i) 0 - 1) ((p i) 0 + 1)) =
        ⋃ k ∈ Finset.range (r + 1), Icc (a k - 1) (a k + 1) := by
      ext t
      constructor
      · intro ht
        obtain ⟨i, hi⟩ := mem_iUnion.mp ht
        let j := σ.symm i
        refine mem_iUnion₂.mpr ⟨j.val, Finset.mem_range.mpr (by omega), ?_⟩
        have ha : a j.val = (p i) 0 := by
          simp [a, j.isLt, j]
        rwa [ha]
      · intro ht
        obtain ⟨k, hk, htk⟩ := mem_iUnion₂.mp ht
        have hkm : k < m := by
          have := Finset.mem_range.mp hk
          omega
        refine mem_iUnion.mpr ⟨σ ⟨k, hkm⟩, ?_⟩
        have ha : a k = (p (σ ⟨k, hkm⟩)) 0 := dif_pos hkm
        rwa [← ha]
    have hU_q : (⋃ i : Fin m, Icc ((q i) 0 - 1) ((q i) 0 + 1)) =
        ⋃ k ∈ Finset.range (r + 1), Icc (b k - 1) (b k + 1) := by
      ext t
      constructor
      · intro ht
        obtain ⟨i, hi⟩ := mem_iUnion.mp ht
        let j := σ.symm i
        refine mem_iUnion₂.mpr ⟨j.val, Finset.mem_range.mpr (by omega), ?_⟩
        have hb : b j.val = (q i) 0 := by
          simp [b, j.isLt, j]
        rwa [hb]
      · intro ht
        obtain ⟨k, hk, htk⟩ := mem_iUnion₂.mp ht
        have hkm : k < m := by
          have := Finset.mem_range.mp hk
          omega
        refine mem_iUnion.mpr ⟨σ ⟨k, hkm⟩, ?_⟩
        have hb : b k = (q (σ ⟨k, hkm⟩)) 0 := dif_pos hkm
        rwa [← hb]
    have hb_mono : ∀ k < r, b k ≤ b (k + 1) := by
      intro k hk
      have hk1 : k < m := by omega
      have hk2 : k + 1 < m := by omega
      simp only [b, dif_pos hk1, dif_pos hk2]
      exact hσ_mono (show (⟨k, hk1⟩ : Fin m) ≤ ⟨k + 1, hk2⟩ by
        exact Fin.mk_le_mk.mpr (Nat.le_succ k))
    have hab_dist : ∀ k ∈ Finset.range r,
        ENNReal.ofReal (min 2 |a (k + 1) - a k|) ≤ ENNReal.ofReal (min 2 (b (k + 1) - b k)) := by
      intro k hk
      have hkr : k < r := Finset.mem_range.mp hk
      have hk1 : k < m := by omega
      have hk2 : k + 1 < m := by omega
      apply ENNReal.ofReal_le_ofReal
      apply min_le_min_left 2
      have hd := hdist (σ ⟨k + 1, hk2⟩) (σ ⟨k, hk1⟩)
      rw [dist_euclidean_fin1, dist_euclidean_fin1] at hd
      have hble : b k ≤ b (k + 1) := hb_mono k hkr
      simp only [a, b, dif_pos hk1, dif_pos hk2] at hble ⊢
      rwa [abs_of_nonneg (sub_nonneg.mpr hble)] at hd
    rw [hU_p, hU_q, volume_biUnion_Icc_eq_of_mono b r hb_mono]
    exact (volume_biUnion_Icc_le a r).trans
      (add_le_add le_rfl (Finset.sum_le_sum hab_dist))

end OMA.Proof_opg_kneser_poulsen_conjecture_R2_H1

theorem OMA.solution :
    OMA.R_opg_kneser_poulsen_conjecture_R2.H1 :=
  OMA.Proof_opg_kneser_poulsen_conjecture_R2_H1.kneser_poulsen_le_one
