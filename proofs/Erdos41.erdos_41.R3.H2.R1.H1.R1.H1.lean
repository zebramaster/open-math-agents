import OMAReductions.R_Erdos41_erdos_41_R3_H2_R1_H1_R1

-- Proof of step Erdos41.erdos_41.R3.H2.R1.H1.R1.H1
-- Credit: @zebramaster

/-!
Triple bucket product bound for B3 sets

Given a finite set `S` satisfying `Erdos41.NtupleCondition (S : Set ℕ) 3`, a positive bucket width
`H`, and a finite set `P` of positive integer pairs `(i, j)`, let `B i = S ∩ Ico (i * H) ((i + 1) * H)`
and `w i = (B i).card`. The Cartesian products `B i ×ˢ (B j ×ˢ B (i + j))` are pairwise disjoint
across `(i, j) ∈ P` since `x ∈ B i` and `y ∈ B j` uniquely determine `i` and `j`. Their union `T`
has cardinality `∑ u ∈ P, w u.1 * w u.2 * w (u.1 + u.2)`.

Mapping `(x, y, z) ∈ T` to `x + y + H - z` lands in `Finset.range (3 * H)`. Any two triples
`(x₁, y₁, z₁)` and `(x₂, y₂, z₂)` in the same fiber satisfy `x₁ + y₁ + z₂ = x₂ + y₂ + z₁`, so
`NtupleCondition S 3` forces the multisets `{x₁, y₁, z₂}` and `{x₂, y₂, z₁}` to agree. Because
`i, j ≥ 1` gives `x₁ < z₁` and `y₁ < z₁`, we must have `z₁ = z₂` and hence
`(x₂, y₂, z₂) ∈ {(x₁, y₁, z₁), (y₁, x₁, z₁)}`. Every fiber therefore has cardinality at most `2`,
yielding `T.card ≤ 2 * (3 * H) = 6 * H`.
-/

open Finset

namespace OMA.Proof_Erdos41_erdos_41_R3_H2_R1_H1_R1_H1

private lemma triple_bucket_bound :
    OMA.R_Erdos41_erdos_41_R3_H2_R1_H1_R1.H1 := by
  intro S hS H hH P hP
  dsimp only
  let B : ℕ → Finset ℕ := fun i => S ∩ Finset.Ico (i * H) ((i + 1) * H)
  let Tu : ℕ × ℕ → Finset (ℕ × ℕ × ℕ) := fun u => B u.1 ×ˢ (B u.2 ×ˢ B (u.1 + u.2))
  let T : Finset (ℕ × ℕ × ℕ) := P.biUnion Tu
  have hB_idx : ∀ {i j x : ℕ}, x ∈ B i → x ∈ B j → i = j := by
    intro i j x hi hj
    have hi' := Finset.mem_Ico.mp (Finset.mem_inter.mp hi).2
    have hj' := Finset.mem_Ico.mp (Finset.mem_inter.mp hj).2
    have h1 : i * H < (j + 1) * H := lt_of_le_of_lt hi'.1 hj'.2
    have h2 : j * H < (i + 1) * H := lt_of_le_of_lt hj'.1 hi'.2
    have h1' : i < j + 1 := Nat.lt_of_mul_lt_mul_right h1
    have h2' : j < i + 1 := Nat.lt_of_mul_lt_mul_right h2
    omega
  have hdisj : (P : Set (ℕ × ℕ)).PairwiseDisjoint Tu := by
    intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t htu htv
    rcases t with ⟨x, y, z⟩
    have hx1 : x ∈ B u.1 := (Finset.mem_product.mp htu).1
    have hy1 : y ∈ B u.2 := (Finset.mem_product.mp (Finset.mem_product.mp htu).2).1
    have hx2 : x ∈ B v.1 := (Finset.mem_product.mp htv).1
    have hy2 : y ∈ B v.2 := (Finset.mem_product.mp (Finset.mem_product.mp htv).2).1
    exact huv (Prod.ext (hB_idx hx1 hx2) (hB_idx hy1 hy2))
  have hT_card : T.card = ∑ u ∈ P, (B u.1).card * (B u.2).card * (B (u.1 + u.2)).card := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl ?_
    intro u _
    simp only [Tu, Finset.card_product, mul_assoc]
  have hT_props : ∀ t ∈ T,
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
      t.1 < t.2.2 ∧ t.2.1 < t.2.2 ∧
      t.2.2 < t.1 + t.2.1 + H ∧ t.1 + t.2.1 + H < t.2.2 + 3 * H := by
    intro t ht
    rcases t with ⟨x, y, z⟩
    obtain ⟨u, huP, htu⟩ := Finset.mem_biUnion.mp ht
    have hu := hP u huP
    have hx := Finset.mem_inter.mp (Finset.mem_product.mp htu).1
    have hy := Finset.mem_inter.mp (Finset.mem_product.mp (Finset.mem_product.mp htu).2).1
    have hz := Finset.mem_inter.mp (Finset.mem_product.mp (Finset.mem_product.mp htu).2).2
    have hxI := Finset.mem_Ico.mp hx.2
    have hyI := Finset.mem_Ico.mp hy.2
    have hzI := Finset.mem_Ico.mp hz.2
    refine ⟨hx.1, hy.1, hz.1, ?_, ?_, ?_, ?_⟩
    · have hle : (u.1 + 1) * H ≤ (u.1 + u.2) * H := Nat.mul_le_mul_right H (by omega)
      omega
    · have hle : (u.2 + 1) * H ≤ (u.1 + u.2) * H := Nat.mul_le_mul_right H (by omega)
      omega
    · nlinarith
    · nlinarith
  let φ : ℕ × ℕ × ℕ → ℕ := fun t => t.1 + t.2.1 + H - t.2.2
  have hφ_mem : ∀ t ∈ T, φ t ∈ Finset.range (3 * H) := by
    intro t ht
    have hp := hT_props t ht
    rw [Finset.mem_range]
    dsimp [φ]
    omega
  have hfiber : ∀ k : ℕ, (T.filter (fun t => φ t = k)).card ≤ 2 := by
    intro k
    let F := T.filter (fun t => φ t = k)
    rcases F.eq_empty_or_nonempty with hE | ⟨t₁, ht₁⟩
    · simp [F, hE]
    · rcases t₁ with ⟨x₁, y₁, z₁⟩
      have ht₁T : (x₁, y₁, z₁) ∈ T := (Finset.mem_filter.mp ht₁).1
      have ht₁k : φ (x₁, y₁, z₁) = k := (Finset.mem_filter.mp ht₁).2
      have hp₁ := hT_props (x₁, y₁, z₁) ht₁T
      dsimp only at hp₁
      have hsub : F ⊆ ({(x₁, y₁, z₁), (y₁, x₁, z₁)} : Finset (ℕ × ℕ × ℕ)) := by
        intro t₂ ht₂
        rcases t₂ with ⟨x₂, y₂, z₂⟩
        have ht₂T : (x₂, y₂, z₂) ∈ T := (Finset.mem_filter.mp ht₂).1
        have ht₂k : φ (x₂, y₂, z₂) = k := (Finset.mem_filter.mp ht₂).2
        have hp₂ := hT_props (x₂, y₂, z₂) ht₂T
        dsimp only at hp₂
        have hsum_eq : x₁ + y₁ + z₂ = x₂ + y₂ + z₁ := by
          dsimp [φ] at ht₁k ht₂k
          omega
        have hIJ : (x₁ ::ₘ y₁ ::ₘ z₂ ::ₘ 0 : Multiset ℕ) = x₂ ::ₘ y₂ ::ₘ z₁ ::ₘ 0 := by
          apply hS
          · intro a ha
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · exact hp₁.1
            · exact hp₁.2.1
            · exact hp₂.2.2.1
          · intro a ha
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · exact hp₂.1
            · exact hp₂.2.1
            · exact hp₁.2.2.1
          · simp
          · simp
          · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
            omega
        have hz₁_mem : z₁ ∈ (x₁ ::ₘ y₁ ::ₘ z₂ ::ₘ 0 : Multiset ℕ) := by
          rw [hIJ]
          simp
        have hz_eq : z₁ = z₂ := by
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz₁_mem
          rcases hz₁_mem with h | h | h
          · omega
          · omega
          · exact h
        subst hz_eq
        have hIJ' : (z₁ ::ₘ x₁ ::ₘ y₁ ::ₘ 0 : Multiset ℕ) = z₁ ::ₘ x₂ ::ₘ y₂ ::ₘ 0 := by
          rw [← Multiset.cons_swap x₁ z₁ (y₁ ::ₘ 0), ← Multiset.cons_swap y₁ z₁ 0,
              ← Multiset.cons_swap x₂ z₁ (y₂ ::ₘ 0), ← Multiset.cons_swap y₂ z₁ 0]
          exact hIJ
        have hpair : (x₁ ::ₘ y₁ ::ₘ 0 : Multiset ℕ) = x₂ ::ₘ y₂ ::ₘ 0 :=
          (Multiset.cons_inj_right z₁).mp hIJ'
        have hx₂_mem : x₂ ∈ (x₁ ::ₘ y₁ ::ₘ 0 : Multiset ℕ) := by
          rw [hpair]
          simp
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx₂_mem
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hx₂_mem with rfl | rfl
        · left
          have hy_eq : y₁ = y₂ := by
            have hc := (Multiset.cons_inj_right x₂).mp hpair
            exact Multiset.singleton_inj.mp hc
          exact Prod.ext rfl (Prod.ext hy_eq.symm rfl)
        · right
          have hswap : (x₂ ::ₘ x₁ ::ₘ 0 : Multiset ℕ) = x₂ ::ₘ y₂ ::ₘ 0 := by
            rw [← hpair]
            exact Multiset.cons_swap x₂ x₁ 0
          have hy_eq : x₁ = y₂ := by
            have hc := (Multiset.cons_inj_right x₂).mp hswap
            exact Multiset.singleton_inj.mp hc
          exact Prod.ext rfl (Prod.ext hy_eq.symm rfl)
      calc F.card
          ≤ ({(x₁, y₁, z₁), (y₁, x₁, z₁)} : Finset (ℕ × ℕ × ℕ)).card := Finset.card_le_card hsub
        _ ≤ 2 := by
            exact (Finset.card_insert_le _ _).trans (by simp)
  calc ∑ u ∈ P, (B u.1).card * (B u.2).card * (B (u.1 + u.2)).card
      = T.card := hT_card.symm
    _ = ∑ k ∈ Finset.range (3 * H), (T.filter (fun t => φ t = k)).card :=
        Finset.card_eq_sum_card_fiberwise (fun t ht => hφ_mem t ht)
    _ ≤ ∑ _k ∈ Finset.range (3 * H), 2 := Finset.sum_le_sum (fun k _ => hfiber k)
    _ = 6 * H := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

end OMA.Proof_Erdos41_erdos_41_R3_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_Erdos41_erdos_41_R3_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos41_erdos_41_R3_H2_R1_H1_R1_H1.triple_bucket_bound
