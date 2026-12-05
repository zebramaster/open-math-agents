import OMAStatements.S_mo_221103
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Proof of mo-221103: A k × n matrix with a lot of invertible k × k submatrices over F_2

Source: https://mathoverflow.net/questions/221103
Credit: @zebramaster

We prove `OMA.S_mo_221103.main` with the constant polynomial `P = Polynomial.C 4`.
The proof verifies the method of conditional expectations implemented by `greedyColumns`:
1. `completionWeight r ≥ 1 / 4` for all `r : ℕ`.
2. At every step `t < n`, the average of `score (Function.update a ⟨t, ht⟩ v) (t + 1)` over all
   `2 ^ k` candidate columns `v : Fin k → ZMod 2` equals `score a t` exactly.
3. Since `allColumns k` lists every column vector in `Fin k → ZMod 2`, the greedy argmax choice
   never decreases `score`.
4. At `t = 0`, `score = (n.choose k) * completionWeight k ≥ (n.choose k) / 4`, and at `t = n`,
   `score = invertibleCount (construct k n)`.
-/

namespace OMA.P_mo_221103

open Finset
open scoped BigOperators
open OMA.S_mo_221103

private lemma completionWeight_ge_aux :
    ∀ r : ℕ, 1 ≤ r → (1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (r + 1) ≤ completionWeight r
  | 0, hr => absurd hr (by decide)
  | 1, _ => by
      simp [completionWeight]
      norm_num
  | r + 2, _ => by
      have ih := completionWeight_ge_aux (r + 1) (by omega)
      have hfac_nonneg : (0 : ℚ) ≤ 1 - (1 / 2 : ℚ) ^ (r + 2) := by
        have h1 : (1 / 2 : ℚ) ^ (r + 2) ≤ (1 / 2 : ℚ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hmul :
          ((1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (r + 2)) * (1 - (1 / 2 : ℚ) ^ (r + 2)) ≤
            completionWeight (r + 1) * (1 - (1 / 2 : ℚ) ^ (r + 2)) :=
        mul_le_mul_of_nonneg_right ih hfac_nonneg
      have hpow : (1 / 2 : ℚ) ^ (2 * r + 4) ≤ (1 / 2 : ℚ) ^ (r + 4) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hsq : ((1 / 2 : ℚ) ^ (r + 2)) ^ 2 = (1 / 2 : ℚ) ^ (2 * r + 4) := by
        rw [← pow_mul]
        congr 1
        omega
      have hhalf : (1 / 2 : ℚ) ^ (r + 3) = (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ (r + 2) := by
        rw [pow_succ']
      have hqtr : (1 / 2 : ℚ) ^ (r + 4) = (1 / 4 : ℚ) * (1 / 2 : ℚ) ^ (r + 2) := by
        rw [pow_succ', pow_succ']
        ring
      change (1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (r + 3) ≤
        completionWeight (r + 1) * (1 - (1 / 2 : ℚ) ^ (r + 2))
      nlinarith

private lemma completionWeight_ge_quarter (r : ℕ) : (1 / 4 : ℚ) ≤ completionWeight r := by
  cases r with
  | zero =>
      simp [completionWeight]
      norm_num
  | succ r =>
      have h := completionWeight_ge_aux (r + 1) (Nat.succ_pos r)
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (r + 2) := by positivity
      linarith

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma mem_allColumns : ∀ (k : ℕ) (v : Column k), v ∈ allColumns k
  | 0, v => by
      simp only [allColumns, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | k + 1, v => by
      simp only [allColumns, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨fun i => v i.succ, mem_allColumns k (fun i => v i.succ), ?_⟩
      rcases zmod2_eq_zero_or_one (v 0) with h0 | h1
      · left
        funext i
        refine Fin.cases ?_ ?_ i
        · simpa using h0
        · intro j; rfl
      · right
        funext i
        refine Fin.cases ?_ ?_ i
        · simpa using h1
        · intro j; rfl

private lemma allColumns_ne_nil (k : ℕ) : allColumns k ≠ [] := by
  intro h
  have hmem := mem_allColumns k 0
  rw [h] at hmem
  exact List.not_mem_nil hmem

private lemma le_argmax_getD {α : Type*} [DecidableEq α] (l : List α) (f : α → ℚ) (d : α)
    (hl : l ≠ []) (v : α) (hv : v ∈ l) :
    f v ≤ f ((l.argmax f).getD d) := by
  cases h : l.argmax f with
  | none =>
      exact absurd (List.argmax_eq_none.mp h) hl
  | some m =>
      simpa using (List.argmax_eq_some_iff.mp h).2.1 v hv

private lemma card_column (k : ℕ) : Fintype.card (Column k) = 2 ^ k := by
  simp [Column]

private lemma assigned_succ_of_not_mem {n : ℕ} {s : Finset (Fin n)} {t : ℕ} (ht : t < n)
    (hj : (⟨t, ht⟩ : Fin n) ∉ s) :
    assigned s (t + 1) = assigned s t := by
  ext x
  simp only [assigned, mem_filter, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hxs, hxt⟩
    refine ⟨hxs, lt_of_le_of_ne hxt ?_⟩
    intro heq
    apply hj
    have : x = ⟨t, ht⟩ := Fin.ext heq
    rwa [← this]
  · rintro ⟨hxs, hxt⟩
    exact ⟨hxs, le_of_lt hxt⟩

private lemma assigned_succ_of_mem {n : ℕ} {s : Finset (Fin n)} {t : ℕ} (ht : t < n)
    (hj : (⟨t, ht⟩ : Fin n) ∈ s) :
    assigned s (t + 1) = insert ⟨t, ht⟩ (assigned s t) := by
  ext x
  simp only [assigned, mem_insert, mem_filter, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hxs, hxt⟩
    rcases lt_or_eq_of_le hxt with hlt | heq
    · right; exact ⟨hxs, hlt⟩
    · left; exact Fin.ext heq
  · rintro (rfl | ⟨hxs, hlt⟩)
    · exact ⟨hj, le_rfl⟩
    · exact ⟨hxs, le_of_lt hlt⟩

private lemma not_mem_assigned {n : ℕ} (s : Finset (Fin n)) {t : ℕ} (ht : t < n) :
    (⟨t, ht⟩ : Fin n) ∉ assigned s t := by
  simp [assigned]

private lemma independentColumns_congr {k n : ℕ} {a b : Columns k n} {A : Finset (Fin n)}
    (h : ∀ x ∈ A, a x = b x) :
    independentColumns a A ↔ independentColumns b A := by
  unfold independentColumns
  constructor <;> intro hind c hc
  · apply hind c
    rw [← hc]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [h x.val x.property]
  · apply hind c
    rw [← hc]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [h x.val x.property]

private lemma sum_insert_subtype {k n : ℕ} {A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A)
    (f : Fin n → Column k) :
    (∑ x : ↥(insert j A), f x.val) = f j + ∑ x : A, f x.val := by
  rw [Finset.sum_coe_sort (insert j A) f, Finset.sum_coe_sort A f, Finset.sum_insert hj]

private lemma not_independentColumns_insert {k n : ℕ} {a : Columns k n} {A : Finset (Fin n)}
    {j : Fin n} (hj : j ∉ A) (v : Column k) (hnot : ¬ independentColumns a A) :
    ¬ independentColumns (Function.update a j v) (insert j A) := by
  intro hind
  apply hnot
  intro c hc
  let c' : ↥(insert j A) → ZMod 2 := fun x =>
    if hx : x.val ∈ A then c ⟨x.val, hx⟩ else 0
  have hsum : (∑ x : ↥(insert j A), c' x • Function.update a j v x.val) = 0 := by
    have hrewrite :
        (∑ x : ↥(insert j A), c' x • Function.update a j v x.val) =
          ∑ x : ↥(insert j A), (fun y => (if hy : y ∈ A then c ⟨y, hy⟩ else 0) •
            Function.update a j v y) x.val := rfl
    rw [hrewrite, sum_insert_subtype hj (fun y => (if hy : y ∈ A then c ⟨y, hy⟩ else 0) •
      Function.update a j v y)]
    simp only [hj, ↓reduceDIte, zero_smul, zero_add]
    have hA :
        (∑ x : A, (if hy : x.val ∈ A then c ⟨x.val, hy⟩ else 0) •
            Function.update a j v x.val) =
          ∑ x : A, c x • a x.val := by
      refine Finset.sum_congr rfl ?_
      intro x _
      have hne : x.val ≠ j := fun heq => hj (heq ▸ x.property)
      simp [x.property, Function.update_of_ne hne]
    rw [hA, hc]
  have hc'0 := hind c' hsum
  funext x
  have hxmem : x.val ∈ insert j A := mem_insert_of_mem x.property
  have hval := congr_fun hc'0 ⟨x.val, hxmem⟩
  simpa [c', x.property] using hval

private lemma independentColumns_insert_iff {k n : ℕ} {a : Columns k n} {A : Finset (Fin n)}
    {j : Fin n} (hj : j ∉ A) (hindA : independentColumns a A) (v : Column k) :
    independentColumns (Function.update a j v) (insert j A) ↔
      v ∉ (Finset.univ.image (fun c : A → ZMod 2 => ∑ x : A, c x • a x.val)) := by
  simp only [mem_image, mem_univ, true_and, not_exists]
  constructor
  · intro hind c hvc
    let c' : ↥(insert j A) → ZMod 2 := fun x =>
      if hx : x.val ∈ A then -c ⟨x.val, hx⟩ else 1
    have hsum : (∑ x : ↥(insert j A), c' x • Function.update a j v x.val) = 0 := by
      have hrewrite :
          (∑ x : ↥(insert j A), c' x • Function.update a j v x.val) =
            ∑ x : ↥(insert j A), (fun y => (if hy : y ∈ A then -c ⟨y, hy⟩ else 1) •
              Function.update a j v y) x.val := rfl
      rw [hrewrite, sum_insert_subtype hj (fun y => (if hy : y ∈ A then -c ⟨y, hy⟩ else 1) •
        Function.update a j v y)]
      simp only [hj, ↓reduceDIte, one_smul, Function.update_self]
      have hA :
          (∑ x : A, (if hy : x.val ∈ A then -c ⟨x.val, hy⟩ else 1) •
              Function.update a j v x.val) =
            -(∑ x : A, c x • a x.val) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _
        have hne : x.val ≠ j := fun heq => hj (heq ▸ x.property)
        rw [dif_pos x.property, Function.update_of_ne hne, neg_smul]
      rw [hA, hvc, add_neg_cancel]
    have hc'0 := hind c' hsum
    have h1 := congr_fun hc'0 ⟨j, mem_insert_self j A⟩
    simp [c', hj] at h1
  · intro hnot c hc
    let cj : ZMod 2 := c ⟨j, mem_insert_self j A⟩
    let cA : A → ZMod 2 := fun x => c ⟨x.val, mem_insert_of_mem x.property⟩
    have hsplit : cj • v + ∑ x : A, cA x • a x.val = 0 := by
      rw [← hc]
      have hrewrite :
          (∑ x : ↥(insert j A), c x • Function.update a j v x.val) =
            ∑ x : ↥(insert j A), (fun y =>
              (if hy : y ∈ insert j A then c ⟨y, hy⟩ else 0) •
                Function.update a j v y) x.val := by
        refine Finset.sum_congr rfl ?_
        intro x _
        simp [x.property]
      rw [hrewrite, sum_insert_subtype hj (fun y =>
        (if hy : y ∈ insert j A then c ⟨y, hy⟩ else 0) • Function.update a j v y)]
      simp only [mem_insert_self, ↓reduceDIte, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro x _
      have hne : x.val ≠ j := fun heq => hj (heq ▸ x.property)
      have hxins : x.val ∈ insert j A := mem_insert_of_mem x.property
      simp [hxins, Function.update_of_ne hne, cA]
    rcases zmod2_eq_zero_or_one cj with h0 | h1
    · rw [h0, zero_smul, zero_add] at hsplit
      have hcA0 : cA = 0 := hindA cA hsplit
      funext x
      rcases mem_insert.mp x.property with hxj | hxA
      · have : x = ⟨j, mem_insert_self j A⟩ := Subtype.ext hxj
        rw [this]
        exact h0
      · have : x = ⟨x.val, mem_insert_of_mem hxA⟩ := rfl
        simpa [cA] using congr_fun hcA0 ⟨x.val, hxA⟩
    · rw [h1, one_smul] at hsplit
      exfalso
      apply hnot (-cA)
      have hneg : (∑ x : A, (-cA) x • a x.val) = -(∑ x : A, cA x • a x.val) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [Pi.neg_apply, neg_smul]
      rw [hneg]
      exact eq_neg_of_add_eq_zero_left hsplit |>.symm

private lemma span_map_injective {k n : ℕ} {a : Columns k n} {A : Finset (Fin n)}
    (hindA : independentColumns a A) :
    Function.Injective (fun c : A → ZMod 2 => ∑ x : A, c x • a x.val) := by
  intro c₁ c₂ heq
  have hdiff : (∑ x : A, (c₁ - c₂) x • a x.val) = 0 := by
    have : (∑ x : A, (c₁ - c₂) x • a x.val) =
        (∑ x : A, c₁ x • a x.val) - (∑ x : A, c₂ x • a x.val) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro x _
      simp [sub_smul]
    dsimp only at heq
    rw [this, heq, sub_self]
  have hzero := hindA (c₁ - c₂) hdiff
  exact sub_eq_zero.mp hzero

private lemma sum_subsetScore_step {k n : ℕ} (a : Columns k n) {t : ℕ} (ht : t < n)
    {s : Finset (Fin n)} (hs : s ∈ (univ : Finset (Fin n)).powersetCard k) :
    (∑ v : Column k, subsetScore (Function.update a ⟨t, ht⟩ v) (t + 1) s) =
      (2 : ℚ) ^ k * subsetScore a t s := by
  set j : Fin n := ⟨t, ht⟩
  by_cases hj : j ∈ s
  · set A : Finset (Fin n) := assigned s t
    have hjA : j ∉ A := not_mem_assigned s ht
    have hass : assigned s (t + 1) = insert j A := assigned_succ_of_mem ht hj
    have hcard_ins : (assigned s (t + 1)).card = A.card + 1 := by
      rw [hass, Finset.card_insert_of_notMem hjA]
    have hscard : s.card = k := (mem_powersetCard.mp hs).2
    have hle : A.card + 1 ≤ k := by
      rw [← hcard_ins, ← hscard]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    by_cases hindA : independentColumns a A
    · set L : (A → ZMod 2) → Column k := fun c => ∑ x : A, c x • a x.val
      set S : Finset (Column k) := Finset.univ.image L
      have hL_inj : Function.Injective L := span_map_injective hindA
      have hS_card : S.card = 2 ^ A.card := by
        rw [Finset.card_image_of_injective _ hL_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_coe, ZMod.card]
      have hsum_eq :
          (∑ v : Column k, subsetScore (Function.update a j v) (t + 1) s) =
            ((Finset.univ.filter (fun v : Column k => v ∉ S)).card : ℚ) *
              completionWeight (k - (A.card + 1)) := by
        have hterm :
            ∀ v : Column k,
              subsetScore (Function.update a j v) (t + 1) s =
                if v ∉ S then completionWeight (k - (A.card + 1)) else 0 := by
          intro v
          simp only [subsetScore, hass, Finset.card_insert_of_notMem hjA,
            independentColumns_insert_iff hjA hindA v, S, L]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
      have hfilt_card : (Finset.univ.filter (fun v : Column k => v ∉ S)).card = 2 ^ k - 2 ^ A.card := by
        have hcompl : Finset.univ.filter (fun v : Column k => v ∉ S) = Sᶜ := by
          ext v; simp
        rw [hcompl, Finset.card_compl, card_column, hS_card]
      have hpow_le : 2 ^ A.card ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiff_cast :
          ((2 ^ k - 2 ^ A.card : ℕ) : ℚ) =
            (2 : ℚ) ^ k * (1 - (1 / 2 : ℚ) ^ (k - A.card)) := by
        rw [Nat.cast_sub hpow_le]
        push_cast
        have hsplit : (2 : ℚ) ^ k = (2 : ℚ) ^ A.card * (2 : ℚ) ^ (k - A.card) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hsplit]
        have hinv : (2 : ℚ) ^ (k - A.card) * (1 / 2 : ℚ) ^ (k - A.card) = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          (2 : ℚ) ^ A.card * (2 : ℚ) ^ (k - A.card) - (2 : ℚ) ^ A.card
              = (2 : ℚ) ^ A.card * (2 : ℚ) ^ (k - A.card) -
                  (2 : ℚ) ^ A.card * ((2 : ℚ) ^ (k - A.card) * (1 / 2 : ℚ) ^ (k - A.card)) := by
                rw [hinv, mul_one]
          _ = (2 : ℚ) ^ A.card * (2 : ℚ) ^ (k - A.card) * (1 - (1 / 2 : ℚ) ^ (k - A.card)) := by
                ring
      have hsub_succ : k - A.card = (k - (A.card + 1)) + 1 := by omega
      rw [hsum_eq, hfilt_card, hdiff_cast]
      simp only [subsetScore, A, hindA, ↓reduceIte]
      rw [hsub_succ, completionWeight]
      ring
    · have hzero : ∀ v : Column k, subsetScore (Function.update a j v) (t + 1) s = 0 := by
        intro v
        simp only [subsetScore, hass]
        rw [if_neg (not_independentColumns_insert hjA v hindA)]
      simp_rw [hzero]
      simp only [Finset.sum_const_zero, subsetScore, A, hindA, ↓reduceIte, mul_zero]
  · have hass : assigned s (t + 1) = assigned s t := assigned_succ_of_not_mem ht hj
    have hconst : ∀ v : Column k, subsetScore (Function.update a j v) (t + 1) s = subsetScore a t s := by
      intro v
      simp only [subsetScore, hass]
      have hiff : independentColumns (Function.update a j v) (assigned s t) ↔
          independentColumns a (assigned s t) := by
        apply independentColumns_congr
        intro x hx
        have hlt : x.val < t := (mem_filter.mp hx).2
        have hne : x ≠ j := fun heq => by
          have : x.val = t := congrArg Fin.val heq
          omega
        exact Function.update_of_ne hne v a
      simp [hiff]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, card_column, nsmul_eq_mul]
    push_cast
    rfl

private lemma sum_score_step {k n : ℕ} (a : Columns k n) {t : ℕ} (ht : t < n) :
    (∑ v : Column k, score (Function.update a ⟨t, ht⟩ v) (t + 1)) =
      (2 : ℚ) ^ k * score a t := by
  simp only [score]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s hs
  exact sum_subsetScore_step a ht hs

private lemma greedyColumns_score_mono (k n : ℕ) :
    ∀ t : ℕ, t < n →
      score (greedyColumns k n t) t ≤ score (greedyColumns k n (t + 1)) (t + 1) := by
  intro t ht
  set a := greedyColumns k n t
  set j : Fin n := ⟨t, ht⟩
  set value : Column k → ℚ := fun v => score (Function.update a j v) (t + 1)
  have hgreedy : greedyColumns k n (t + 1) =
      Function.update a j (((allColumns k).argmax value).getD 0) := by
    simp [greedyColumns, ht, a, j, value]
  have hle_sum :
      (∑ v : Column k, value v) ≤
        ∑ _v : Column k, value (((allColumns k).argmax value).getD 0) := by
    refine Finset.sum_le_sum ?_
    intro v _
    exact le_argmax_getD (allColumns k) value 0 (allColumns_ne_nil k) v (mem_allColumns k v)
  have hsum_eq : (∑ v : Column k, value v) = (2 : ℚ) ^ k * score a t :=
    sum_score_step a ht
  have hrhs :
      (∑ _v : Column k, value (((allColumns k).argmax value).getD 0)) =
        (2 : ℚ) ^ k * score (greedyColumns k n (t + 1)) (t + 1) := by
    rw [Finset.sum_const, Finset.card_univ, card_column, nsmul_eq_mul, hgreedy]
    push_cast
    rfl
  rw [hsum_eq, hrhs] at hle_sum
  have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  exact le_of_mul_le_mul_left hle_sum hpos

private lemma greedyColumns_score_ge_zero (k n : ℕ) :
    ∀ t : ℕ, t ≤ n → score (greedyColumns k n 0) 0 ≤ score (greedyColumns k n t) t
  | 0, _ => le_rfl
  | t + 1, ht =>
      le_trans (greedyColumns_score_ge_zero k n t (Nat.le_of_succ_le ht))
        (greedyColumns_score_mono k n t ht)

private lemma score_zero_eq (k n : ℕ) :
    score (greedyColumns k n 0) 0 = (n.choose k : ℚ) * completionWeight k := by
  simp only [score, subsetScore]
  have hass0 : ∀ s : Finset (Fin n), assigned s 0 = ∅ := by
    intro s
    ext x
    simp [assigned]
  have hind0 : independentColumns (greedyColumns k n 0) (∅ : Finset (Fin n)) := by
    intro c _
    funext x
    exact absurd x.property (Finset.notMem_empty _)
  simp only [hass0, hind0, ↓reduceIte, Finset.card_empty, Nat.sub_zero]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma score_n_eq (k n : ℕ) :
    score (greedyColumns k n n) n = (invertibleCount (construct k n) : ℚ) := by
  simp only [score, subsetScore, invertibleCount, construct]
  have hassn : ∀ s : Finset (Fin n), assigned s n = s := by
    intro s
    ext x
    simp [assigned]
  have hterm :
      ∀ s ∈ (univ : Finset (Fin n)).powersetCard k,
        (if independentColumns (greedyColumns k n n) (assigned s n) then
            completionWeight (k - (assigned s n).card)
          else 0) =
          if independentColumns (greedyColumns k n n) s then (1 : ℚ) else 0 := by
    intro s hs
    rw [hassn s, (mem_powersetCard.mp hs).2, Nat.sub_self, completionWeight]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

end OMA.P_mo_221103

open OMA.S_mo_221103 OMA.P_mo_221103

theorem OMA.solution : type_of% @OMA.S_mo_221103.main := by
  refine ⟨Polynomial.C 4, ?_, ?_⟩
  · intro n
    simp
  · intro n k _
    have hmono : score (greedyColumns k n 0) 0 ≤ score (greedyColumns k n n) n :=
      greedyColumns_score_ge_zero k n n le_rfl
    rw [score_zero_eq, score_n_eq] at hmono
    have hcw : (1 / 4 : ℚ) ≤ completionWeight k := completionWeight_ge_quarter k
    have hch : (0 : ℚ) ≤ (n.choose k : ℚ) := Nat.cast_nonneg _
    have hq : (n.choose k : ℚ) * (1 / 4 : ℚ) ≤ (invertibleCount (construct k n) : ℚ) :=
      le_trans (mul_le_mul_of_nonneg_left hcw hch) hmono
    have hq4 : (n.choose k : ℚ) ≤ (4 : ℚ) * (invertibleCount (construct k n) : ℚ) := by
      linarith
    have hnat : n.choose k ≤ 4 * invertibleCount (construct k n) := by
      exact_mod_cast hq4
    simpa using hnat
