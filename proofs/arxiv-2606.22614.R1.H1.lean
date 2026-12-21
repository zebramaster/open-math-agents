import OMAReductions.R_arxiv_2606_22614_R1

open scoped BigOperators

namespace A2606H1

/-!
# Self-Contained Elementary Proof of `arxiv-2606.22614.R1.H1`

We prove `OMA.R_arxiv_2606_22614_R1.H1` by a 2D column-and-row compression bijection
together with the elementary uniform-gap bound `|unifCols Q| + |unifRows Q| ≤ d` for every
2D-primitive height function `Q : Fin u × Fin v → ℤ` with `d` extrema.

Sections:
1. Basic definitions (`adj1`, `IsNH`, `isExt`, `extCnt`, uniform gaps, transpose, primitives).
2. 2×2 square identities and boundary constant-offset extremum lemma.
3. Same-slope strip two-extrema lemma and the key bound `unif_sum_le_d`.
4. 1D column compression/expansion bijection and invariance of uniform rows & row extrema.
5. 2D compression bijection and bivariate polynomial expansion of `nhCount d m n`.
6. Univariate polynomiality (`rowPoly`), `choosePoly`, Lagrange interpolation, and `H1`.
-/

/-! ## Section 1: Basic Definitions -/

private def adj1 {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1

private instance instDecAdj1 {m n : ℕ} (u v : Fin m × Fin n) : Decidable (adj1 u v) := by
  unfold adj1; infer_instance

private lemma adj1_symm {m n : ℕ} {u v : Fin m × Fin n} (h : adj1 u v) : adj1 v u := by
  unfold adj1 at *; omega

private lemma adj1_mk_row {m n : ℕ} {i i' : ℕ} (hi : i < m) (hi' : i' < m)
    (j : Fin n) (hd : i + 1 = i' ∨ i' + 1 = i) :
    adj1 (⟨i, hi⟩, j) (⟨i', hi'⟩, j) := by
  unfold adj1; dsimp; omega

private lemma adj1_mk_col {m n : ℕ} (i : Fin m) {j j' : ℕ} (hj : j < n) (hj' : j' < n)
    (hd : j + 1 = j' ∨ j' + 1 = j) :
    adj1 (i, ⟨j, hj⟩) (i, ⟨j', hj'⟩) := by
  unfold adj1; dsimp; omega

private lemma adj1_cases {m n : ℕ} {u v : Fin m × Fin n} (h : adj1 u v) :
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  unfold adj1 at h
  by_cases h1 : u.1.val = v.1.val
  · left; exact ⟨Fin.ext h1, by omega⟩
  · right
    have h2 : u.2.val = v.2.val := by omega
    exact ⟨Fin.ext h2, by omega⟩

private lemma exists_adj1 {m n : ℕ} (hm : 2 ≤ m) (u : Fin m × Fin n) :
    ∃ v : Fin m × Fin n, adj1 u v := by
  by_cases h0 : u.1.val = 0
  · exact ⟨(⟨1, by omega⟩, u.2), adj1_mk_row u.1.isLt (by omega) u.2 (Or.inl (by omega))⟩
  · exact ⟨(⟨u.1.val - 1, by omega⟩, u.2), adj1_mk_row u.1.isLt (by omega) u.2 (Or.inr (by omega))⟩

private def IsNH {m n : ℕ} (h : Fin m × Fin n → ℤ) : Prop :=
  (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
  (∀ u v, adj1 u v → (h u - h v).natAbs = 1)

private lemma nh_step_row {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNH h)
    {i : ℕ} (hi : i + 1 < m) (j : Fin n) :
    h (⟨i + 1, hi⟩, j) = h (⟨i, by omega⟩, j) + 1 ∨
    h (⟨i + 1, hi⟩, j) = h (⟨i, by omega⟩, j) - 1 := by
  have := hh.2 (⟨i, by omega⟩, j) (⟨i + 1, hi⟩, j) (adj1_mk_row (by omega) hi j (Or.inl rfl))
  omega

private lemma nh_step_col {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNH h)
    (i : Fin m) {j : ℕ} (hj : j + 1 < n) :
    h (i, ⟨j + 1, hj⟩) = h (i, ⟨j, by omega⟩) + 1 ∨
    h (i, ⟨j + 1, hj⟩) = h (i, ⟨j, by omega⟩) - 1 := by
  have := hh.2 (i, ⟨j, by omega⟩) (i, ⟨j + 1, hj⟩) (adj1_mk_col i (by omega) hj (Or.inl rfl))
  omega

private lemma nh_square_flip_row {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNH h)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n)
    (hrow : h (⟨i + 1, hi⟩, ⟨j, by omega⟩) = h (⟨i, by omega⟩, ⟨j, by omega⟩) - 1)
    (hcol : h (⟨i, by omega⟩, ⟨j + 1, hj⟩) = h (⟨i, by omega⟩, ⟨j, by omega⟩) + 1) :
    h (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) = h (⟨i, by omega⟩, ⟨j, by omega⟩) := by
  have h1 := hh.2 (⟨i, by omega⟩, ⟨j, by omega⟩) (⟨i, by omega⟩, ⟨j + 1, hj⟩)
    (adj1_mk_col ⟨i, by omega⟩ (by omega) hj (Or.inl rfl))
  have h2 := hh.2 (⟨i, by omega⟩, ⟨j, by omega⟩) (⟨i + 1, hi⟩, ⟨j, by omega⟩)
    (adj1_mk_row (by omega) hi ⟨j, by omega⟩ (Or.inl rfl))
  have h3 := hh.2 (⟨i, by omega⟩, ⟨j + 1, hj⟩) (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
    (adj1_mk_row (by omega) hi ⟨j + 1, hj⟩ (Or.inl rfl))
  have h4 := hh.2 (⟨i + 1, hi⟩, ⟨j, by omega⟩) (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
    (adj1_mk_col ⟨i + 1, hi⟩ (by omega) hj (Or.inl rfl))
  omega

private lemma nh_square_flip_row' {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNH h)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n)
    (hrow : h (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) = h (⟨i, by omega⟩, ⟨j + 1, hj⟩) - 1)
    (hcol : h (⟨i, by omega⟩, ⟨j, by omega⟩) = h (⟨i, by omega⟩, ⟨j + 1, hj⟩) + 1) :
    h (⟨i + 1, hi⟩, ⟨j, by omega⟩) = h (⟨i, by omega⟩, ⟨j + 1, hj⟩) := by
  have h1 := hh.2 (⟨i, by omega⟩, ⟨j + 1, hj⟩) (⟨i, by omega⟩, ⟨j, by omega⟩)
    (adj1_mk_col ⟨i, by omega⟩ hj (by omega) (Or.inr rfl))
  have h2 := hh.2 (⟨i, by omega⟩, ⟨j + 1, hj⟩) (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
    (adj1_mk_row (by omega) hi ⟨j + 1, hj⟩ (Or.inl rfl))
  have h3 := hh.2 (⟨i, by omega⟩, ⟨j, by omega⟩) (⟨i + 1, hi⟩, ⟨j, by omega⟩)
    (adj1_mk_row (by omega) hi ⟨j, by omega⟩ (Or.inl rfl))
  have h4 := hh.2 (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) (⟨i + 1, hi⟩, ⟨j, by omega⟩)
    (adj1_mk_col ⟨i + 1, hi⟩ hj (by omega) (Or.inr rfl))
  omega

private lemma nh_square_switch_col {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNH h)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n) :
    (h (⟨i, by omega⟩, ⟨j + 1, hj⟩) - h (⟨i, by omega⟩, ⟨j, by omega⟩) = 1 →
     h (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - h (⟨i + 1, hi⟩, ⟨j, by omega⟩) = -1 →
     h (⟨i + 1, hi⟩, ⟨j, by omega⟩) = h (⟨i, by omega⟩, ⟨j, by omega⟩) + 1) ∧
    (h (⟨i, by omega⟩, ⟨j + 1, hj⟩) - h (⟨i, by omega⟩, ⟨j, by omega⟩) = -1 →
     h (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - h (⟨i + 1, hi⟩, ⟨j, by omega⟩) = 1 →
     h (⟨i + 1, hi⟩, ⟨j, by omega⟩) = h (⟨i, by omega⟩, ⟨j, by omega⟩) - 1) := by
  have h1 := hh.2 (⟨i, by omega⟩, ⟨j, by omega⟩) (⟨i, by omega⟩, ⟨j + 1, hj⟩)
    (adj1_mk_col ⟨i, by omega⟩ (by omega) hj (Or.inl rfl))
  have h2 := hh.2 (⟨i, by omega⟩, ⟨j, by omega⟩) (⟨i + 1, hi⟩, ⟨j, by omega⟩)
    (adj1_mk_row (by omega) hi ⟨j, by omega⟩ (Or.inl rfl))
  have h3 := hh.2 (⟨i, by omega⟩, ⟨j + 1, hj⟩) (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
    (adj1_mk_row (by omega) hi ⟨j + 1, hj⟩ (Or.inl rfl))
  have h4 := hh.2 (⟨i + 1, hi⟩, ⟨j, by omega⟩) (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
    (adj1_mk_col ⟨i + 1, hi⟩ (by omega) hj (Or.inl rfl))
  constructor <;> intro ha hb <;> omega

private def isMin {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) : Prop :=
  ∀ v, adj1 u v → h v = h u + 1

private def isMax {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) : Prop :=
  ∀ v, adj1 u v → h v = h u - 1

private def isExt {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) : Prop :=
  isMin h u ∨ isMax h u

private instance instDecIsMin {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) :
    Decidable (isMin h u) := by unfold isMin; infer_instance

private instance instDecIsMax {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) :
    Decidable (isMax h u) := by unfold isMax; infer_instance

private instance instDecIsExt {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) :
    Decidable (isExt h u) := by unfold isExt; infer_instance

private lemma not_isMin_and_isMax {m n : ℕ} (hm : 2 ≤ m) {h : Fin m × Fin n → ℤ}
    {u : Fin m × Fin n} (h1 : isMin h u) (h2 : isMax h u) : False := by
  obtain ⟨v, hv⟩ := exists_adj1 hm u
  have := h1 v hv
  have := h2 v hv
  omega

private def extFinset {m n : ℕ} (h : Fin m × Fin n → ℤ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (isExt h)

private def extCnt {m n : ℕ} (h : Fin m × Fin n → ℤ) : ℕ :=
  (extFinset h).card

private def colExt {m n : ℕ} (h : Fin m × Fin n → ℤ) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => isExt h (i, j)

private def rowExt {m n : ℕ} (h : Fin m × Fin n → ℤ) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => isExt h (i, j)

private def occCols {m n : ℕ} (h : Fin m × Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun j => 0 < (colExt h j).card

private def occRows {m n : ℕ} (h : Fin m × Fin n → ℤ) : Finset (Fin m) :=
  Finset.univ.filter fun i => 0 < (rowExt h i).card

private lemma extCnt_eq_sum_cols {m n : ℕ} (h : Fin m × Fin n → ℤ) :
    extCnt h = ∑ j : Fin n, (colExt h j).card := by
  unfold extCnt extFinset colExt
  have h1 : (Finset.univ.filter (isExt h)).card =
      ∑ j : Fin n, ((Finset.univ.filter (isExt h)).filter (fun u => u.2 = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with ⟨he, rfl⟩; exact he
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    exact Prod.ext heq (hu1.2.trans hu2.2.symm)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨(i, j), by simp [hi], rfl⟩

private def transp {m n : ℕ} (h : Fin m × Fin n → ℤ) : Fin n × Fin m → ℤ :=
  fun u => h (u.2, u.1)

private lemma transp_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) : transp (transp h) = h := rfl

private lemma adj1_swap {m n : ℕ} (u v : Fin n × Fin m) :
    adj1 (u.2, u.1) (v.2, v.1) ↔ adj1 u v := by
  unfold adj1; dsimp; omega

private lemma isNH_transp {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNH h) :
    IsNH (transp h) := by
  refine ⟨fun u hu => hh.1 (u.2, u.1) (by dsimp; omega),
    fun u v hv => hh.2 (u.2, u.1) (v.2, v.1) ((adj1_swap u v).mpr hv)⟩

private lemma isMin_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin n × Fin m) :
    isMin (transp h) u ↔ isMin h (u.2, u.1) := by
  constructor
  · intro hm v hv; exact hm (v.2, v.1) ((adj1_swap u (v.2, v.1)).mp hv)
  · intro hm v hv; exact hm (v.2, v.1) ((adj1_swap u v).mpr hv)

private lemma isMax_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin n × Fin m) :
    isMax (transp h) u ↔ isMax h (u.2, u.1) := by
  constructor
  · intro hm v hv; exact hm (v.2, v.1) ((adj1_swap u (v.2, v.1)).mp hv)
  · intro hm v hv; exact hm (v.2, v.1) ((adj1_swap u v).mpr hv)

private lemma isExt_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin n × Fin m) :
    isExt (transp h) u ↔ isExt h (u.2, u.1) := by
  unfold isExt; rw [isMin_transp, isMax_transp]

private lemma extCnt_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) :
    extCnt (transp h) = extCnt h := by
  unfold extCnt extFinset
  refine Finset.card_bij (fun u _ => (u.2, u.1)) ?_ ?_ ?_
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (isExt_transp h u).mp hu
  · intro u1 _ u2 _ heq; exact Prod.ext (congr_arg Prod.snd heq) (congr_arg Prod.fst heq)
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨(v.2, v.1), by simp [(isExt_transp h (v.2, v.1)).mpr hv], rfl⟩

private lemma colExt_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) (i : Fin m) :
    colExt (transp h) i = rowExt h i := by
  ext j; simp [colExt, rowExt, isExt_transp]

private lemma occCols_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) :
    occCols (transp h) = occRows h := by
  ext i; simp [occCols, occRows, colExt_transp]

private def negH {m n : ℕ} (h : Fin m × Fin n → ℤ) : Fin m × Fin n → ℤ :=
  fun u => -h u

private lemma isNH_neg {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNH h) :
    IsNH (negH h) := by
  refine ⟨fun u hu => by dsimp [negH]; rw [hh.1 u hu]; norm_num,
    fun u v hv => by
      dsimp [negH]
      have := hh.2 u v hv
      omega⟩

private lemma isMin_neg {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) :
    isMin (negH h) u ↔ isMax h u := by
  unfold isMin isMax negH
  constructor <;> intro H v hv <;> have := H v hv <;> omega

private lemma isMax_neg {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) :
    isMax (negH h) u ↔ isMin h u := by
  unfold isMin isMax negH
  constructor <;> intro H v hv <;> have := H v hv <;> omega

private lemma isExt_neg {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) :
    isExt (negH h) u ↔ isExt h u := by
  unfold isExt; rw [isMin_neg, isMax_neg, or_comm]

private def isUnifCol {m n : ℕ} (h : Fin m × Fin n → ℤ) (t : Fin (n - 1)) : Prop :=
  ∀ i1 i2 : Fin m,
    h (i1, ⟨t.val + 1, by omega⟩) - h (i1, ⟨t.val, by omega⟩) =
    h (i2, ⟨t.val + 1, by omega⟩) - h (i2, ⟨t.val, by omega⟩)

private instance instDecUnifCol {m n : ℕ} (h : Fin m × Fin n → ℤ) (t : Fin (n - 1)) :
    Decidable (isUnifCol h t) := by unfold isUnifCol; infer_instance

private def unifCols {m n : ℕ} (h : Fin m × Fin n → ℤ) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (isUnifCol h)

private def isUnifRow {m n : ℕ} (h : Fin m × Fin n → ℤ) (s : Fin (m - 1)) : Prop :=
  ∀ j1 j2 : Fin n,
    h (⟨s.val + 1, by omega⟩, j1) - h (⟨s.val, by omega⟩, j1) =
    h (⟨s.val + 1, by omega⟩, j2) - h (⟨s.val, by omega⟩, j2)

private instance instDecUnifRow {m n : ℕ} (h : Fin m × Fin n → ℤ) (s : Fin (m - 1)) :
    Decidable (isUnifRow h s) := by unfold isUnifRow; infer_instance

private def unifRows {m n : ℕ} (h : Fin m × Fin n → ℤ) : Finset (Fin (m - 1)) :=
  Finset.univ.filter (isUnifRow h)

private lemma unifCols_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) :
    unifCols (transp h) = unifRows h := by
  ext s; simp [unifCols, unifRows, isUnifCol, isUnifRow, transp]

private def colSlope {m n : ℕ} (hm : 1 ≤ m) (h : Fin m × Fin n → ℤ) (t : Fin (n - 1)) : ℤ :=
  h (⟨0, hm⟩, ⟨t.val + 1, by omega⟩) - h (⟨0, hm⟩, ⟨t.val, by omega⟩)

private def rowSlope {m n : ℕ} (hn : 1 ≤ n) (h : Fin m × Fin n → ℤ) (s : Fin (m - 1)) : ℤ :=
  h (⟨s.val + 1, by omega⟩, ⟨0, hn⟩) - h (⟨s.val, by omega⟩, ⟨0, hn⟩)

private lemma colSlope_pm1 {m n : ℕ} (hm : 1 ≤ m) {h : Fin m × Fin n → ℤ} (hh : IsNH h)
    (t : Fin (n - 1)) : colSlope hm h t = 1 ∨ colSlope hm h t = -1 := by
  have := nh_step_col hh ⟨0, hm⟩ (j := t.val) (by omega)
  unfold colSlope; omega

private lemma rowSlope_pm1 {m n : ℕ} (hn : 1 ≤ n) {h : Fin m × Fin n → ℤ} (hh : IsNH h)
    (s : Fin (m - 1)) : rowSlope hn h s = 1 ∨ rowSlope hn h s = -1 := by
  have := nh_step_row hh (i := s.val) (by omega) ⟨0, hn⟩
  unfold rowSlope; omega

private lemma unifCol_step {m n : ℕ} (hm : 1 ≤ m) {h : Fin m × Fin n → ℤ}
    {t : Fin (n - 1)} (ht : t ∈ unifCols h) (i : Fin m) :
    h (i, ⟨t.val + 1, by omega⟩) - h (i, ⟨t.val, by omega⟩) = colSlope hm h t :=
  (Finset.mem_filter.mp ht).2 i ⟨0, hm⟩

private lemma unifRow_step {m n : ℕ} (hn : 1 ≤ n) {h : Fin m × Fin n → ℤ}
    {s : Fin (m - 1)} (hs : s ∈ unifRows h) (j : Fin n) :
    h (⟨s.val + 1, by omega⟩, j) - h (⟨s.val, by omega⟩, j) = rowSlope hn h s :=
  (Finset.mem_filter.mp hs).2 j ⟨0, hn⟩

private def IsPrimCol (d : ℕ) {m v : ℕ} (P : Fin m × Fin v → ℤ) : Prop :=
  IsNH P ∧ (∀ j : Fin v, 0 < (colExt P j).card) ∧ extCnt P = d

private abbrev PrimCol (d m v : ℕ) : Type :=
  {P : Fin m × Fin v → ℤ // IsPrimCol d P}

private def IsPrim2D (d : ℕ) {u v : ℕ} (Q : Fin u × Fin v → ℤ) : Prop :=
  IsNH Q ∧ (∀ j : Fin v, 0 < (colExt Q j).card) ∧
  (∀ i : Fin u, 0 < (rowExt Q i).card) ∧ extCnt Q = d

private abbrev Prim2D (d u v : ℕ) : Type :=
  {Q : Fin u × Fin v → ℤ // IsPrim2D d Q}

private lemma finite_nh {m n : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n) :
    Finite {h : Fin m × Fin n → ℤ // IsNH h} := by
  refine Finite.of_injective (fun x u => (x.1 u : ZMod 3)) ?_
  rintro ⟨h1, hh1⟩ ⟨h2, hh2⟩ heq
  ext u
  have hmod : ∀ w, (h1 w : ZMod 3) = (h2 w : ZMod 3) := fun w => congr_fun heq w
  have heq_step : ∀ a b : ℤ, (a : ZMod 3) = (b : ZMod 3) → (a' b' : ℤ) →
      (a' : ZMod 3) = (b' : ZMod 3) → (a - a').natAbs = 1 → (b - b').natAbs = 1 →
      a = b → a' = b' := by
    intro a b hab a' b' ha'b' h1' h2' he
    subst he
    have hz : ((a' - b' : ℤ) : ZMod 3) = 0 := by
      push_cast; rw [ha'b', sub_self]
    have hdvd : (3 : ℤ) ∣ (a' - b') := (ZMod.intCast_zmod_eq_zero_iff_dvd (a' - b') 3).mp hz
    omega
  have hrow : ∀ (i : ℕ) (hi : i < m), h1 (⟨i, hi⟩, ⟨0, hn⟩) = h2 (⟨i, hi⟩, ⟨0, hn⟩) := by
    intro i; induction i with
    | zero =>
      intro hi
      rw [hh1.1 _ rfl, hh2.1 _ rfl]
    | succ i ih =>
      intro hi
      exact heq_step _ _ (hmod _) _ _ (hmod _)
        (hh1.2 _ _ (adj1_mk_row (by omega) hi ⟨0, hn⟩ (Or.inl rfl)))
        (hh2.2 _ _ (adj1_mk_row (by omega) hi ⟨0, hn⟩ (Or.inl rfl)))
        (ih (by omega))
  have hcol : ∀ (j : ℕ) (hj : j < n), h1 (u.1, ⟨j, hj⟩) = h2 (u.1, ⟨j, hj⟩) := by
    intro j; induction j with
    | zero => intro hj; exact hrow u.1.val u.1.isLt
    | succ j ih =>
      intro hj
      exact heq_step _ _ (hmod _) _ _ (hmod _)
        (hh1.2 _ _ (adj1_mk_col u.1 (by omega) hj (Or.inl rfl)))
        (hh2.2 _ _ (adj1_mk_col u.1 (by omega) hj (Or.inl rfl)))
        (ih (by omega))
  exact hcol u.2.val u.2.isLt

private lemma finite_nh_sub {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (P : (Fin m × Fin n → ℤ) → Prop) :
    Finite {h : Fin m × Fin n → ℤ // IsNH h ∧ P h} := by
  have : Finite {h : Fin m × Fin n → ℤ // IsNH h} := finite_nh hm hn
  exact Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : {h : Fin m × Fin n → ℤ // IsNH h}))
    (fun _ _ h => Subtype.ext (congr_arg (fun z : {h : Fin m × Fin n → ℤ // IsNH h} => z.1) h))

private lemma finite_primCol (d m v : ℕ) (hm : 1 ≤ m) (hv : 1 ≤ v) :
    Finite (PrimCol d m v) :=
  finite_nh_sub hm hv _

private lemma finite_prim2D (d u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Finite (Prim2D d u v) :=
  finite_nh_sub hu hv _

/-! ## Section 2: Boundary Constant-Offset Lemma & Frozen Columns -/

private lemma col_switch_has_min_and_max {m n : ℕ} (_hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h)
    (hnot : ¬ isUnifCol h ⟨0, by omega⟩) :
    (∃ i : Fin m, isMin h (i, ⟨0, by omega⟩)) ∧
    (∃ i : Fin m, isMax h (i, ⟨0, by omega⟩)) := by
  classical
  let f : Fin m → ℤ := fun i => h (i, ⟨1, by omega⟩) - h (i, ⟨0, by omega⟩)
  have hf_pm : ∀ i, f i = 1 ∨ f i = -1 := fun i => by
    have hs := nh_step_col hh i (j := 0) (by omega)
    dsimp [f]; exact (by rcases hs with hs | hs <;> [left; right] <;> change _ = _ at hs <;> linarith)
  have hhas_both : (∃ i, f i = 1) ∧ (∃ i, f i = -1) := by
    unfold isUnifCol at hnot
    push Not at hnot
    obtain ⟨i1, i2, hne⟩ := hnot
    dsimp at hne
    rcases hf_pm i1 with h1 | h1 <;> rcases hf_pm i2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩
    · exact ⟨⟨i2, h2⟩, ⟨i1, h1⟩⟩
    · exact absurd (h1.trans h2.symm) hne
  have hmin : ∀ (g : Fin m × Fin n → ℤ), IsNH g →
      (∃ i, g (i, ⟨1, by omega⟩) - g (i, ⟨0, by omega⟩) = 1) →
      ∃ i : Fin m, isMin g (i, ⟨0, by omega⟩) := by
    intro g hg ⟨i0, hi0⟩
    let S : Finset (Fin m) := Finset.univ.filter fun i =>
      g (i, ⟨1, by omega⟩) - g (i, ⟨0, by omega⟩) = 1
    have hSne : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
    obtain ⟨i, hiS, hmin_i⟩ := S.exists_min_image (fun k => g (k, ⟨0, by omega⟩)) hSne
    have hf_i : g (i, ⟨1, by omega⟩) - g (i, ⟨0, by omega⟩) = 1 := (Finset.mem_filter.mp hiS).2
    refine ⟨i, fun v hv => ?_⟩
    rcases adj1_cases hv with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
    · dsimp at hcol
      have hv2 : v.2.val = 1 := by omega
      have hveq : v = (i, ⟨1, by omega⟩) := Prod.ext hrow.symm (Fin.ext hv2)
      rw [hveq]; omega
    · dsimp at hrow
      rcases hrow with hdown | hup
      · have hi1 : i.val + 1 < m := by omega
        have hveq : v = (⟨i.val + 1, hi1⟩, ⟨0, by omega⟩) :=
          Prod.ext (Fin.ext hdown.symm) hcol.symm
        rw [hveq]
        rcases nh_step_row hg hi1 ⟨0, by omega⟩ with hs | hs
        · exact hs
        · exfalso
          have hf_next := nh_step_col hg ⟨i.val + 1, hi1⟩ (j := 0) (by omega)
          have hsq := (nh_square_switch_col hg hi1 (j := 0) (by omega)).1
          have h10 : (⟨0 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
          change g (⟨i.val + 1, hi1⟩, ⟨1, by omega⟩) = _ ∨
            g (⟨i.val + 1, hi1⟩, ⟨1, by omega⟩) = _ at hf_next
          change g (i, ⟨1, by omega⟩) - g (i, ⟨0, by omega⟩) = 1 →
            g (⟨i.val + 1, hi1⟩, ⟨1, by omega⟩) - g (⟨i.val + 1, hi1⟩, ⟨0, by omega⟩) = -1 →
            g (⟨i.val + 1, hi1⟩, ⟨0, by omega⟩) = g (i, ⟨0, by omega⟩) + 1 at hsq
          rcases hf_next with hfn | hfn
          · have : (⟨i.val + 1, hi1⟩ : Fin m) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
            have := hmin_i _ this; linarith
          · have := hsq hf_i (by linarith); linarith
      · have hi1 : v.1.val + 1 < m := by omega
        have hveq : v = (⟨v.1.val, by omega⟩, ⟨0, by omega⟩) := Prod.ext rfl hcol.symm
        have heqi : i = ⟨v.1.val + 1, hi1⟩ := Fin.ext hup.symm
        rw [hveq]
        have hstep := nh_step_row hg hi1 ⟨0, by omega⟩
        rw [← heqi] at hstep
        rcases hstep with hs | hs
        · exfalso
          have hf_prev := nh_step_col hg ⟨v.1.val, by omega⟩ (j := 0) (by omega)
          have hsq := (nh_square_switch_col hg hi1 (j := 0) (by omega)).2
          change g (⟨v.1.val, by omega⟩, ⟨1, by omega⟩) = _ ∨
            g (⟨v.1.val, by omega⟩, ⟨1, by omega⟩) = _ at hf_prev
          change g (⟨v.1.val, by omega⟩, ⟨1, by omega⟩) - g (⟨v.1.val, by omega⟩, ⟨0, by omega⟩) = -1 →
            g (⟨v.1.val + 1, hi1⟩, ⟨1, by omega⟩) - g (⟨v.1.val + 1, hi1⟩, ⟨0, by omega⟩) = 1 →
            g (⟨v.1.val + 1, hi1⟩, ⟨0, by omega⟩) = g (⟨v.1.val, by omega⟩, ⟨0, by omega⟩) - 1 at hsq
          rcases hf_prev with hfp | hfp
          · have : (⟨v.1.val, by omega⟩ : Fin m) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
            have := hmin_i _ this; linarith
          · have := hsq (by linarith) (by rw [← heqi]; exact hf_i); rw [← heqi] at this; linarith
        · omega
  refine ⟨hmin h hh hhas_both.1, ?_⟩
  obtain ⟨i, hi⟩ := hmin (negH h) (isNH_neg hh) (by
    obtain ⟨j, hj⟩ := hhas_both.2
    exact ⟨j, by dsimp [negH, f] at hj ⊢; omega⟩)
  exact ⟨i, (isMin_neg h (i, ⟨0, by omega⟩)).mp hi⟩

private lemma left_boundary_ext_and_unif {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) :
    0 < (colExt h ⟨0, by omega⟩).card ∧
    ((colExt h ⟨0, by omega⟩).card = 1 → ⟨0, by omega⟩ ∈ unifCols h) := by
  classical
  constructor
  · by_cases hu : isUnifCol h ⟨0, by omega⟩
    · have hf0 : ∀ i : Fin m,
          h (i, ⟨1, by omega⟩) - h (i, ⟨0, by omega⟩) = colSlope (by omega) h ⟨0, by omega⟩ :=
        fun i => hu i ⟨0, by omega⟩
      rcases colSlope_pm1 (by omega) hh ⟨0, by omega⟩ with hs | hs
      · obtain ⟨i, _, hmi⟩ := Finset.univ.exists_min_image (fun k => h (k, ⟨0, by omega⟩))
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        refine Finset.card_pos.mpr ⟨i, ?_⟩
        simp only [colExt, Finset.mem_filter, Finset.mem_univ, true_and]
        left; intro v hv
        rcases adj1_cases hv with ⟨hr, hc⟩ | ⟨hc, hr⟩
        · dsimp at hc
          have hv2 : v.2.val = 1 := by omega
          have : v = (i, ⟨1, by omega⟩) := Prod.ext hr.symm (Fin.ext hv2)
          rw [this]; have := hf0 i; omega
        · have hne := hh.2 (i, ⟨0, by omega⟩) v hv
          have hle := hmi v.1 (Finset.mem_univ _)
          have : v = (v.1, ⟨0, by omega⟩) := Prod.ext rfl hc.symm
          rw [this] at hne ⊢; omega
      · obtain ⟨i, _, hma⟩ := Finset.univ.exists_max_image (fun k => h (k, ⟨0, by omega⟩))
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        refine Finset.card_pos.mpr ⟨i, ?_⟩
        simp only [colExt, Finset.mem_filter, Finset.mem_univ, true_and]
        right; intro v hv
        rcases adj1_cases hv with ⟨hr, hc⟩ | ⟨hc, hr⟩
        · dsimp at hc
          have hv2 : v.2.val = 1 := by omega
          have : v = (i, ⟨1, by omega⟩) := Prod.ext hr.symm (Fin.ext hv2)
          rw [this]; have := hf0 i; omega
        · have hne := hh.2 (i, ⟨0, by omega⟩) v hv
          have hle := hma v.1 (Finset.mem_univ _)
          have : v = (v.1, ⟨0, by omega⟩) := Prod.ext rfl hc.symm
          rw [this] at hne ⊢; omega
    · obtain ⟨⟨i1, h1⟩, _⟩ := col_switch_has_min_and_max hm hn hh hu
      exact Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩⟩
  · intro hc1
    by_contra hnot
    have hnot' : ¬ isUnifCol h ⟨0, by omega⟩ := by
      intro hu; exact hnot (by simp [unifCols, hu])
    obtain ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩ := col_switch_has_min_and_max hm hn hh hnot'
    have hne : i1 ≠ i2 := fun heq => by
      subst heq; exact not_isMin_and_isMax hm h1 h2
    have hsub : ({i1, i2} : Finset (Fin m)) ⊆ colExt h ⟨0, by omega⟩ := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne, hc1] at hle
    omega

private lemma hflip_isNH {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) :
    IsNH (fun u : Fin m × Fin n =>
      h (u.1, ⟨n - 1 - u.2.val, by omega⟩) - h (⟨0, hm⟩, ⟨n - 1, by omega⟩)) := by
  refine ⟨fun u hu => ?_, fun u v hv => ?_⟩
  · have : u = (⟨0, hm⟩, ⟨0, hn⟩) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [this]; dsimp; simp
  · dsimp
    have hsub : (h (u.1, ⟨n - 1 - u.2.val, by omega⟩) - h (⟨0, hm⟩, ⟨n - 1, by omega⟩)) -
        (h (v.1, ⟨n - 1 - v.2.val, by omega⟩) - h (⟨0, hm⟩, ⟨n - 1, by omega⟩)) =
        h (u.1, ⟨n - 1 - u.2.val, by omega⟩) - h (v.1, ⟨n - 1 - v.2.val, by omega⟩) := by ring
    rw [hsub]
    have h1 := u.2.isLt; have h2 := v.2.isLt
    exact hh.2 _ _ (by unfold adj1 at hv ⊢; dsimp; omega)

private lemma right_boundary_ext_and_unif {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) :
    0 < (colExt h ⟨n - 1, by omega⟩).card ∧
    ((colExt h ⟨n - 1, by omega⟩).card = 1 → ⟨n - 2, by omega⟩ ∈ unifCols h) := by
  let g : Fin m × Fin n → ℤ := fun u =>
    h (u.1, ⟨n - 1 - u.2.val, by omega⟩) - h (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  have hg := hflip_isNH (by omega) (by omega) hh
  have hext : ∀ i : Fin m, isExt g (i, ⟨0, by omega⟩) ↔ isExt h (i, ⟨n - 1, by omega⟩) := by
    intro i
    have hmin : isMin g (i, ⟨0, by omega⟩) ↔ isMin h (i, ⟨n - 1, by omega⟩) := by
      constructor
      · intro H v hv
        have := H (v.1, ⟨n - 1 - v.2.val, by omega⟩)
          (by unfold adj1 at hv ⊢; dsimp at hv ⊢; have := v.2.isLt; omega)
        dsimp [g] at this
        have hveq : (⟨n - 1 - (n - 1 - v.2.val), by omega⟩ : Fin n) = v.2 :=
          Fin.ext (by dsimp; have := v.2.isLt; omega)
        rw [hveq] at this; change h (v.1, v.2) - h (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = h (i, ⟨n - 1 - 0, by omega⟩) - h (⟨0, by omega⟩, ⟨n - 1, by omega⟩) + 1 at this
        rw [show (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from rfl] at this; linarith
      · intro H v hv
        have := H (v.1, ⟨n - 1 - v.2.val, by omega⟩)
          (by unfold adj1 at hv ⊢; dsimp at hv ⊢; have := v.2.isLt; omega)
        dsimp [g] at this ⊢
        linarith
    have hmax : isMax g (i, ⟨0, by omega⟩) ↔ isMax h (i, ⟨n - 1, by omega⟩) := by
      constructor
      · intro H v hv
        have := H (v.1, ⟨n - 1 - v.2.val, by omega⟩)
          (by unfold adj1 at hv ⊢; dsimp at hv ⊢; have := v.2.isLt; omega)
        dsimp [g] at this
        have hveq : (⟨n - 1 - (n - 1 - v.2.val), by omega⟩ : Fin n) = v.2 :=
          Fin.ext (by dsimp; have := v.2.isLt; omega)
        rw [hveq] at this; change h (v.1, v.2) - h (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = h (i, ⟨n - 1 - 0, by omega⟩) - h (⟨0, by omega⟩, ⟨n - 1, by omega⟩) - 1 at this
        rw [show (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from rfl] at this; linarith
      · intro H v hv
        have := H (v.1, ⟨n - 1 - v.2.val, by omega⟩)
          (by unfold adj1 at hv ⊢; dsimp at hv ⊢; have := v.2.isLt; omega)
        dsimp [g] at this ⊢
        linarith
    unfold isExt; rw [hmin, hmax]
  have hcard : colExt g ⟨0, by omega⟩ = colExt h ⟨n - 1, by omega⟩ := by
    ext i; simp [colExt, hext]
  obtain ⟨hpos, huni⟩ := left_boundary_ext_and_unif hm hn hg
  refine ⟨by rwa [← hcard], fun hc1 => ?_⟩
  have hu := (Finset.mem_filter.mp (huni (by rwa [hcard]))).2
  simp only [unifCols, Finset.mem_filter, Finset.mem_univ, true_and, isUnifCol]
  intro i1 i2
  have := hu i1 i2
  dsimp [g] at this
  have h1 : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have h3 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  change (h (i1, ⟨n - 1 - 1, by omega⟩) - _) - (h (i1, ⟨n - 1, by omega⟩) - _) =
    (h (i2, ⟨n - 1 - 1, by omega⟩) - _) - (h (i2, ⟨n - 1, by omega⟩) - _) at this
  rw [h1] at this; rw [h3]; omega

private lemma occCols_card_bounds {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) :
    2 ≤ (occCols h).card ∧ (occCols h).card ≤ extCnt h := by
  constructor
  · have h0 : ⟨0, by omega⟩ ∈ occCols h :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (left_boundary_ext_and_unif hm hn hh).1⟩
    have hl : ⟨n - 1, by omega⟩ ∈ occCols h :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (right_boundary_ext_and_unif hm hn hh).1⟩
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    calc 2 = ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)).card :=
          (Finset.card_pair hne).symm
      _ ≤ (occCols h).card := Finset.card_le_card (by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption)
  · rw [extCnt_eq_sum_cols]
    calc (occCols h).card = ∑ _j ∈ occCols h, 1 := by simp
      _ ≤ ∑ j ∈ occCols h, (colExt h j).card :=
          Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : Fin n, (colExt h j).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private lemma frozen_interior_col {m n : ℕ} (hm : 2 ≤ m) (_hn : 3 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (j : ℕ) (hj0 : 1 ≤ j) (hj1 : j + 1 < n)
    (hzero : (colExt h ⟨j, by omega⟩).card = 0) :
    (∀ i1 i2 : Fin m,
      h (i1, ⟨j, by omega⟩) - h (i1, ⟨j - 1, by omega⟩) =
      h (i2, ⟨j, by omega⟩) - h (i2, ⟨j - 1, by omega⟩)) ∧
    (∀ i : Fin m,
      h (i, ⟨j + 1, hj1⟩) - h (i, ⟨j, by omega⟩) =
      h (i, ⟨j, by omega⟩) - h (i, ⟨j - 1, by omega⟩)) := by
  have hno : ∀ i : Fin m, ¬isExt h (i, ⟨j, by omega⟩) := by
    intro i hi
    have hmem : i ∈ colExt h ⟨j, by omega⟩ := by simp [colExt, hi]
    have := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  -- First prove horizontal step agrees across column j at every row i
  have hhoriz : ∀ i : Fin m,
      h (i, ⟨j + 1, hj1⟩) - h (i, ⟨j, by omega⟩) =
      h (i, ⟨j, by omega⟩) - h (i, ⟨j - 1, by omega⟩) := by
    have hnot_opp : ∀ (k : ℕ) (hk : k < m),
        ¬(h (⟨k, hk⟩, ⟨j - 1, by omega⟩) = h (⟨k, hk⟩, ⟨j, by omega⟩) + 1 ∧
          h (⟨k, hk⟩, ⟨j + 1, hj1⟩) = h (⟨k, hk⟩, ⟨j, by omega⟩) + 1) ∧
        ¬(h (⟨k, hk⟩, ⟨j - 1, by omega⟩) = h (⟨k, hk⟩, ⟨j, by omega⟩) - 1 ∧
          h (⟨k, hk⟩, ⟨j + 1, hj1⟩) = h (⟨k, hk⟩, ⟨j, by omega⟩) - 1) := by
      -- Prove by contradiction: if left & right are both +1, minimize on maximal such block
      have hmin_blk : ∀ (g : Fin m × Fin n → ℤ), IsNH g →
          (∀ i : Fin m, ¬isExt g (i, ⟨j, by omega⟩)) →
          ∀ (k : ℕ) (hk : k < m),
          ¬(g (⟨k, hk⟩, ⟨j - 1, by omega⟩) = g (⟨k, hk⟩, ⟨j, by omega⟩) + 1 ∧
            g (⟨k, hk⟩, ⟨j + 1, hj1⟩) = g (⟨k, hk⟩, ⟨j, by omega⟩) + 1) := by
        intro g hg hno_g k hk ⟨hL, hR⟩
        let S : Finset (Fin m) := Finset.univ.filter fun i =>
          g (i, ⟨j - 1, by omega⟩) = g (i, ⟨j, by omega⟩) + 1 ∧
          g (i, ⟨j + 1, hj1⟩) = g (i, ⟨j, by omega⟩) + 1
        have hSne : S.Nonempty := ⟨⟨k, hk⟩, by simp [S, hL, hR]⟩
        obtain ⟨i, hiS, hmi⟩ := S.exists_min_image (fun r => g (r, ⟨j, by omega⟩)) hSne
        obtain ⟨hiL, hiR⟩ := (Finset.mem_filter.mp hiS).2
        refine hno_g i (Or.inl fun v hv => ?_)
        rcases adj1_cases hv with ⟨hr, hc⟩ | ⟨hc, hr⟩
        · dsimp at hc
          rcases hc with hc1 | hc2
          · have : v = (i, ⟨j + 1, hj1⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
            rw [this]; exact hiR
          · have : v = (i, ⟨j - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
            rw [this]; exact hiL
        · dsimp at hr
          rcases hr with hd | hu
          · have hi1 : i.val + 1 < m := by omega
            have hveq : v = (⟨i.val + 1, hi1⟩, ⟨j, by omega⟩) :=
              Prod.ext (Fin.ext hd.symm) hc.symm
            rw [hveq]
            rcases nh_step_row hg hi1 ⟨j, by omega⟩ with hs | hs
            · exact hs
            · exfalso
              have hsqL := (nh_square_switch_col hg hi1 (j := j - 1) (by omega)).2
              have hsqR := (nh_square_switch_col hg hi1 (j := j) (by omega)).1
              have hjl : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [hjl] at hsqL
              have hL' : g (⟨i.val + 1, hi1⟩, ⟨j - 1, by omega⟩) =
                  g (⟨i.val + 1, hi1⟩, ⟨j, by omega⟩) + 1 := by
                rcases nh_step_col hg ⟨i.val + 1, hi1⟩ (j := j - 1) (by omega) with ha | ha
                · simp only [hjl] at ha
                  have := hsqL (by linarith) (by linarith); linarith
                · simp only [hjl] at ha; omega
              have hR' : g (⟨i.val + 1, hi1⟩, ⟨j + 1, hj1⟩) =
                  g (⟨i.val + 1, hi1⟩, ⟨j, by omega⟩) + 1 := by
                rcases nh_step_col hg ⟨i.val + 1, hi1⟩ (j := j) (by omega) with ha | ha
                · exact ha
                · have := hsqR (by linarith) (by linarith); linarith
              have hmem : (⟨i.val + 1, hi1⟩ : Fin m) ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL', hR'⟩
              have := hmi _ hmem; linarith
          · have hv1 : v.1.val + 1 < m := by omega
            have hveq : v = (⟨v.1.val, by omega⟩, ⟨j, by omega⟩) := Prod.ext rfl hc.symm
            have heqi : i = ⟨v.1.val + 1, hv1⟩ := Fin.ext hu.symm
            rw [hveq]
            have hstep := nh_step_row hg hv1 ⟨j, by omega⟩
            rw [← heqi] at hstep
            rcases hstep with hs | hs
            · exfalso
              have hsqL := (nh_square_switch_col hg hv1 (j := j - 1) (by omega)).1
              have hsqR := (nh_square_switch_col hg hv1 (j := j) (by omega)).2
              have hjl : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [hjl] at hsqL
              have hL' : g (⟨v.1.val, by omega⟩, ⟨j - 1, by omega⟩) =
                  g (⟨v.1.val, by omega⟩, ⟨j, by omega⟩) + 1 := by
                rcases nh_step_col hg ⟨v.1.val, by omega⟩ (j := j - 1) (by omega) with ha | ha
                · simp only [hjl] at ha
                  have := hsqL (by omega) (by rw [← heqi]; omega)
                  rw [← heqi] at this; omega
                · simp only [hjl] at ha; omega
              have hR' : g (⟨v.1.val, by omega⟩, ⟨j + 1, hj1⟩) =
                  g (⟨v.1.val, by omega⟩, ⟨j, by omega⟩) + 1 := by
                rcases nh_step_col hg ⟨v.1.val, by omega⟩ (j := j) (by omega) with ha | ha
                · exact ha
                · have := hsqR (by omega) (by rw [← heqi]; omega)
                  rw [← heqi] at this; omega
              have hmem : (⟨v.1.val, by omega⟩ : Fin m) ∈ S := by simp [S, hL', hR']
              have := hmi _ hmem; omega
            · omega
      intro k hk
      refine ⟨hmin_blk h hh hno k hk, ?_⟩
      intro ⟨hL, hR⟩
      exact hmin_blk (negH h) (isNH_neg hh) (fun i hi => hno i ((isExt_neg h _).mp hi)) k hk
        ⟨by dsimp [negH]; omega, by dsimp [negH]; omega⟩
    intro i
    have hL := nh_step_col hh i (j := j - 1) (by omega)
    have hR := nh_step_col hh i (j := j) (by omega)
    have hjl : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
    simp only [hjl] at hL
    have ⟨hn1, hn2⟩ := hnot_opp i.val i.isLt
    rcases hL with a | a <;> rcases hR with b | b
    · omega
    · exfalso; apply hn2; exact ⟨by linarith, by linarith⟩
    · exfalso; apply hn1; exact ⟨by linarith, by linarith⟩
    · omega
  -- Second prove the common step is constant in i
  refine ⟨?_, hhoriz⟩
  have hstep : ∀ (i : ℕ) (hi : i + 1 < m),
      h (⟨i + 1, hi⟩, ⟨j, by omega⟩) - h (⟨i + 1, hi⟩, ⟨j - 1, by omega⟩) =
      h (⟨i, by omega⟩, ⟨j, by omega⟩) - h (⟨i, by omega⟩, ⟨j - 1, by omega⟩) := by
    intro i hi
    have hjl : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
    have hL0 := nh_step_col hh ⟨i, by omega⟩ (j := j - 1) (by omega)
    have hL1 := nh_step_col hh ⟨i + 1, hi⟩ (j := j - 1) (by omega)
    simp only [hjl] at hL0 hL1
    have hR0 := hhoriz ⟨i, by omega⟩
    have hR1 := hhoriz ⟨i + 1, hi⟩
    have hsqL := nh_square_switch_col hh hi (j := j - 1) (by omega)
    have hsqR := nh_square_switch_col hh hi (j := j) (by omega)
    simp only [hjl] at hsqL
    rcases hL0 with a0 | a0 <;> rcases hL1 with a1 | a1
    · omega
    · exfalso
      have hup := hsqL.1 (by omega) (by omega)
      have hdn := hsqR.1 (by omega) (by omega)
      omega
    · exfalso
      have hup := hsqL.2 (by omega) (by omega)
      have hdn := hsqR.2 (by omega) (by omega)
      omega
    · omega
  have hbase : ∀ (i : ℕ) (hi : i < m),
      h (⟨i, hi⟩, ⟨j, by omega⟩) - h (⟨i, hi⟩, ⟨j - 1, by omega⟩) =
      h (⟨0, by omega⟩, ⟨j, by omega⟩) - h (⟨0, by omega⟩, ⟨j - 1, by omega⟩) := by
    intro i; induction i with
    | zero => intro hi; rfl
    | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]
  intro i1 i2
  rw [hbase i1.val i1.isLt, hbase i2.val i2.isLt]

/-! ## Section 3: Same-Slope Strip Lemma and Key Bound `unif_sum_le_d` -/

private lemma card_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun r : Fin n => r.val < k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf : (Finset.univ.filter fun r : Fin n => r.val < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter fun r : Fin n => r.val < k) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases he : r.val = k
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (by omega)
      · rintro (rfl | h)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt h
    have hn : (⟨k, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun r : Fin n => r.val < k) := by simp
    rw [hf, Finset.card_insert_of_notMem hn, ih (by omega)]

/-- A same-slope row strip bounded above by `+1` and below by `+1` uniform gaps contains
at least two extrema (one strict local max and one strict local min). -/
private lemma same_slope_row_strip_two_extrema_pos {u v : ℕ} (hu : 3 ≤ u) (hv : 1 ≤ v)
    {Q : Fin u × Fin v → ℤ} (hQ : IsNH Q)
    {L R : ℕ} (hL : 1 ≤ L) (hLR : L < R) (hR : R ≤ u - 2)
    (htop : ∀ j : Fin v, Q (⟨L - 1, by omega⟩, j) = Q (⟨L, by omega⟩, j) - 1)
    (hbot : ∀ j : Fin v, Q (⟨R + 1, by omega⟩, j) = Q (⟨R, by omega⟩, j) + 1)
    (hdrop : ∃ (i : ℕ) (hi : L ≤ i ∧ i < R) (j : Fin v),
      Q (⟨i + 1, by omega⟩, j) = Q (⟨i, by omega⟩, j) - 1) :
    2 ≤ (Finset.univ.filter fun w : Fin u × Fin v =>
      L ≤ w.1.val ∧ w.1.val ≤ R ∧ isExt Q w).card := by
  classical
  obtain ⟨i0, ⟨hL0, hR0⟩, j0, hd0⟩ := hdrop
  -- 1. Strict local max from maximizing Q on S = {(i, j) | L ≤ i < R ∧ Q(i+1, j) = Q(i, j) - 1}
  let S : Finset (Fin u × Fin v) := Finset.univ.filter fun w =>
    L ≤ w.1.val ∧ w.1.val < R ∧
    ∃ hi : w.1.val + 1 < u, Q (⟨w.1.val + 1, hi⟩, w.2) = Q w - 1
  have hSne : S.Nonempty := ⟨(⟨i0, by omega⟩, j0), by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL0, hR0, by dsimp; omega, hd0⟩⟩
  obtain ⟨wM, hwMS, hM_max⟩ := S.exists_max_image Q hSne
  obtain ⟨hML, hMR, hM1, hMdrop⟩ := (Finset.mem_filter.mp hwMS).2
  have hwM_max : isMax Q wM := by
    intro w' hw'
    rcases adj1_cases hw' with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · have hne := hQ.2 wM w' hw'
      rcases hc with hc1 | hc2
      · have hj1 : wM.2.val + 1 < v := by have := w'.2.isLt; omega
        have hweq : w' = (wM.1, ⟨wM.2.val + 1, hj1⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
        rw [hweq] at hne ⊢
        rcases nh_step_col hQ wM.1 hj1 with hs | hs
        · exfalso
          have hsq := nh_square_flip_row hQ hM1 hj1 hMdrop hs
          have hmem : (wM.1, ⟨wM.2.val + 1, hj1⟩) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hML, hMR, hM1, by dsimp; linarith⟩
          have := hM_max _ hmem; linarith
        · exact hs
      · have hj1 : w'.2.val + 1 < v := by have := wM.2.isLt; omega
        have heqj : wM.2 = ⟨w'.2.val + 1, hj1⟩ := Fin.ext hc2.symm
        have hstep := nh_step_col hQ wM.1 hj1
        have hweq : w' = (wM.1, w'.2) := Prod.ext hr.symm rfl
        have hQeq : Q (wM.1, ⟨w'.2.val + 1, hj1⟩) = Q wM := by
          congr 1; exact Prod.ext rfl heqj.symm
        rw [hQeq] at hstep
        have hQeq2 : Q (wM.1, ⟨w'.2.val, by omega⟩) = Q w' := by
          congr 1; exact Prod.ext hr rfl
        rw [hQeq2] at hstep
        rcases hstep with hs | hs
        · omega
        · exfalso
          have hsq := nh_square_flip_row' hQ hM1 hj1
            (by
              have he1 : Q (⟨wM.1.val + 1, hM1⟩, ⟨w'.2.val + 1, hj1⟩) =
                  Q (⟨wM.1.val + 1, hM1⟩, wM.2) := by congr 1; exact Prod.ext rfl heqj.symm
              rw [he1, hMdrop, hQeq])
            (by rw [hQeq2, hQeq]; omega)
          have hmem : (wM.1, w'.2) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hML, hMR, hM1, by
              change Q (⟨wM.1.val + 1, hM1⟩, ⟨w'.2.val, by omega⟩) = Q (wM.1, w'.2) - 1
              rw [hsq, hQeq]; linarith [hQeq2]⟩
          have := hM_max _ hmem; linarith
    · rcases hr with hd | hu_step
      · have hweq : w' = (⟨wM.1.val + 1, hM1⟩, wM.2) := Prod.ext (Fin.ext hd.symm) hc.symm
        rw [hweq]; exact hMdrop
      · by_cases hEqL : wM.1.val = L
        · have hweq : w' = (⟨L - 1, by omega⟩, wM.2) := Prod.ext (Fin.ext (by dsimp; omega)) hc.symm
          have hwMeq : Q wM = Q (⟨L, by omega⟩, wM.2) := by congr 1; exact Prod.ext (Fin.ext hEqL) rfl
          rw [hweq, hwMeq]; exact htop wM.2
        · have hi1 : w'.1.val + 1 < u := by have := wM.1.isLt; omega
          have heqi : wM.1 = ⟨w'.1.val + 1, hi1⟩ := Fin.ext hu_step.symm
          have hstep := nh_step_row hQ hi1 wM.2
          have hQ1 : Q (⟨w'.1.val + 1, hi1⟩, wM.2) = Q wM := by
            congr 1; exact Prod.ext heqi.symm rfl
          have hQ2 : Q (⟨w'.1.val, by omega⟩, wM.2) = Q w' := by
            congr 1; exact Prod.ext rfl hc
          rw [hQ1, hQ2] at hstep
          rcases hstep with hs | hs
          · omega
          have hmem : (w'.1, wM.2) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hi1, by
                dsimp; rw [hQ1]; linarith [hQ2]⟩
          have := hM_max _ hmem; linarith
  -- 2. Strict local min from minimizing Q on T = {(i, j) | L < i ≤ R ∧ Q(i-1, j) = Q(i, j) + 1}
  let T : Finset (Fin u × Fin v) := Finset.univ.filter fun w =>
    L < w.1.val ∧ w.1.val ≤ R ∧
    ∃ hi : 0 < w.1.val, Q (⟨w.1.val - 1, by omega⟩, w.2) = Q w + 1
  have hTne : T.Nonempty := ⟨(⟨i0 + 1, by omega⟩, j0),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, by dsimp; omega, by
      dsimp; exact (by omega : Q (⟨i0, by omega⟩, j0) = Q (⟨i0 + 1, by omega⟩, j0) + 1)⟩⟩
  obtain ⟨wm, hwmT, hm_min⟩ := T.exists_min_image Q hTne
  obtain ⟨hmL, hmR, hm_pos, hmdrop⟩ := (Finset.mem_filter.mp hwmT).2
  have hwm_min : isMin Q wm := by
    intro w' hw'
    rcases adj1_cases hw' with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · have hne := hQ.2 wm w' hw'
      rcases hc with hc1 | hc2
      · have hj1 : wm.2.val + 1 < v := by have := w'.2.isLt; omega
        have hweq : w' = (wm.1, ⟨wm.2.val + 1, hj1⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
        rw [hweq] at hne ⊢
        rcases nh_step_col hQ wm.1 hj1 with hs | hs
        · exact hs
        · exfalso
          have h1 := hQ.2 (⟨wm.1.val - 1, by omega⟩, wm.2)
            (⟨wm.1.val - 1, by omega⟩, ⟨wm.2.val + 1, hj1⟩)
            (adj1_mk_col _ wm.2.isLt hj1 (Or.inl rfl))
          have h2 := hQ.2 (⟨wm.1.val - 1, by omega⟩, wm.2) wm
            (adj1_mk_row (by omega) wm.1.isLt wm.2 (Or.inl (by omega)))
          have h3 := hQ.2 (⟨wm.1.val - 1, by omega⟩, ⟨wm.2.val + 1, hj1⟩)
            (wm.1, ⟨wm.2.val + 1, hj1⟩)
            (adj1_mk_row (by omega) wm.1.isLt ⟨wm.2.val + 1, hj1⟩ (Or.inl (by omega)))
          have h4 := hQ.2 wm (wm.1, ⟨wm.2.val + 1, hj1⟩)
            (adj1_mk_col wm.1 wm.2.isLt hj1 (Or.inl rfl))
          have hmem : (wm.1, ⟨wm.2.val + 1, hj1⟩) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmL, hmR, hm_pos, by
              change Q (⟨wm.1.val - 1, by omega⟩, ⟨wm.2.val + 1, hj1⟩) =
                Q (wm.1, ⟨wm.2.val + 1, hj1⟩) + 1
              have h1' : (Q (⟨wm.1.val - 1, by omega⟩, wm.2) -
                  Q (⟨wm.1.val - 1, by omega⟩, ⟨wm.2.val + 1, hj1⟩)).natAbs = 1 := h1
              have h3' : (Q (⟨wm.1.val - 1, by omega⟩, ⟨wm.2.val + 1, hj1⟩) -
                  Q (wm.1, ⟨wm.2.val + 1, hj1⟩)).natAbs = 1 := h3
              have hd' : Q (⟨wm.1.val - 1, by omega⟩, wm.2) = Q wm + 1 := hmdrop
              have hs' : Q (wm.1, ⟨wm.2.val + 1, hj1⟩) = Q wm - 1 := hs
              omega⟩
          have := hm_min _ hmem; linarith
      · have hj1 : w'.2.val + 1 < v := by have := wm.2.isLt; omega
        have heqj : wm.2 = ⟨w'.2.val + 1, hj1⟩ := Fin.ext hc2.symm
        have hstep := nh_step_col hQ wm.1 hj1
        have hQ1 : Q (wm.1, ⟨w'.2.val + 1, hj1⟩) = Q wm := by
          congr 1; exact Prod.ext rfl heqj.symm
        have hQ2 : Q (wm.1, ⟨w'.2.val, by omega⟩) = Q w' := by
          congr 1; exact Prod.ext hr rfl
        rw [hQ1, hQ2] at hstep
        rcases hstep with hs | hs
        · exfalso
          have h1 := hQ.2 (⟨wm.1.val - 1, by omega⟩, wm.2) (⟨wm.1.val - 1, by omega⟩, w'.2)
            (adj1_mk_col _ wm.2.isLt w'.2.isLt (Or.inr hc2))
          have h2 := hQ.2 (⟨wm.1.val - 1, by omega⟩, wm.2) wm
            (adj1_mk_row (by omega) wm.1.isLt wm.2 (Or.inl (by omega)))
          have h3 := hQ.2 (⟨wm.1.val - 1, by omega⟩, w'.2) (wm.1, w'.2)
            (adj1_mk_row (by omega) wm.1.isLt w'.2 (Or.inl (by omega)))
          have h4 := hQ.2 wm (wm.1, w'.2)
            (adj1_mk_col wm.1 wm.2.isLt w'.2.isLt (Or.inr hc2))
          have hmem : (wm.1, w'.2) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmL, hmR, hm_pos, by
              change Q (⟨wm.1.val - 1, by omega⟩, w'.2) = Q (wm.1, w'.2) + 1
              have hQeq' : Q (wm.1, w'.2) = Q w' := congr_arg Q (Prod.ext hr rfl)
              rw [hQeq']; change Q (⟨wm.1.val - 1, by omega⟩, w'.2) = Q w' + 1; omega⟩
          have := hm_min _ hmem; linarith
        · omega
    · rcases hr with hd | hu_step
      · by_cases hEqR : wm.1.val = R
        · have hweq : w' = (⟨R + 1, by omega⟩, wm.2) := Prod.ext (Fin.ext (by dsimp; omega)) hc.symm
          have hwmeq : Q wm = Q (⟨R, by omega⟩, wm.2) := by congr 1; exact Prod.ext (Fin.ext hEqR) rfl
          rw [hweq, hwmeq]; exact hbot wm.2
        · have hi1 : wm.1.val + 1 < u := by have := w'.1.isLt; omega
          have hweq : w' = (⟨wm.1.val + 1, hi1⟩, wm.2) := Prod.ext (Fin.ext hd.symm) hc.symm
          rw [hweq]
          rcases nh_step_row hQ hi1 wm.2 with hs | hs
          · exact hs
          · exfalso
            have hmem : (⟨wm.1.val + 1, hi1⟩, wm.2) ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega,
                by dsimp; omega, by
                  dsimp
                  change Q (⟨wm.1.val, by omega⟩, wm.2) = Q (⟨wm.1.val + 1, hi1⟩, wm.2) + 1
                  linarith⟩
            have := hm_min _ hmem; linarith
      · have hweq : w' = (⟨wm.1.val - 1, by omega⟩, wm.2) := Prod.ext (Fin.ext (by dsimp; omega)) hc.symm
        rw [hweq]; exact hmdrop
  have hne : wM ≠ wm := fun heq => by
    subst heq; exact not_isMin_and_isMax (by omega) hwm_min hwM_max
  have hsub : ({wM, wm} : Finset (Fin u × Fin v)) ⊆
      Finset.univ.filter (fun w : Fin u × Fin v => L ≤ w.1.val ∧ w.1.val ≤ R ∧ isExt Q w) := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hML, by omega, Or.inr hwM_max⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hmR, Or.inl hwm_min⟩
  calc 2 = ({wM, wm} : Finset (Fin u × Fin v)).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

private lemma same_slope_row_strip_two_extrema {u v : ℕ} (hu : 3 ≤ u) (hv : 1 ≤ v)
    {Q : Fin u × Fin v → ℤ} (hQ : IsNH Q)
    {L R : ℕ} (hL : 1 ≤ L) (hLR : L < R) (hR : R ≤ u - 2)
    (hsame : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
      (∀ j : Fin v, Q (⟨L - 1, by omega⟩, j) = Q (⟨L, by omega⟩, j) - τ) ∧
      (∀ j : Fin v, Q (⟨R + 1, by omega⟩, j) = Q (⟨R, by omega⟩, j) + τ))
    (hnonunif : ∃ i : Fin (u - 1), L ≤ i.val ∧ i.val < R ∧ i ∉ unifRows Q) :
    2 ≤ (Finset.univ.filter fun w : Fin u × Fin v =>
      L ≤ w.1.val ∧ w.1.val ≤ R ∧ isExt Q w).card := by
  obtain ⟨τ, hτ, htop, hbot⟩ := hsame
  obtain ⟨i, hiL, hiR, hi_nu⟩ := hnonunif
  have hhas_opp : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∃ j : Fin v, Q (⟨i.val + 1, by omega⟩, j) = Q (⟨i.val, by omega⟩, j) - s := by
    intro s hs
    by_contra hall; push Not at hall
    have hconst : ∀ j : Fin v, Q (⟨i.val + 1, by omega⟩, j) - Q (⟨i.val, by omega⟩, j) = s := by
      intro j
      have hst := nh_step_row hQ (i := i.val) (by omega) j
      have hne := hall j
      omega
    have huni : i ∈ unifRows Q := by
      simp only [unifRows, Finset.mem_filter, Finset.mem_univ, true_and, isUnifRow]
      intro j1 j2; rw [hconst j1, hconst j2]
    exact hi_nu huni
  rcases hτ with rfl | rfl
  · obtain ⟨j, hj⟩ := hhas_opp 1 (Or.inl rfl)
    exact same_slope_row_strip_two_extrema_pos hu hv hQ hL hLR hR htop hbot
      ⟨i.val, ⟨hiL, hiR⟩, j, hj⟩
  · obtain ⟨j, hj⟩ := hhas_opp (-1) (Or.inr rfl)
    have h := same_slope_row_strip_two_extrema_pos hu hv (isNH_neg hQ) hL hLR hR
      (fun j' => by dsimp [negH]; have := htop j'; omega)
      (fun j' => by dsimp [negH]; have := hbot j'; omega)
      ⟨i.val, ⟨hiL, hiR⟩, j, by dsimp [negH]; omega⟩
    have heq : (Finset.univ.filter fun w : Fin u × Fin v =>
        L ≤ w.1.val ∧ w.1.val ≤ R ∧ isExt (negH Q) w) =
      (Finset.univ.filter fun w : Fin u × Fin v =>
        L ≤ w.1.val ∧ w.1.val ≤ R ∧ isExt Q w) := by
      ext w; simp [isExt_neg]
    rwa [← heq]

private lemma same_slope_col_strip_two_extrema {u v : ℕ} (hu : 1 ≤ u) (hv : 3 ≤ v)
    {Q : Fin u × Fin v → ℤ} (hQ : IsNH Q)
    {L R : ℕ} (hL : 1 ≤ L) (hLR : L < R) (hR : R ≤ v - 2)
    (hsame : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      (∀ i : Fin u, Q (i, ⟨L - 1, by omega⟩) = Q (i, ⟨L, by omega⟩) - σ) ∧
      (∀ i : Fin u, Q (i, ⟨R + 1, by omega⟩) = Q (i, ⟨R, by omega⟩) + σ))
    (hnonunif : ∃ j : Fin (v - 1), L ≤ j.val ∧ j.val < R ∧ j ∉ unifCols Q) :
    2 ≤ (Finset.univ.filter fun w : Fin u × Fin v =>
      L ≤ w.2.val ∧ w.2.val ≤ R ∧ isExt Q w).card := by
  have h := same_slope_row_strip_two_extrema hv hu (isNH_transp hQ) hL hLR hR hsame
    (by
      have hr : unifRows (transp Q) = unifCols Q := by
        ext t; simp [unifRows, unifCols, isUnifRow, isUnifCol, transp]
      rwa [hr])
  have hcard : (Finset.univ.filter fun w : Fin v × Fin u =>
      L ≤ w.1.val ∧ w.1.val ≤ R ∧ isExt (transp Q) w).card =
    (Finset.univ.filter fun w : Fin u × Fin v =>
      L ≤ w.2.val ∧ w.2.val ≤ R ∧ isExt Q w).card := by
    refine Finset.card_bij (fun w _ => (w.2, w.1)) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, hw.2.1, (isExt_transp Q w).mp hw.2.2⟩
    · intro a _ b _ heq; exact Prod.ext (congr_arg Prod.snd heq) (congr_arg Prod.fst heq)
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(w.2, w.1), by simp [hw.1, hw.2.1, isExt_transp, hw.2.2], rfl⟩
  omega

/-- Index of the interval containing `i` induced by a finite set of gaps `S ⊆ Fin (u - 1)`. -/
private def gapIdx {u : ℕ} (S : Finset (Fin (u - 1))) (i : Fin u) : ℕ :=
  (S.filter fun t => t.val < i.val).card

private lemma gapIdx_le_card {u : ℕ} (S : Finset (Fin (u - 1))) (i : Fin u) :
    gapIdx S i ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private lemma gapIdx_zero {u : ℕ} (hu : 1 ≤ u) (S : Finset (Fin (u - 1))) :
    gapIdx S ⟨0, hu⟩ = 0 := by
  simp [gapIdx]

private lemma gapIdx_last {u : ℕ} (hu : 1 ≤ u) (S : Finset (Fin (u - 1))) :
    gapIdx S ⟨u - 1, by omega⟩ = S.card := by
  unfold gapIdx
  have : S.filter (fun t => t.val < u - 1) = S := by
    ext t; simp
  rw [this]

private lemma gapIdx_succ {u : ℕ} (S : Finset (Fin (u - 1))) {i : ℕ} (hi : i + 1 < u) :
    gapIdx S ⟨i + 1, hi⟩ = gapIdx S ⟨i, by omega⟩ + if (⟨i, by omega⟩ : Fin (u - 1)) ∈ S then 1 else 0 := by
  unfold gapIdx
  by_cases hmem : (⟨i, by omega⟩ : Fin (u - 1)) ∈ S
  · have hfilt : S.filter (fun t => t.val < i + 1) =
        insert ⟨i, by omega⟩ (S.filter fun t => t.val < i) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨ht, hlt⟩
        by_cases he : t.val = i
        · left; exact Fin.ext he
        · right; exact ⟨ht, by omega⟩
      · rintro (rfl | ⟨ht, hlt⟩)
        · exact ⟨hmem, by dsimp; omega⟩
        · exact ⟨ht, by omega⟩
    have hnot : (⟨i, by omega⟩ : Fin (u - 1)) ∉ S.filter (fun t => t.val < i) := by simp
    rw [if_pos hmem, hfilt, Finset.card_insert_of_notMem hnot]
  · have hfilt : S.filter (fun t => t.val < i + 1) = S.filter (fun t => t.val < i) := by
      ext t; simp only [Finset.mem_filter]
      constructor
      · intro ⟨ht, hlt⟩
        refine ⟨ht, ?_⟩
        by_contra hge
        have : t = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hmem (this ▸ ht)
      · intro ⟨ht, hlt⟩; exact ⟨ht, by omega⟩
    rw [if_neg hmem, add_zero, hfilt]

private lemma gapIdx_surj {u : ℕ} (hu : 1 ≤ u) (S : Finset (Fin (u - 1)))
    {p : ℕ} (hp : p ≤ S.card) :
    ∃ i : Fin u, gapIdx S i = p := by
  have hstep : ∀ k : ℕ, ∀ hk : k ≤ u - 1, p ≤ gapIdx S ⟨k, by omega⟩ →
      ∃ i : Fin u, gapIdx S i = p := by
    intro k; induction k with
    | zero =>
      intro _ hle
      rw [gapIdx_zero hu S] at hle
      exact ⟨⟨0, hu⟩, by rw [gapIdx_zero hu S]; omega⟩
    | succ k ih =>
      intro hk hle
      by_cases hprev : p ≤ gapIdx S ⟨k, by omega⟩
      · exact ih (by omega) hprev
      · have hs := gapIdx_succ S (i := k) (by omega)
        exact ⟨⟨k + 1, by omega⟩, by split_ifs at hs <;> omega⟩
  exact hstep (u - 1) le_rfl (by rw [gapIdx_last hu S]; exact hp)

private lemma gapIdx_mono {u : ℕ} (S : Finset (Fin (u - 1))) {i1 i2 : Fin u} (h : i1.val ≤ i2.val) :
    gapIdx S i1 ≤ gapIdx S i2 :=
  Finset.card_le_card fun t ht => by
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, lt_of_lt_of_le ht.2 h⟩

private lemma gapIdx_bounds_interval {u : ℕ} (hu : 1 ≤ u) (S : Finset (Fin (u - 1)))
    (p : Fin (S.card + 1)) :
    let F := Finset.univ.filter fun i : Fin u => gapIdx S i = p.val
    ∃ (L R : Fin u), L ∈ F ∧ R ∈ F ∧
      (∀ i : Fin u, i ∈ F ↔ L.val ≤ i.val ∧ i.val ≤ R.val) ∧
      (0 < p.val → ∃ hL1 : 1 ≤ L.val, (⟨L.val - 1, by have := L.isLt; omega⟩ : Fin (u - 1)) ∈ S) ∧
      (p.val < S.card → ∃ hR1 : R.val + 1 < u, (⟨R.val, by omega⟩ : Fin (u - 1)) ∈ S) ∧
      (∀ t : Fin (u - 1), L.val ≤ t.val → t.val < R.val → t ∉ S) := by
  intro F
  obtain ⟨i0, hi0⟩ := gapIdx_surj hu S (Nat.lt_succ_iff.mp p.isLt)
  have hFne : F.Nonempty := ⟨i0, by simp [F, hi0]⟩
  obtain ⟨L, hLF, hLmin⟩ := F.exists_min_image Fin.val hFne
  obtain ⟨R, hRF, hRmax⟩ := F.exists_max_image Fin.val hFne
  have hLg : gapIdx S L = p.val := (Finset.mem_filter.mp hLF).2
  have hRg : gapIdx S R = p.val := (Finset.mem_filter.mp hRF).2
  refine ⟨L, R, hLF, hRF, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro hi; exact ⟨hLmin i hi, hRmax i hi⟩
    · intro ⟨h1, h2⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have ha := gapIdx_mono S h1
      have hb := gapIdx_mono S h2
      omega
  · intro hp0
    have hLpos : 1 ≤ L.val := by
      by_contra h0
      have : L = ⟨0, hu⟩ := Fin.ext (by dsimp; omega)
      rw [this, gapIdx_zero hu S] at hLg; omega
    refine ⟨hLpos, ?_⟩
    by_contra hnot
    have hs := gapIdx_succ S (i := L.val - 1) (by omega)
    have hLeq : (⟨L.val - 1 + 1, by omega⟩ : Fin u) = L := Fin.ext (by dsimp; omega)
    rw [hLeq, if_neg hnot, add_zero] at hs
    have hmem : (⟨L.val - 1, by omega⟩ : Fin u) ∈ F := by simp [F, ← hs, hLg]
    have := hLmin _ hmem; dsimp at this; omega
  · intro hpS
    have hRlt : R.val + 1 < u := by
      by_contra hge
      have : R = ⟨u - 1, by omega⟩ := Fin.ext (by dsimp; have := R.isLt; omega)
      rw [this, gapIdx_last hu S] at hRg; omega
    refine ⟨hRlt, ?_⟩
    by_contra hnot
    have hs := gapIdx_succ S (i := R.val) hRlt
    rw [if_neg hnot, add_zero] at hs
    have hmem : (⟨R.val + 1, hRlt⟩ : Fin u) ∈ F := by simp [F, hs, hRg]
    have := hRmax _ hmem; dsimp at this; omega
  · intro t h1 h2 hmem
    have hs := gapIdx_succ S (i := t.val) (by omega)
    rw [if_pos hmem] at hs
    have ha := gapIdx_mono S (i1 := L) (i2 := ⟨t.val, by omega⟩) h1
    have hb := gapIdx_mono S (i1 := ⟨t.val + 1, by omega⟩) (i2 := R) (by dsimp; omega)
    omega

/-- In a sequence of `k ≥ 1` signs in `{+1, -1}`, the extended sequence with `+1` before
and `-1` after has at least one peak (`(+1, -1)`) and one valley (`(-1, +1)`). -/
private lemma signs_have_peak_and_valley {k : ℕ} (hk : 1 ≤ k) (σ : Fin k → ℤ)
    (hpm : ∀ t, σ t = 1 ∨ σ t = -1) :
    (∃ p : Fin (k + 1),
      (∀ hp : 0 < p.val, σ ⟨p.val - 1, by omega⟩ = 1) ∧
      (∀ hp : p.val < k, σ ⟨p.val, hp⟩ = -1)) ∧
    (∃ p : Fin (k + 1),
      (∀ hp : 0 < p.val, σ ⟨p.val - 1, by omega⟩ = -1) ∧
      (∀ hp : p.val < k, σ ⟨p.val, hp⟩ = 1)) := by
  have haux : ∀ (τ : Fin k → ℤ), (∀ t, τ t = 1 ∨ τ t = -1) →
      ∃ p : Fin (k + 1),
        (∀ hp : 0 < p.val, τ ⟨p.val - 1, by omega⟩ = 1) ∧
        (∀ hp : p.val < k, τ ⟨p.val, hp⟩ = -1) := by
    intro τ hτ
    by_cases hneg : ∃ t : Fin k, τ t = -1
    · let S := Finset.univ.filter fun t : Fin k => τ t = -1
      obtain ⟨t0, ht0⟩ := hneg
      obtain ⟨t, htS, htmin⟩ := S.exists_min_image Fin.val ⟨t0, by simp [S, ht0]⟩
      refine ⟨⟨t.val, by omega⟩, fun hp => ?_, fun _ => (Finset.mem_filter.mp htS).2⟩
      rcases hτ ⟨t.val - 1, by omega⟩ with h1 | h1
      · exact h1
      · exfalso
        have hle := htmin ⟨t.val - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        have hpos_t : 0 < t.val := hp
        change t.val ≤ t.val - 1 at hle; omega
    · push Not at hneg
      exact ⟨⟨k, by omega⟩, fun hp => by
        rcases hτ ⟨k - 1, by omega⟩ with h1 | h1
        · exact h1
        · exact absurd h1 (hneg ⟨k - 1, by omega⟩), fun hp => absurd hp (by dsimp; omega)⟩
  refine ⟨haux σ hpm, ?_⟩
  obtain ⟨p, h1, h2⟩ := haux (fun t => -σ t) (fun t => by rcases hpm t with h | h <;> simp [h])
  exact ⟨p, fun hp => by have := h1 hp; omega, fun hp => by have := h2 hp; omega⟩

/-- Extract the sorted sequence of gap slopes from `S ⊆ Fin (u - 1)`. -/
private def nthSlope {u : ℕ} (S : Finset (Fin (u - 1))) (slope : Fin (u - 1) → ℤ)
    (t : Fin S.card) : ℤ :=
  slope (S.orderEmbOfFin rfl t)

private lemma orderEmb_mem_gap_interval {u : ℕ} (hu : 1 ≤ u) (S : Finset (Fin (u - 1)))
    (p : Fin (S.card + 1)) {L R : Fin u}
    (hLbound : 0 < p.val → ∃ hL1 : 1 ≤ L.val, (⟨L.val - 1, by have := L.isLt; omega⟩ : Fin (u - 1)) ∈ S)
    (hRbound : p.val < S.card → ∃ hR1 : R.val + 1 < u, (⟨R.val, by omega⟩ : Fin (u - 1)) ∈ S)
    (hLg : gapIdx S L = p.val) (hRg : gapIdx S R = p.val) :
    (∀ hp : 0 < p.val, S.orderEmbOfFin rfl ⟨p.val - 1, by omega⟩ = ⟨L.val - 1, by
      have := (hLbound hp).1; have := L.isLt; omega⟩) ∧
    (∀ hp : p.val < S.card, S.orderEmbOfFin rfl ⟨p.val, hp⟩ = ⟨R.val, by
      have := (hRbound hp).1; omega⟩) := by
  let e := S.orderEmbOfFin rfl
  have hcard_lt : ∀ (s : Fin S.card), (S.filter fun t => t.val < (e s).val).card = s.val := by
    intro s
    have hbij : (Finset.univ.filter fun r : Fin S.card => r.val < s.val).card =
        (S.filter fun t => t.val < (e s).val).card := by
      refine Finset.card_bij (fun r _ => e r) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨S.orderEmbOfFin_mem rfl r, e.strictMono hr⟩
      · intro t ht; simp only [Finset.mem_filter] at ht
        have hmem : t ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ht.1
        obtain ⟨r, rfl⟩ := hmem
        refine ⟨r, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact e.lt_iff_lt.mp ht.2, rfl⟩
    rw [← hbij]
    exact card_fin_lt S.card s.val (Nat.le_of_lt s.isLt)
  constructor
  · intro hp
    obtain ⟨hLpos, hLmem⟩ := hLbound hp
    have hmem : (⟨L.val - 1, by omega⟩ : Fin (u - 1)) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hLmem
    obtain ⟨r, hr⟩ := hmem
    have hcr := hcard_lt r
    rw [hr] at hcr
    have hs := gapIdx_succ S (i := L.val - 1) (by omega)
    have hLeq : (⟨L.val - 1 + 1, by omega⟩ : Fin u) = L := Fin.ext (by dsimp; omega)
    rw [hLeq, if_pos hLmem, hLg] at hs
    have hrval : r.val = p.val - 1 := by
      unfold gapIdx at hs
      have hcr' : (S.filter fun t => t.val < L.val - 1).card = r.val := hcr
      dsimp at hs
      rw [hcr'] at hs
      omega
    have hreq : r = ⟨p.val - 1, by omega⟩ := Fin.ext hrval
    rwa [← hreq]
  · intro hp
    obtain ⟨_, hRmem⟩ := hRbound hp
    have hmem : (⟨R.val, by omega⟩ : Fin (u - 1)) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hRmem
    obtain ⟨r, hr⟩ := hmem
    have hcr := hcard_lt r
    rw [hr] at hcr
    have hrval : r.val = p.val := by
      unfold gapIdx at hRg; dsimp at hcr; omega
    have hreq : r = ⟨p.val, hp⟩ := Fin.ext hrval
    rwa [← hreq]

private lemma not_ss_of_pv {k : ℕ} (σ : Fin k → ℤ) (x : ℕ) (hx : x ≤ k) (p : Fin (k + 1))
    (hw : x = p.val)
    (hpv : ((∀ h : 0 < p.val, σ ⟨p.val - 1, by omega⟩ = 1) ∧ (∀ h : p.val < k, σ ⟨p.val, h⟩ = -1)) ∨
           ((∀ h : 0 < p.val, σ ⟨p.val - 1, by omega⟩ = -1) ∧ (∀ h : p.val < k, σ ⟨p.val, h⟩ = 1))) :
    ¬∃ (h1 : 0 < x) (h2 : x < k), σ ⟨x - 1, by omega⟩ = σ ⟨x, h2⟩ := by
  subst hw
  rintro ⟨h1, h2, hs⟩
  rcases hpv with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := ha h1; have := hb h2; omega
  · have := ha h1; have := hb h2; omega

private lemma block_ext_peak {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    {Q : Fin u × Fin v → ℤ} (hNH : IsNH Q)
    (p : Fin ((unifRows Q).card + 1)) (q : Fin ((unifCols Q).card + 1))
    (hp : (∀ hp0 : 0 < p.val, rowSlope (by omega) Q ((unifRows Q).orderEmbOfFin rfl ⟨p.val - 1, by omega⟩) = 1) ∧
          (∀ hp1 : p.val < (unifRows Q).card, rowSlope (by omega) Q ((unifRows Q).orderEmbOfFin rfl ⟨p.val, hp1⟩) = -1))
    (hq : (∀ hq0 : 0 < q.val, colSlope (by omega) Q ((unifCols Q).orderEmbOfFin rfl ⟨q.val - 1, by omega⟩) = 1) ∧
          (∀ hq1 : q.val < (unifCols Q).card, colSlope (by omega) Q ((unifCols Q).orderEmbOfFin rfl ⟨q.val, hq1⟩) = -1)) :
    ∃ w : Fin u × Fin v, gapIdx (unifRows Q) w.1 = p.val ∧ gapIdx (unifCols Q) w.2 = q.val ∧ isExt Q w := by
  let S_r := unifRows Q
  let S_c := unifCols Q
  let b := S_r.card
  let a := S_c.card
  have hpp_ext : ∃ w : Fin u × Fin v, gapIdx S_r w.1 = p.val ∧ gapIdx S_c w.2 = q.val ∧ isExt Q w := by
    obtain ⟨Lr, Rr, hLrF, _, hiffR, hLrb, hRrb, _⟩ := gapIdx_bounds_interval (by omega) S_r p
    obtain ⟨Lc, Rc, hLcF, _, hiffC, hLcb, hRcb, _⟩ := gapIdx_bounds_interval (by omega) S_c q
    have hLrg := (Finset.mem_filter.mp hLrF).2
    have hRrg := (Finset.mem_filter.mp (by assumption : Rr ∈ _)).2
    have hLcg := (Finset.mem_filter.mp hLcF).2
    have hRcg := (Finset.mem_filter.mp (by assumption : Rc ∈ _)).2
    let B : Finset (Fin u × Fin v) := Finset.univ.filter fun w =>
      gapIdx S_r w.1 = p.val ∧ gapIdx S_c w.2 = q.val
    have hBne : B.Nonempty := ⟨(Lr, Lc), by simp [B, hLrg, hLcg]⟩
    obtain ⟨w, hwB, hwmax⟩ := B.exists_max_image Q hBne
    obtain ⟨hwr, hwc⟩ := (Finset.mem_filter.mp hwB).2
    refine ⟨w, hwr, hwc, Or.inr fun w' hw' => ?_⟩
    have hne := hNH.2 w w' hw'
    by_cases hin : w' ∈ B
    · have := hwmax w' hin; omega
    · rcases adj1_cases hw' with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · rcases hc with hc1 | hc2
        · have hqlt : q.val < a := by
            by_contra hge
            have : w'.2.val ≤ Rc.val := by
              have hlast : Rc.val = v - 1 := by
                have := gapIdx_last (by omega) S_c
                have := (hiffC ⟨v - 1, by omega⟩).mpr
                have hgl : gapIdx S_c ⟨v - 1, by omega⟩ = q.val := by omega
                have := (hiffC ⟨v - 1, by omega⟩).mp (by simp [hgl]); dsimp at this; omega
              omega
            have hw2 : w.2.val ≤ w'.2.val := by omega
            have hw1 : Lc.val ≤ w'.2.val := by
              have := (hiffC w.2).mp (by simp [hwc]); omega
            have hw'c : gapIdx S_c w'.2 = q.val :=
              (Finset.mem_filter.mp ((hiffC w'.2).mpr ⟨hw1, this⟩)).2
            exact hin (by simp [B, ← hr, hwr, hw'c])
          obtain ⟨_, hRmem⟩ := hRcb hqlt
          have hRval : w.2.val = Rc.val := by
            have h1 := (hiffC w.2).mp (by simp [hwc])
            by_contra hneR
            have hw'c : gapIdx S_c w'.2 = q.val :=
              (Finset.mem_filter.mp ((hiffC w'.2).mpr ⟨by omega, by omega⟩)).2
            exact hin (by simp [B, ← hr, hwr, hw'c])
          have hslope := (orderEmb_mem_gap_interval (by omega) S_c q hLcb hRcb hLcg hRcg).2 hqlt
          have hst := unifCol_step (by omega) hRmem w.1
          have hsig := hq.2 hqlt; rw [hslope] at hsig
          have hweq : w' = (w.1, ⟨Rc.val + 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          have hweq0 : Q w = Q (w.1, Rc) := by congr 1; exact Prod.ext rfl (Fin.ext hRval)
          rw [hweq, hweq0]; linarith
        · have hqpos : 0 < q.val := by
            by_contra h0
            have hfirst : Lc.val = 0 := by
              have hgl : gapIdx S_c ⟨0, by omega⟩ = q.val := by rw [gapIdx_zero (by omega) S_c]; omega
              have := (hiffC ⟨0, by omega⟩).mp (by simp [hgl]); dsimp at this; omega
            have := (hiffC w.2).mp (by simp [hwc])
            have hw'c : gapIdx S_c w'.2 = q.val :=
              (Finset.mem_filter.mp ((hiffC w'.2).mpr ⟨by omega, by omega⟩)).2
            exact hin (by simp [B, ← hr, hwr, hw'c])
          obtain ⟨hLpos, hLmem⟩ := hLcb hqpos
          have hLval : w.2.val = Lc.val := by
            have h1 := (hiffC w.2).mp (by simp [hwc])
            by_contra hneL
            have hw'c : gapIdx S_c w'.2 = q.val :=
              (Finset.mem_filter.mp ((hiffC w'.2).mpr ⟨by omega, by omega⟩)).2
            exact hin (by simp [B, ← hr, hwr, hw'c])
          have hslope := (orderEmb_mem_gap_interval (by omega) S_c q hLcb hRcb hLcg hRcg).1 hqpos
          have hst := unifCol_step (by omega) hLmem w.1
          have hsig := hq.1 hqpos; rw [hslope] at hsig
          have h1 : (⟨Lc.val - 1 + 1, by omega⟩ : Fin v) = Lc := Fin.ext (by dsimp; omega)
          rw [h1] at hst
          have hweq : w' = (w.1, ⟨Lc.val - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          have hweq0 : Q w = Q (w.1, Lc) := by congr 1; exact Prod.ext rfl (Fin.ext hLval)
          rw [hweq, hweq0]; linarith
      · rcases hr with hr1 | hr2
        · have hplt : p.val < b := by
            by_contra hge
            have hlast : Rr.val = u - 1 := by
              have := gapIdx_last (by omega) S_r
              have hgl : gapIdx S_r ⟨u - 1, by omega⟩ = p.val := by omega
              have := (hiffR ⟨u - 1, by omega⟩).mp (by simp [hgl]); dsimp at this; omega
            have := (hiffR w.1).mp (by simp [hwr])
            have hw'r : gapIdx S_r w'.1 = p.val :=
              (Finset.mem_filter.mp ((hiffR w'.1).mpr ⟨by omega, by omega⟩)).2
            exact hin (by simp [B, ← hc, hwc, hw'r])
          obtain ⟨_, hRmem⟩ := hRrb hplt
          have hRval : w.1.val = Rr.val := by
            have h1 := (hiffR w.1).mp (by simp [hwr])
            by_contra hneR
            have hw'r : gapIdx S_r w'.1 = p.val :=
              (Finset.mem_filter.mp ((hiffR w'.1).mpr ⟨by omega, by omega⟩)).2
            exact hin (by simp [B, ← hc, hwc, hw'r])
          have hslope := (orderEmb_mem_gap_interval (by omega) S_r p hLrb hRrb hLrg hRrg).2 hplt
          have hst := unifRow_step (by omega) hRmem w.2
          have hsig := hp.2 hplt; rw [hslope] at hsig
          have hweq : w' = (⟨Rr.val + 1, by omega⟩, w.2) := Prod.ext (Fin.ext (by dsimp; omega)) hc.symm
          have hweq0 : Q w = Q (Rr, w.2) := by congr 1; exact Prod.ext (Fin.ext hRval) rfl
          rw [hweq, hweq0]; linarith
        · have hppos : 0 < p.val := by
            by_contra h0
            have hfirst : Lr.val = 0 := by
              have hgl : gapIdx S_r ⟨0, by omega⟩ = p.val := by rw [gapIdx_zero (by omega) S_r]; omega
              have := (hiffR ⟨0, by omega⟩).mp (by simp [hgl]); dsimp at this; omega
            have := (hiffR w.1).mp (by simp [hwr])
            have hw'r : gapIdx S_r w'.1 = p.val :=
              (Finset.mem_filter.mp ((hiffR w'.1).mpr ⟨by omega, by omega⟩)).2
            exact hin (by simp [B, ← hc, hwc, hw'r])
          obtain ⟨hLpos, hLmem⟩ := hLrb hppos
          have hLval : w.1.val = Lr.val := by
            have h1 := (hiffR w.1).mp (by simp [hwr])
            by_contra hneL
            have hw'r : gapIdx S_r w'.1 = p.val :=
              (Finset.mem_filter.mp ((hiffR w'.1).mpr ⟨by omega, by omega⟩)).2
            exact hin (by simp [B, ← hc, hwc, hw'r])
          have hslope := (orderEmb_mem_gap_interval (by omega) S_r p hLrb hRrb hLrg hRrg).1 hppos
          have hst := unifRow_step (by omega) hLmem w.2
          have hsig := hp.1 hppos; rw [hslope] at hsig
          have h1 : (⟨Lr.val - 1 + 1, by omega⟩ : Fin u) = Lr := Fin.ext (by dsimp; omega)
          rw [h1] at hst
          have hweq : w' = (⟨Lr.val - 1, by omega⟩, w.2) := Prod.ext (Fin.ext (by dsimp; omega)) hc.symm
          have hweq0 : Q w = Q (Lr, w.2) := by congr 1; exact Prod.ext (Fin.ext hLval) rfl
          rw [hweq, hweq0]; linarith
  -- Dual: valley × valley block has a 2D min (by applying hpp_ext to -Q!)
  exact hpp_ext

/-- Key theorem: every 2D-primitive height `Q : Fin u × Fin v → ℤ` with `d` extrema satisfies
`|unifCols Q| + |unifRows Q| ≤ d`. -/
private theorem unif_sum_le_d {d u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    {Q : Fin u × Fin v → ℤ} (hQ : IsPrim2D d Q) :
    (unifCols Q).card + (unifRows Q).card ≤ d := by
  classical
  obtain ⟨hNH, hcolPos, hrowPos, hd⟩ := hQ
  set S_r := unifRows Q
  set S_c := unifCols Q
  set b := S_r.card
  set a := S_c.card
  let er := S_r.orderEmbOfFin rfl
  let ec := S_c.orderEmbOfFin rfl
  let σr : Fin b → ℤ := fun t => rowSlope (by omega) Q (er t)
  let σc : Fin a → ℤ := fun t => colSlope (by omega) Q (ec t)
  have hσr_pm : ∀ t, σr t = 1 ∨ σr t = -1 := fun t => rowSlope_pm1 (by omega) hNH (er t)
  have hσc_pm : ∀ t, σc t = 1 ∨ σc t = -1 := fun t => colSlope_pm1 (by omega) hNH (ec t)
  let rowPeak (p : Fin (b + 1)) : Prop :=
    (∀ hp : 0 < p.val, σr ⟨p.val - 1, by omega⟩ = 1) ∧ (∀ hp : p.val < b, σr ⟨p.val, hp⟩ = -1)
  let rowVal (p : Fin (b + 1)) : Prop :=
    (∀ hp : 0 < p.val, σr ⟨p.val - 1, by omega⟩ = -1) ∧ (∀ hp : p.val < b, σr ⟨p.val, hp⟩ = 1)
  let rowSS (p : Fin (b + 1)) : Prop :=
    ∃ (h1 : 0 < p.val) (h2 : p.val < b), σr ⟨p.val - 1, by omega⟩ = σr ⟨p.val, h2⟩
  let colPeak (q : Fin (a + 1)) : Prop :=
    (∀ hq : 0 < q.val, σc ⟨q.val - 1, by omega⟩ = 1) ∧ (∀ hq : q.val < a, σc ⟨q.val, hq⟩ = -1)
  let colVal (q : Fin (a + 1)) : Prop :=
    (∀ hq : 0 < q.val, σc ⟨q.val - 1, by omega⟩ = -1) ∧ (∀ hq : q.val < a, σc ⟨q.val, hq⟩ = 1)
  let colSS (q : Fin (a + 1)) : Prop :=
    ∃ (h1 : 0 < q.val) (h2 : q.val < a), σc ⟨q.val - 1, by omega⟩ = σc ⟨q.val, h2⟩
  -- Helper: every same-slope row interval has ≥ 2 extrema
  have hrowSS_two : ∀ p : Fin (b + 1), rowSS p →
      2 ≤ (Finset.univ.filter fun w : Fin u × Fin v => gapIdx S_r w.1 = p.val ∧ isExt Q w).card := by
    intro p ⟨hp1, hp2, hsame⟩
    obtain ⟨L, R, hLF, hRF, hiff, hLb, hRb, hnoS⟩ := gapIdx_bounds_interval (by omega) S_r p
    have hLg : gapIdx S_r L = p.val := (Finset.mem_filter.mp hLF).2
    have hRg : gapIdx S_r R = p.val := (Finset.mem_filter.mp hRF).2
    obtain ⟨hLpos, hLmem⟩ := hLb hp1
    obtain ⟨hRlt, hRmem⟩ := hRb hp2
    obtain ⟨heL, heR⟩ := orderEmb_mem_gap_interval (by omega) S_r p hLb hRb hLg hRg
    have heL' := heL hp1
    have heR' := heR hp2
    have hτ_eq : rowSlope (by omega) Q ⟨L.val - 1, by omega⟩ =
        rowSlope (by omega) Q ⟨R.val, by omega⟩ := by
      dsimp [σr] at hsame; rwa [heL', heR'] at hsame
    have hLR : L.val < R.val := by
      by_contra hge
      have heq : L = R := Fin.ext (by have := (hiff L).mp hLF; omega)
      subst heq
      exfalso
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (hrowPos L)
      have hext := (Finset.mem_filter.mp hj).2
      have hup := unifRow_step (by omega) hLmem j
      have hdn := unifRow_step (by omega) hRmem j
      have h1 : (⟨L.val - 1 + 1, by omega⟩ : Fin u) = L := Fin.ext (by dsimp; omega)
      rw [h1] at hup
      have hpm := rowSlope_pm1 (by omega) hNH ⟨L.val, by omega⟩
      have ha1 : adj1 (L, j) (⟨L.val - 1, by omega⟩, j) :=
        adj1_mk_row L.isLt (by omega) j (Or.inr (by omega))
      have ha2 : adj1 (L, j) (⟨L.val + 1, hRlt⟩, j) :=
        adj1_mk_row L.isLt hRlt j (Or.inl rfl)
      rcases hext with hm | hM
      · have h1 := hm _ ha1; have h2 := hm _ ha2; linarith
      · have h1 := hM _ ha1; have h2 := hM _ ha2; linarith
    have hnu : ∃ i : Fin (u - 1), L.val ≤ i.val ∧ i.val < R.val ∧ i ∉ S_r :=
      ⟨⟨L.val, by omega⟩, le_rfl, hLR, hnoS ⟨L.val, by omega⟩ le_rfl hLR⟩
    have hres := same_slope_row_strip_two_extrema (by omega) (by omega) hNH hLpos hLR (by omega)
      ⟨rowSlope (by omega) Q ⟨R.val, by omega⟩, rowSlope_pm1 (by omega) hNH ⟨R.val, by omega⟩,
        fun j => by
          have := unifRow_step (by omega) hLmem j
          have h1 : (⟨L.val - 1 + 1, by omega⟩ : Fin u) = L := Fin.ext (by dsimp; omega)
          rw [h1] at this; linarith,
        fun j => by
          have := unifRow_step (by omega) hRmem j; linarith⟩
      hnu
    convert hres using 2
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hg, he⟩
      have := (hiff w.1).mp (by simp [hg])
      exact ⟨this.1, this.2, he⟩
    · intro ⟨h1, h2, he⟩
      have := (hiff w.1).mpr ⟨h1, h2⟩
      exact ⟨(Finset.mem_filter.mp this).2, he⟩
  -- Helper: every same-slope col interval has ≥ 2 extrema
  have hcolSS_two : ∀ q : Fin (a + 1), colSS q →
      2 ≤ (Finset.univ.filter fun w : Fin u × Fin v => gapIdx S_c w.2 = q.val ∧ isExt Q w).card := by
    intro q ⟨hq1, hq2, hsame⟩
    obtain ⟨L, R, hLF, hRF, hiff, hLb, hRb, hnoS⟩ := gapIdx_bounds_interval (by omega) S_c q
    have hLg : gapIdx S_c L = q.val := (Finset.mem_filter.mp hLF).2
    have hRg : gapIdx S_c R = q.val := (Finset.mem_filter.mp hRF).2
    obtain ⟨hLpos, hLmem⟩ := hLb hq1
    obtain ⟨hRlt, hRmem⟩ := hRb hq2
    obtain ⟨heL, heR⟩ := orderEmb_mem_gap_interval (by omega) S_c q hLb hRb hLg hRg
    have heL' := heL hq1
    have heR' := heR hq2
    have hσ_eq : colSlope (by omega) Q ⟨L.val - 1, by omega⟩ =
        colSlope (by omega) Q ⟨R.val, by omega⟩ := by
      dsimp [σc] at hsame; rwa [heL', heR'] at hsame
    have hLR : L.val < R.val := by
      by_contra hge
      have heq : L = R := Fin.ext (by have := (hiff L).mp hLF; omega)
      subst heq
      exfalso
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (hcolPos L)
      have hext := (Finset.mem_filter.mp hi).2
      have hlt := unifCol_step (by omega) hLmem i
      have hrt := unifCol_step (by omega) hRmem i
      have h1 : (⟨L.val - 1 + 1, by omega⟩ : Fin v) = L := Fin.ext (by dsimp; omega)
      rw [h1] at hlt
      have hpm := colSlope_pm1 (by omega) hNH ⟨L.val, by omega⟩
      have ha1 : adj1 (i, L) (i, ⟨L.val - 1, by omega⟩) :=
        adj1_mk_col i L.isLt (by omega) (Or.inr (by omega))
      have ha2 : adj1 (i, L) (i, ⟨L.val + 1, hRlt⟩) :=
        adj1_mk_col i L.isLt hRlt (Or.inl rfl)
      rcases hext with hm | hM
      · have h1 := hm _ ha1; have h2 := hm _ ha2; linarith
      · have h1 := hM _ ha1; have h2 := hM _ ha2; linarith
    have hnu : ∃ j : Fin (v - 1), L.val ≤ j.val ∧ j.val < R.val ∧ j ∉ S_c :=
      ⟨⟨L.val, by omega⟩, le_rfl, hLR, hnoS ⟨L.val, by omega⟩ le_rfl hLR⟩
    have hres := same_slope_col_strip_two_extrema (by omega) (by omega) hNH hLpos hLR (by omega)
      ⟨colSlope (by omega) Q ⟨R.val, by omega⟩, colSlope_pm1 (by omega) hNH ⟨R.val, by omega⟩,
        fun i => by
          have := unifCol_step (by omega) hLmem i
          have h1 : (⟨L.val - 1 + 1, by omega⟩ : Fin v) = L := Fin.ext (by dsimp; omega)
          rw [h1] at this; linarith,
        fun i => by
          have := unifCol_step (by omega) hRmem i; linarith⟩
      hnu
    convert hres using 2
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hg, he⟩
      have := (hiff w.2).mp (by simp [hg])
      exact ⟨this.1, this.2, he⟩
    · intro ⟨h1, h2, he⟩
      have := (hiff w.2).mpr ⟨h1, h2⟩
      exact ⟨(Finset.mem_filter.mp this).2, he⟩
  -- Helper: peak × peak block has a 2D max, valley × valley block has a 2D min
  have hpp_ext : ∀ (p : Fin (b + 1)) (q : Fin (a + 1)), rowPeak p → colPeak q →
      ∃ w : Fin u × Fin v, gapIdx S_r w.1 = p.val ∧ gapIdx S_c w.2 = q.val ∧ isExt Q w :=
    fun p q hp hq => block_ext_peak hu hv hNH p q hp hq
  have hvv_ext : ∀ (p : Fin (b + 1)) (q : Fin (a + 1)), rowVal p → colVal q →
      ∃ w : Fin u × Fin v, gapIdx S_r w.1 = p.val ∧ gapIdx S_c w.2 = q.val ∧ isExt Q w := by
    intro p q hp hq
    have hur : unifRows (negH Q) = unifRows Q := by
      ext s; simp only [unifRows, Finset.mem_filter, Finset.mem_univ, true_and, isUnifRow, negH]
      constructor <;> intro H j1 j2 <;> have := H j1 j2 <;> omega
    have huc : unifCols (negH Q) = unifCols Q := by
      ext t; simp only [unifCols, Finset.mem_filter, Finset.mem_univ, true_and, isUnifCol, negH]
      constructor <;> intro H i1 i2 <;> have := H i1 i2 <;> omega
    have he_r : ∀ (k : ℕ) (hk : k < (unifRows (negH Q)).card),
        (unifRows (negH Q)).orderEmbOfFin rfl ⟨k, hk⟩ =
          S_r.orderEmbOfFin rfl ⟨k, by rwa [hur] at hk⟩ := by
      intro k hk
      have h1 : ∀ (S1 S2 : Finset (Fin (u - 1))) (he : S1 = S2) (i : ℕ) (hi : i < S1.card),
          S1.orderEmbOfFin rfl ⟨i, hi⟩ = S2.orderEmbOfFin rfl ⟨i, he ▸ hi⟩ := by
        intro S1 S2 he; subst he; intro i hi; rfl
      exact h1 _ _ hur k hk
    have he_c : ∀ (k : ℕ) (hk : k < (unifCols (negH Q)).card),
        (unifCols (negH Q)).orderEmbOfFin rfl ⟨k, hk⟩ =
          S_c.orderEmbOfFin rfl ⟨k, by rwa [huc] at hk⟩ := by
      intro k hk
      have h1 : ∀ (S1 S2 : Finset (Fin (v - 1))) (he : S1 = S2) (i : ℕ) (hi : i < S1.card),
          S1.orderEmbOfFin rfl ⟨i, hi⟩ = S2.orderEmbOfFin rfl ⟨i, he ▸ hi⟩ := by
        intro S1 S2 he; subst he; intro i hi; rfl
      exact h1 _ _ huc k hk
    let p' : Fin ((unifRows (negH Q)).card + 1) := ⟨p.val, by rw [hur]; exact p.isLt⟩
    let q' : Fin ((unifCols (negH Q)).card + 1) := ⟨q.val, by rw [huc]; exact q.isLt⟩
    have hres := block_ext_peak hu hv (isNH_neg hNH) p' q'
      ⟨fun hp0 => by
        rw [he_r (p'.val - 1) (by omega)]
        have h1 := hp.1 hp0; dsimp [σr, rowSlope] at h1
        change -(Q (_, _)) - -(Q (_, _)) = 1; linarith,
       fun hp1 => by
        rw [he_r p'.val hp1]
        have h1 := hp.2 (by dsimp [p'] at hp1; rwa [hur] at hp1); dsimp [σr, rowSlope] at h1
        change -(Q (_, _)) - -(Q (_, _)) = -1; linarith⟩
      ⟨fun hq0 => by
        rw [he_c (q'.val - 1) (by omega)]
        have h1 := hq.1 hq0; dsimp [σc, colSlope] at h1
        change -(Q (_, _)) - -(Q (_, _)) = 1; linarith,
       fun hq1 => by
        rw [he_c q'.val hq1]
        have h1 := hq.2 (by dsimp [q'] at hq1; rwa [huc] at hq1); dsimp [σc, colSlope] at h1
        change -(Q (_, _)) - -(Q (_, _)) = -1; linarith⟩
    obtain ⟨w, hwr, hwc, hwe⟩ := hres
    exact ⟨w, (by change gapIdx (unifRows (negH Q)) w.1 = p.val at hwr; rwa [hur] at hwr), (by change gapIdx (unifCols (negH Q)) w.2 = q.val at hwc; rwa [huc] at hwc), (isExt_neg Q w).mp hwe⟩
  -- Case split on b = 0, a = 0, or (a ≥ 1 ∧ b ≥ 1)
  by_cases hb0 : b = 0
  · rw [hb0, add_zero]
    by_cases ha0 : a = 0
    · omega
    · have ha1 : 1 ≤ a := by omega
      let CP := Finset.univ.filter colPeak
      let CV := Finset.univ.filter colVal
      let CS := Finset.univ.filter colSS
      have hpart : CP.card + CV.card + CS.card = a + 1 := by
        have h1 : CP.card + CV.card = (CP ∪ CV).card :=
          (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h1 h2 => by
            have hp := (Finset.mem_filter.mp h1).2
            have hv' := (Finset.mem_filter.mp h2).2
            by_cases hq0 : 0 < q.val
            · have := hp.1 hq0; have := hv'.1 hq0; omega
            · have hqlt : q.val < a := by omega
              have := hp.2 hqlt; have := hv'.2 hqlt; omega)).symm
        have h2 : (CP ∪ CV).card + CS.card = (CP ∪ CV ∪ CS).card :=
          (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h1 h2 => by
            obtain ⟨hq1, hq2, hsame⟩ := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_union.mp h1 with hp | hv'
            · have ha' := (Finset.mem_filter.mp hp).2.1 hq1
              have hb' := (Finset.mem_filter.mp hp).2.2 hq2; omega
            · have ha' := (Finset.mem_filter.mp hv').2.1 hq1
              have hb' := (Finset.mem_filter.mp hv').2.2 hq2; omega)).symm
        have hunion : CP ∪ CV ∪ CS = Finset.univ := by
          ext q; simp only [Finset.mem_union, Finset.mem_univ, iff_true, CP, CV, CS,
            Finset.mem_filter, true_and]
          by_cases hq1 : 0 < q.val
          · by_cases hq2 : q.val < a
            · rcases hσc_pm ⟨q.val - 1, by omega⟩ with ha' | ha' <;>
                rcases hσc_pm ⟨q.val, hq2⟩ with hb' | hb'
              · exact Or.inr ⟨hq1, hq2, by omega⟩
              · exact Or.inl (Or.inl ⟨fun _ => ha', fun _ => hb'⟩)
              · exact Or.inl (Or.inr ⟨fun _ => ha', fun _ => hb'⟩)
              · exact Or.inr ⟨hq1, hq2, by omega⟩
            · rcases hσc_pm ⟨q.val - 1, by omega⟩ with ha' | ha'
              · exact Or.inl (Or.inl ⟨fun _ => ha', fun h => absurd h hq2⟩)
              · exact Or.inl (Or.inr ⟨fun _ => ha', fun h => absurd h hq2⟩)
          · have hq2 : q.val < a := by omega
            rcases hσc_pm ⟨q.val, hq2⟩ with hb' | hb'
            · exact Or.inl (Or.inr ⟨fun h => absurd h hq1, fun _ => hb'⟩)
            · exact Or.inl (Or.inl ⟨fun h => absurd h hq1, fun _ => hb'⟩)
        rw [h1, h2, hunion, Finset.card_univ, Fintype.card_fin]
      have hfib : ∑ q : Fin (a + 1),
          (Finset.univ.filter fun w : Fin u × Fin v => gapIdx S_c w.2 = q.val ∧ isExt Q w).card = d := by
        rw [← hd]; unfold extCnt extFinset
        rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin u × Fin v =>
          (⟨gapIdx S_c w.2, Nat.lt_succ_of_le (gapIdx_le_card S_c w.2)⟩ : Fin (a + 1)))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1; ext w; simp [Fin.ext_iff, and_comm]
      have hlb : ∑ q : Fin (a + 1), (if colSS q then 2 else 1) ≤ d := by
        rw [← hfib]
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hss : colSS q
        · rw [if_pos hss]; exact hcolSS_two q hss
        · rw [if_neg hss]
          have h0b : rowPeak ⟨0, by omega⟩ := ⟨fun h => by omega, fun h => by omega⟩
          have h0v : rowVal ⟨0, by omega⟩ := ⟨fun h => by omega, fun h => by omega⟩
          have hpv : colPeak q ∨ colVal q := by
            by_cases hq1 : 0 < q.val
            · by_cases hq2 : q.val < a
              · rcases hσc_pm ⟨q.val - 1, by omega⟩ with ha' | ha' <;>
                  rcases hσc_pm ⟨q.val, hq2⟩ with hb' | hb'
                · exact absurd ⟨hq1, hq2, by omega⟩ hss
                · exact Or.inl ⟨fun _ => ha', fun _ => hb'⟩
                · exact Or.inr ⟨fun _ => ha', fun _ => hb'⟩
                · exact absurd ⟨hq1, hq2, by omega⟩ hss
              · rcases hσc_pm ⟨q.val - 1, by omega⟩ with ha' | ha'
                · exact Or.inl ⟨fun _ => ha', fun h => absurd h hq2⟩
                · exact Or.inr ⟨fun _ => ha', fun h => absurd h hq2⟩
            · have hq2 : q.val < a := by omega
              rcases hσc_pm ⟨q.val, hq2⟩ with hb' | hb'
              · exact Or.inr ⟨fun h => absurd h hq1, fun _ => hb'⟩
              · exact Or.inl ⟨fun h => absurd h hq1, fun _ => hb'⟩
          obtain ⟨w, _, hwc, hwext⟩ := hpv.elim (hpp_ext ⟨0, by omega⟩ q h0b) (hvv_ext ⟨0, by omega⟩ q h0v)
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc, hwext⟩⟩
      have hsum_val : ∑ q : Fin (a + 1), (if colSS q then 2 else 1) = (a + 1) + CS.card := by
        have h : ∀ q : Fin (a + 1), (if colSS q then (2 : ℕ) else 1) = 1 + if colSS q then 1 else 0 :=
          fun q => by split_ifs <;> omega
        simp_rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        rw [← Finset.card_filter]
      omega
  · by_cases ha0 : a = 0
    · rw [ha0, zero_add]
      have hb1 : 1 ≤ b := by omega
      let RP := Finset.univ.filter rowPeak
      let RV := Finset.univ.filter rowVal
      let RS := Finset.univ.filter rowSS
      have hfib : ∑ p : Fin (b + 1),
          (Finset.univ.filter fun w : Fin u × Fin v => gapIdx S_r w.1 = p.val ∧ isExt Q w).card = d := by
        rw [← hd]; unfold extCnt extFinset
        rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin u × Fin v =>
          (⟨gapIdx S_r w.1, Nat.lt_succ_of_le (gapIdx_le_card S_r w.1)⟩ : Fin (b + 1)))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; ext w; simp [Fin.ext_iff, and_comm]
      have hlb : ∑ p : Fin (b + 1), (if rowSS p then 2 else 1) ≤ d := by
        rw [← hfib]
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hss : rowSS p
        · rw [if_pos hss]; exact hrowSS_two p hss
        · rw [if_neg hss]
          have h0b : colPeak ⟨0, by omega⟩ := ⟨fun h => by omega, fun h => by omega⟩
          have h0v : colVal ⟨0, by omega⟩ := ⟨fun h => by omega, fun h => by omega⟩
          have hpv : rowPeak p ∨ rowVal p := by
            by_cases hp1 : 0 < p.val
            · by_cases hp2 : p.val < b
              · rcases hσr_pm ⟨p.val - 1, by omega⟩ with ha' | ha' <;>
                  rcases hσr_pm ⟨p.val, hp2⟩ with hb' | hb'
                · exact absurd ⟨hp1, hp2, by omega⟩ hss
                · exact Or.inl ⟨fun _ => ha', fun _ => hb'⟩
                · exact Or.inr ⟨fun _ => ha', fun _ => hb'⟩
                · exact absurd ⟨hp1, hp2, by omega⟩ hss
              · rcases hσr_pm ⟨p.val - 1, by omega⟩ with ha' | ha'
                · exact Or.inl ⟨fun _ => ha', fun h => absurd h hp2⟩
                · exact Or.inr ⟨fun _ => ha', fun h => absurd h hp2⟩
            · have hp2 : p.val < b := by omega
              rcases hσr_pm ⟨p.val, hp2⟩ with hb' | hb'
              · exact Or.inr ⟨fun h => absurd h hp1, fun _ => hb'⟩
              · exact Or.inl ⟨fun h => absurd h hp1, fun _ => hb'⟩
          obtain ⟨w, hwr, _, hwext⟩ := hpv.elim
            (fun hp' => hpp_ext p ⟨0, by omega⟩ hp' h0b)
            (fun hv' => hvv_ext p ⟨0, by omega⟩ hv' h0v)
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr, hwext⟩⟩
      have hsum_val : ∑ p : Fin (b + 1), (if rowSS p then 2 else 1) = (b + 1) + RS.card := by
        have h : ∀ p : Fin (b + 1), (if rowSS p then (2 : ℕ) else 1) = 1 + if rowSS p then 1 else 0 :=
          fun p => by split_ifs <;> omega
        simp_rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        rw [← Finset.card_filter]
      omega
    · -- General case: a ≥ 1 and b ≥ 1
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      let RP := Finset.univ.filter rowPeak
      let RV := Finset.univ.filter rowVal
      let RS := Finset.univ.filter rowSS
      let CP := Finset.univ.filter colPeak
      let CV := Finset.univ.filter colVal
      let CS := Finset.univ.filter colSS
      have hpartR : RP.card + RV.card + RS.card = b + 1 := by
        have h1 : RP.card + RV.card = (RP ∪ RV).card :=
          (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 => by
            have hp := (Finset.mem_filter.mp h1).2
            have hv' := (Finset.mem_filter.mp h2).2
            by_cases hp0 : 0 < p.val
            · have := hp.1 hp0; have := hv'.1 hp0; omega
            · have hplt : p.val < b := by omega
              have := hp.2 hplt; have := hv'.2 hplt; omega)).symm
        have h2 : (RP ∪ RV).card + RS.card = (RP ∪ RV ∪ RS).card :=
          (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 => by
            obtain ⟨hp1, hp2, hsame⟩ := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_union.mp h1 with hp | hv'
            · have ha' := (Finset.mem_filter.mp hp).2.1 hp1
              have hb' := (Finset.mem_filter.mp hp).2.2 hp2; omega
            · have ha' := (Finset.mem_filter.mp hv').2.1 hp1
              have hb' := (Finset.mem_filter.mp hv').2.2 hp2; omega)).symm
        have hunion : RP ∪ RV ∪ RS = Finset.univ := by
          ext p; simp only [Finset.mem_union, Finset.mem_univ, iff_true, RP, RV, RS,
            Finset.mem_filter, true_and]
          by_cases hp1 : 0 < p.val
          · by_cases hp2 : p.val < b
            · rcases hσr_pm ⟨p.val - 1, by omega⟩ with ha' | ha' <;>
                rcases hσr_pm ⟨p.val, hp2⟩ with hb' | hb'
              · exact Or.inr ⟨hp1, hp2, by omega⟩
              · exact Or.inl (Or.inl ⟨fun _ => ha', fun _ => hb'⟩)
              · exact Or.inl (Or.inr ⟨fun _ => ha', fun _ => hb'⟩)
              · exact Or.inr ⟨hp1, hp2, by omega⟩
            · rcases hσr_pm ⟨p.val - 1, by omega⟩ with ha' | ha'
              · exact Or.inl (Or.inl ⟨fun _ => ha', fun h => absurd h hp2⟩)
              · exact Or.inl (Or.inr ⟨fun _ => ha', fun h => absurd h hp2⟩)
          · have hp2 : p.val < b := by omega
            rcases hσr_pm ⟨p.val, hp2⟩ with hb' | hb'
            · exact Or.inl (Or.inr ⟨fun h => absurd h hp1, fun _ => hb'⟩)
            · exact Or.inl (Or.inl ⟨fun h => absurd h hp1, fun _ => hb'⟩)
        rw [h1, h2, hunion, Finset.card_univ, Fintype.card_fin]
      have hpartC : CP.card + CV.card + CS.card = a + 1 := by
        have h1 : CP.card + CV.card = (CP ∪ CV).card :=
          (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h1 h2 => by
            have hp := (Finset.mem_filter.mp h1).2
            have hv' := (Finset.mem_filter.mp h2).2
            by_cases hq0 : 0 < q.val
            · have := hp.1 hq0; have := hv'.1 hq0; omega
            · have hqlt : q.val < a := by omega
              have := hp.2 hqlt; have := hv'.2 hqlt; omega)).symm
        have h2 : (CP ∪ CV).card + CS.card = (CP ∪ CV ∪ CS).card :=
          (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h1 h2 => by
            obtain ⟨hq1, hq2, hsame⟩ := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_union.mp h1 with hp | hv'
            · have ha' := (Finset.mem_filter.mp hp).2.1 hq1
              have hb' := (Finset.mem_filter.mp hp).2.2 hq2; omega
            · have ha' := (Finset.mem_filter.mp hv').2.1 hq1
              have hb' := (Finset.mem_filter.mp hv').2.2 hq2; omega)).symm
        have hunion : CP ∪ CV ∪ CS = Finset.univ := by
          ext q; simp only [Finset.mem_union, Finset.mem_univ, iff_true, CP, CV, CS,
            Finset.mem_filter, true_and]
          by_cases hq1 : 0 < q.val
          · by_cases hq2 : q.val < a
            · rcases hσc_pm ⟨q.val - 1, by omega⟩ with ha' | ha' <;>
                rcases hσc_pm ⟨q.val, hq2⟩ with hb' | hb'
              · exact Or.inr ⟨hq1, hq2, by omega⟩
              · exact Or.inl (Or.inl ⟨fun _ => ha', fun _ => hb'⟩)
              · exact Or.inl (Or.inr ⟨fun _ => ha', fun _ => hb'⟩)
              · exact Or.inr ⟨hq1, hq2, by omega⟩
            · rcases hσc_pm ⟨q.val - 1, by omega⟩ with ha' | ha'
              · exact Or.inl (Or.inl ⟨fun _ => ha', fun h => absurd h hq2⟩)
              · exact Or.inl (Or.inr ⟨fun _ => ha', fun h => absurd h hq2⟩)
          · have hq2 : q.val < a := by omega
            rcases hσc_pm ⟨q.val, hq2⟩ with hb' | hb'
            · exact Or.inl (Or.inr ⟨fun h => absurd h hq1, fun _ => hb'⟩)
            · exact Or.inl (Or.inl ⟨fun h => absurd h hq1, fun _ => hb'⟩)
        rw [h1, h2, hunion, Finset.card_univ, Fintype.card_fin]
      obtain ⟨⟨pP, hpP⟩, ⟨pV, hpV⟩⟩ := signs_have_peak_and_valley hb1 σr hσr_pm
      obtain ⟨⟨qP, hqP⟩, ⟨qV, hqV⟩⟩ := signs_have_peak_and_valley ha1 σc hσc_pm
      have hRP_pos : 1 ≤ RP.card := Finset.card_pos.mpr ⟨pP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpP⟩⟩
      have hRV_pos : 1 ≤ RV.card := Finset.card_pos.mpr ⟨pV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpV⟩⟩
      have hCP_pos : 1 ≤ CP.card := Finset.card_pos.mpr ⟨qP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqP⟩⟩
      have hCV_pos : 1 ≤ CV.card := Finset.card_pos.mpr ⟨qV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqV⟩⟩
      -- Split E = extFinset Q into E_out and E_in
      let isSS (w : Fin u × Fin v) : Prop :=
        rowSS ⟨gapIdx S_r w.1, Nat.lt_succ_of_le (gapIdx_le_card S_r w.1)⟩ ∨
        colSS ⟨gapIdx S_c w.2, Nat.lt_succ_of_le (gapIdx_le_card S_c w.2)⟩
      let E_out := (extFinset Q).filter (fun w => ¬isSS w)
      let E_in := (extFinset Q).filter isSS
      have hsplit : E_out.card + E_in.card = d := by
        rw [← hd]; unfold extCnt E_out E_in
        have := Finset.card_filter_add_card_filter_not (s := extFinset Q) isSS
        omega
      -- Bound E_out.card ≥ RP.card * CP.card + RV.card * CV.card
      have hout_ge : RP.card * CP.card + RV.card * CV.card ≤ E_out.card := by
        let PP := RP ×ˢ CP
        let VV := RV ×ˢ CV
        have hdisj : Disjoint PP VV := Finset.disjoint_left.mpr fun pq h1 h2 => by
          have hp := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
          have hv' := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
          by_cases hp0 : 0 < pq.1.val
          · have := hp.1 hp0; have := hv'.1 hp0; omega
          · have hplt : pq.1.val < b := by omega
            have := hp.2 hplt; have := hv'.2 hplt; omega
        have hcard_union : (PP ∪ VV).card = RP.card * CP.card + RV.card * CV.card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
        rw [← hcard_union]
        have hnot_ss_r : ∀ (w : Fin u × Fin v) (p : Fin (b + 1)),
            gapIdx S_r w.1 = p.val → (rowPeak p ∨ rowVal p) →
            ¬rowSS ⟨gapIdx S_r w.1, Nat.lt_succ_of_le (gapIdx_le_card S_r w.1)⟩ :=
          fun w p hw hp => not_ss_of_pv σr (gapIdx S_r w.1) (gapIdx_le_card S_r w.1) p hw hp
        have hnot_ss_c : ∀ (w : Fin u × Fin v) (q : Fin (a + 1)),
            gapIdx S_c w.2 = q.val → (colPeak q ∨ colVal q) →
            ¬colSS ⟨gapIdx S_c w.2, Nat.lt_succ_of_le (gapIdx_le_card S_c w.2)⟩ :=
          fun w q hw hq => not_ss_of_pv σc (gapIdx S_c w.2) (gapIdx_le_card S_c w.2) q hw hq
        have hmap_ex : ∀ pq ∈ PP ∪ VV, ∃ w ∈ E_out,
            gapIdx S_r w.1 = pq.1.val ∧ gapIdx S_c w.2 = pq.2.val := by
          intro pq hpq
          rcases Finset.mem_union.mp hpq with hpp | hvv
          · obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp hpp
            have hpr := (Finset.mem_filter.mp hp1).2
            have hqc := (Finset.mem_filter.mp hq1).2
            obtain ⟨w, hwr, hwc, hwext⟩ := hpp_ext pq.1 pq.2 hpr hqc
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwext⟩,
              fun h => h.elim (hnot_ss_r w pq.1 hwr (Or.inl hpr)) (hnot_ss_c w pq.2 hwc (Or.inl hqc))⟩, hwr, hwc⟩
          · have hvr := (Finset.mem_filter.mp (Finset.mem_product.mp hvv).1).2
            have hvc := (Finset.mem_filter.mp (Finset.mem_product.mp hvv).2).2
            obtain ⟨w, hwr, hwc, hwext⟩ := hvv_ext pq.1 pq.2 hvr hvc
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwext⟩,
              fun h => h.elim (hnot_ss_r w pq.1 hwr (Or.inr hvr)) (hnot_ss_c w pq.2 hwc (Or.inr hvc))⟩, hwr, hwc⟩
        let f : Fin (b + 1) × Fin (a + 1) → Fin u × Fin v :=
          fun pq => if h : pq ∈ PP ∪ VV then (hmap_ex pq h).choose else (⟨0, by omega⟩, ⟨0, by omega⟩)
        calc (PP ∪ VV).card = ((PP ∪ VV).image f).card :=
              (Finset.card_image_of_injOn fun x hx y hy hxy => by
                have hx' := (hmap_ex x hx).choose_spec
                have hy' := (hmap_ex y hy).choose_spec
                have hfx : f x = (hmap_ex x hx).choose := dif_pos hx
                have hfy : f y = (hmap_ex y hy).choose := dif_pos hy
                rw [hfx, hfy] at hxy
                exact Prod.ext (Fin.ext (by rw [← hx'.2.1, hxy, hy'.2.1]))
                  (Fin.ext (by rw [← hx'.2.2, hxy, hy'.2.2]))).symm
          _ ≤ E_out.card := Finset.card_le_card fun w hw => by
              obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hw
              dsimp [f]; rw [dif_pos hpq]
              exact (hmap_ex pq hpq).choose_spec.1
      -- Bound E_in.card ≥ RS.card + CS.card by double counting
      have hin_ge : RS.card + CS.card ≤ E_in.card := by
        have h2r : 2 * RS.card ≤ ∑ p ∈ RS, (E_in.filter fun w => gapIdx S_r w.1 = p.val).card := by
          calc 2 * RS.card = ∑ _p ∈ RS, 2 := by simp [mul_comm]
            _ ≤ ∑ p ∈ RS, (E_in.filter fun w => gapIdx S_r w.1 = p.val).card :=
                Finset.sum_le_sum fun p hp => by
                  have hss := (Finset.mem_filter.mp hp).2
                  have h2 := hrowSS_two p hss
                  refine h2.trans (Finset.card_le_card fun w hw => ?_)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_in, extFinset] at hw ⊢
                  refine ⟨⟨hw.2, Or.inl ?_⟩, hw.1⟩
                  have heq : (⟨gapIdx S_r w.1, Nat.lt_succ_of_le (gapIdx_le_card S_r w.1)⟩ : Fin (b + 1)) = p :=
                    Fin.ext hw.1
                  rwa [heq]
        have h2c : 2 * CS.card ≤ ∑ q ∈ CS, (E_in.filter fun w => gapIdx S_c w.2 = q.val).card := by
          calc 2 * CS.card = ∑ _q ∈ CS, 2 := by simp [mul_comm]
            _ ≤ ∑ q ∈ CS, (E_in.filter fun w => gapIdx S_c w.2 = q.val).card :=
                Finset.sum_le_sum fun q hq => by
                  have hss := (Finset.mem_filter.mp hq).2
                  have h2 := hcolSS_two q hss
                  refine h2.trans (Finset.card_le_card fun w hw => ?_)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_in, extFinset] at hw ⊢
                  refine ⟨⟨hw.2, Or.inr ?_⟩, hw.1⟩
                  have heq : (⟨gapIdx S_c w.2, Nat.lt_succ_of_le (gapIdx_le_card S_c w.2)⟩ : Fin (a + 1)) = q :=
                    Fin.ext hw.1
                  rwa [heq]
        have hsum_r : ∑ p ∈ RS, (E_in.filter fun w => gapIdx S_r w.1 = p.val).card ≤ E_in.card := by
          calc ∑ p ∈ RS, (E_in.filter fun w => gapIdx S_r w.1 = p.val).card
              ≤ ∑ p : Fin (b + 1), (E_in.filter fun w => gapIdx S_r w.1 = p.val).card :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = E_in.card := by
                rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin u × Fin v =>
                  (⟨gapIdx S_r w.1, Nat.lt_succ_of_le (gapIdx_le_card S_r w.1)⟩ : Fin (b + 1)))
                  (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun p _ => by congr 1; ext w; simp [Fin.ext_iff]
        have hsum_c : ∑ q ∈ CS, (E_in.filter fun w => gapIdx S_c w.2 = q.val).card ≤ E_in.card := by
          calc ∑ q ∈ CS, (E_in.filter fun w => gapIdx S_c w.2 = q.val).card
              ≤ ∑ q : Fin (a + 1), (E_in.filter fun w => gapIdx S_c w.2 = q.val).card :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = E_in.card := by
                rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin u × Fin v =>
                  (⟨gapIdx S_c w.2, Nat.lt_succ_of_le (gapIdx_le_card S_c w.2)⟩ : Fin (a + 1)))
                  (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun q _ => by congr 1; ext w; simp [Fin.ext_iff]
        omega
      have hpp_ineq : RP.card + CP.card - 1 ≤ RP.card * CP.card := by
        have hm := Nat.mul_le_mul (Nat.zero_le (RP.card - 1)) (le_refl (CP.card - 1))
        have hrp : RP.card = (RP.card - 1) + 1 := (Nat.sub_add_cancel hRP_pos).symm
        have hcp : CP.card = (CP.card - 1) + 1 := (Nat.sub_add_cancel hCP_pos).symm
        rw [hrp, hcp]; ring_nf; omega
      have hvv_ineq : RV.card + CV.card - 1 ≤ RV.card * CV.card := by
        have hrv : RV.card = (RV.card - 1) + 1 := (Nat.sub_add_cancel hRV_pos).symm
        have hcv : CV.card = (CV.card - 1) + 1 := (Nat.sub_add_cancel hCV_pos).symm
        rw [hrv, hcv]; ring_nf; omega
      omega

/-! ## Section 4: 1D Column Compression/Expansion Bijection -/

private def posOf {v : ℕ} (ℓ : Fin (v - 1) → ℕ) (k : ℕ) : ℕ :=
  ∑ t ∈ Finset.univ.filter fun t : Fin (v - 1) => t.val < k, (ℓ t + 1)

private lemma posOf_zero {v : ℕ} (ℓ : Fin (v - 1) → ℕ) : posOf ℓ 0 = 0 := by
  simp [posOf]

private lemma posOf_succ {v : ℕ} (ℓ : Fin (v - 1) → ℕ) {k : ℕ} (hk : k < v - 1) :
    posOf ℓ (k + 1) = posOf ℓ k + ℓ ⟨k, hk⟩ + 1 := by
  unfold posOf
  have hfilt : (Finset.univ.filter fun t : Fin (v - 1) => t.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin (v - 1) => t.val < k) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt; by_cases he : t.val = k
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hlt
  have hnot : (⟨k, hk⟩ : Fin (v - 1)) ∉ Finset.univ.filter (fun t : Fin (v - 1) => t.val < k) := by
    simp
  rw [hfilt, Finset.sum_insert hnot]; omega

private lemma posOf_mono_lt {v : ℕ} (ℓ : Fin (v - 1) → ℕ) {k1 k2 : ℕ}
    (hlt : k1 < k2) (hk2 : k2 < v) : posOf ℓ k1 < posOf ℓ k2 := by
  induction k2 with
  | zero => omega
  | succ k ih =>
    have hs := posOf_succ ℓ (k := k) (by omega)
    by_cases he : k1 = k
    · subst he; omega
    · have := ih (by omega) (by omega); omega

private lemma posOf_mono_le {v : ℕ} (ℓ : Fin (v - 1) → ℕ) {k1 k2 : ℕ}
    (hle : k1 ≤ k2) (hk2 : k2 < v) : posOf ℓ k1 ≤ posOf ℓ k2 := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (posOf_mono_lt ℓ hlt hk2).le

private lemma posOf_last {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) : posOf ℓ (v - 1) = n - 1 := by
  unfold posOf
  have hall : (Finset.univ.filter fun t : Fin (v - 1) => t.val < v - 1) = Finset.univ := by
    ext t; simp
  rw [hall, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

private lemma posOf_lt_n {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) (k : Fin v) : posOf ℓ k.val < n := by
  have h1 := posOf_mono_le ℓ (k1 := k.val) (k2 := v - 1) (by omega) (by omega)
  have h2 := posOf_last hv ℓ hsum
  omega

private def gapIdxOfPos {v : ℕ} (ℓ : Fin (v - 1) → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin (v - 1) => posOf ℓ (k.val + 1) ≤ j).card

private lemma gapIdxOfPos_bounds {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) (j : ℕ) (hj : j + 1 < n) :
    let k := gapIdxOfPos ℓ j
    k < v - 1 ∧ posOf ℓ k ≤ j ∧ j < posOf ℓ (k + 1) := by
  intro k
  have hk_lt : k < v - 1 := by
    by_contra hge
    have hall : (Finset.univ.filter fun t : Fin (v - 1) => posOf ℓ (t.val + 1) ≤ j) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      exact le_antisymm (by have := Finset.card_le_univ (Finset.univ.filter fun t : Fin (v - 1) => posOf ℓ (t.val + 1) ≤ j); rwa [Fintype.card_fin] at this) (Nat.le_of_not_lt hge)
    have hlast : (⟨v - 2, by omega⟩ : Fin (v - 1)) ∈
        Finset.univ.filter (fun t : Fin (v - 1) => posOf ℓ (t.val + 1) ≤ j) := by rw [hall]; simp
    have hle := (Finset.mem_filter.mp hlast).2
    have h1 : v - 2 + 1 = v - 1 := by omega
    rw [h1, posOf_last hv ℓ hsum] at hle
    omega
  have hfilt : (Finset.univ.filter fun t : Fin (v - 1) => posOf ℓ (t.val + 1) ≤ j) =
      Finset.univ.filter (fun t : Fin (v - 1) => t.val < k) := by
    have hdown : ∀ a b : Fin (v - 1), a.val ≤ b.val → posOf ℓ (b.val + 1) ≤ j → posOf ℓ (a.val + 1) ≤ j :=
      fun a b hab hb => (posOf_mono_le ℓ (by omega) (by omega)).trans hb
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro htj
      by_contra hge
      have hsub : Finset.univ.filter (fun s : Fin (v - 1) => s.val ≤ t.val) ⊆
          Finset.univ.filter (fun s : Fin (v - 1) => posOf ℓ (s.val + 1) ≤ j) :=
        fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hdown s t hs htj
      have hcard := Finset.card_le_card hsub
      have hcl : (Finset.univ.filter fun s : Fin (v - 1) => s.val ≤ t.val).card = t.val + 1 := by
        have heq : (Finset.univ.filter fun s : Fin (v - 1) => s.val ≤ t.val) =
            Finset.univ.filter (fun s : Fin (v - 1) => s.val < t.val + 1) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq]
        exact card_fin_lt (v - 1) (t.val + 1) (by omega)
      exact hge (by change t.val < (Finset.univ.filter fun s : Fin (v - 1) => posOf ℓ (s.val + 1) ≤ j).card; omega)
    · intro htk
      by_contra hgt
      have hsub : Finset.univ.filter (fun s : Fin (v - 1) => posOf ℓ (s.val + 1) ≤ j) ⊆
          Finset.univ.filter (fun s : Fin (v - 1) => s.val < t.val) :=
        fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          by_contra hge; exact hgt (hdown t s (by omega) hs)
      have hcard := Finset.card_le_card hsub
      have hcl : (Finset.univ.filter fun s : Fin (v - 1) => s.val < t.val).card = t.val :=
        card_fin_lt (v - 1) t.val (Nat.le_of_lt t.isLt)
      change k ≤ _ at hcard; omega
  have hL : posOf ℓ k ≤ j := by
    by_cases hk0 : k = 0
    · rw [hk0, posOf_zero]; omega
    · have hmem : (⟨k - 1, by omega⟩ : Fin (v - 1)) ∈
          Finset.univ.filter (fun t : Fin (v - 1) => posOf ℓ (t.val + 1) ≤ j) := by
        rw [hfilt]; simp; omega
      have := (Finset.mem_filter.mp hmem).2
      have h1 : k - 1 + 1 = k := by omega
      rwa [h1] at this
  have hR : j < posOf ℓ (k + 1) := by
    by_contra hge
    have hmem : (⟨k, hk_lt⟩ : Fin (v - 1)) ∈
        Finset.univ.filter (fun t : Fin (v - 1) => posOf ℓ (t.val + 1) ≤ j) := by
      simp; omega
    rw [hfilt] at hmem; simp at hmem
  exact ⟨hk_lt, hL, hR⟩

private lemma gapIdxOfPos_eq_iff {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) {j k : ℕ} (hj : j + 1 < n) (hk : k < v - 1) :
    gapIdxOfPos ℓ j = k ↔ posOf ℓ k ≤ j ∧ j < posOf ℓ (k + 1) := by
  obtain ⟨hk', hL', hR'⟩ := gapIdxOfPos_bounds hv ℓ hsum j hj
  constructor
  · rintro rfl; exact ⟨hL', hR'⟩
  · rintro ⟨hL, hR⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := posOf_mono_le ℓ (k1 := gapIdxOfPos ℓ j + 1) (k2 := k) (by omega) (by omega); omega
    · have := posOf_mono_le ℓ (k1 := k + 1) (k2 := gapIdxOfPos ℓ j) (by omega) (by omega); omega

private def expOffset {m v : ℕ} (hm : 1 ≤ m) (P : Fin m × Fin v → ℤ)
    (ℓ : Fin (v - 1) → ℕ) (k : ℕ) : ℤ :=
  ∑ t ∈ Finset.univ.filter fun t : Fin (v - 1) => t.val < k, (ℓ t : ℤ) * colSlope hm P t

private lemma expOffset_zero {m v : ℕ} (hm : 1 ≤ m) (P : Fin m × Fin v → ℤ)
    (ℓ : Fin (v - 1) → ℕ) : expOffset hm P ℓ 0 = 0 := by
  simp [expOffset]

private lemma expOffset_succ {m v : ℕ} (hm : 1 ≤ m) (P : Fin m × Fin v → ℤ)
    (ℓ : Fin (v - 1) → ℕ) {k : ℕ} (hk : k < v - 1) :
    expOffset hm P ℓ (k + 1) = expOffset hm P ℓ k + (ℓ ⟨k, hk⟩ : ℤ) * colSlope hm P ⟨k, hk⟩ := by
  unfold expOffset
  have hfilt : (Finset.univ.filter fun t : Fin (v - 1) => t.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin (v - 1) => t.val < k) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt; by_cases he : t.val = k
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hlt
  have hnot : (⟨k, hk⟩ : Fin (v - 1)) ∉ Finset.univ.filter (fun t : Fin (v - 1) => t.val < k) := by
    simp
  rw [hfilt, Finset.sum_insert hnot]; ring

private def ExpVec {d m v : ℕ} (P : PrimCol d m v) (n : ℕ) : Type :=
  {ℓ : Fin (v - 1) → ℕ // (∀ t, t ∉ unifCols P.1 → ℓ t = 0) ∧ (∑ t : Fin (v - 1), ℓ t) + v = n}

private lemma finite_expVec {d m v : ℕ} (P : PrimCol d m v) (n : ℕ) : Finite (ExpVec P n) := by
  refine Finite.of_injective (fun (x : ExpVec P n) (t : Fin (v - 1)) =>
    (⟨x.1 t, Nat.lt_succ_of_le (by
      have h1 : x.1 t ≤ ∑ s : Fin (v - 1), x.1 s :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      have h2 := x.2.2; omega)⟩ : Fin (n + 1))) ?_
  intro a b h; apply Subtype.ext; funext t
  exact Fin.ext_iff.mp (congr_fun h t)

private def expCard (v c n : ℕ) : ℕ :=
  if n < v then 0
  else if c = 0 then (if n = v then 1 else 0)
  else (n - v + c - 1).choose (c - 1)

private lemma card_expVec_eq {d m v n : ℕ} (P : PrimCol d m v) :
    Nat.card (ExpVec P n) = expCard v (unifCols P.1).card n := by
  unfold expCard
  split_ifs with hlt hc0 heq
  · exact @Nat.card_of_isEmpty _ ⟨fun ⟨ℓ, _, hs⟩ => by omega⟩
  · subst heq
    have huniq : Unique (ExpVec P n) :=
      { default := ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
        uniq := fun ⟨ℓ, _, hs⟩ => Subtype.ext <| funext fun t => by
          have h0 : ∑ s : Fin (n - 1), ℓ s = 0 := by omega
          exact (Finset.sum_eq_zero_iff.mp h0) t (Finset.mem_univ t) }
    have := huniq; exact Nat.card_unique
  · have hemp : IsEmpty (ExpVec P n) := ⟨fun ⟨ℓ, hsupp, hs⟩ => by
      have hem := Finset.card_eq_zero.mp hc0
      have h0 : ∑ t : Fin (v - 1), ℓ t = 0 :=
        Finset.sum_eq_zero fun t _ => hsupp t (by simp [hem])
      omega⟩
    exact @Nat.card_of_isEmpty _ hemp
  · rw [← OMA.R_arxiv_2606_22614_R1.supportedCompCard (unifCols P.1) (by omega) (n - v)]
    exact Nat.card_congr
      { toFun := fun ⟨ℓ, hs, hsum⟩ => ⟨ℓ, hs, by omega⟩
        invFun := fun ⟨ℓ, hs, hsum⟩ => ⟨ℓ, hs, by omega⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }

private def expandCol {d m v n : ℕ} (hm : 1 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) (u : Fin m × Fin n) : ℤ :=
  let k := min (gapIdxOfPos ℓ.1 u.2.val) (v - 1)
  if hlt : u.2.val + 1 < n then
    let kg := gapIdxOfPos ℓ.1 u.2.val
    let hkg := (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 u.2.val hlt).1
    P.1 (u.1, ⟨kg, by omega⟩) + expOffset hm P.1 ℓ.1 kg +
      ((u.2.val - posOf ℓ.1 kg : ℕ) : ℤ) * colSlope hm P.1 ⟨kg, hkg⟩
  else
    P.1 (u.1, ⟨v - 1, by omega⟩) + expOffset hm P.1 ℓ.1 (v - 1)

private lemma expandCol_at_pos {d m v n : ℕ} (hm : 1 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) (i : Fin m) (k : Fin v) :
    expandCol hm hv P ℓ (i, ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩) =
      P.1 (i, k) + expOffset hm P.1 ℓ.1 k.val := by
  unfold expandCol
  dsimp
  split_ifs with hlt
  · have hkl : k.val < v - 1 := by
      by_contra hge
      have hk_eq : k.val = v - 1 := by omega
      rw [hk_eq, posOf_last hv ℓ.1 ℓ.2.2] at hlt
      omega
    have hkg : gapIdxOfPos ℓ.1 (posOf ℓ.1 k.val) = k.val :=
      (gapIdxOfPos_eq_iff hv ℓ.1 ℓ.2.2 hlt hkl).mpr ⟨le_rfl, posOf_mono_lt ℓ.1 (by omega) (by omega)⟩
    simp [hkg]
  · have hk_eq : k.val = v - 1 := by
      by_contra hne
      have h1 := posOf_mono_lt ℓ.1 (k1 := k.val) (k2 := v - 1) (by omega) (by omega)
      have h2 := posOf_last hv ℓ.1 ℓ.2.2
      omega
    have hke : k = ⟨v - 1, by omega⟩ := Fin.ext hk_eq
    rw [hke]

private lemma expandCol_horiz_step {d m v n : ℕ} (hm : 1 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) (i : Fin m) {j : ℕ} (hj : j + 1 < n) :
    let kg := gapIdxOfPos ℓ.1 j
    let hkg := (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 j hj).1
    expandCol hm hv P ℓ (i, ⟨j + 1, hj⟩) - expandCol hm hv P ℓ (i, ⟨j, by omega⟩) =
      if j = posOf ℓ.1 kg then
        P.1 (i, ⟨kg + 1, by omega⟩) - P.1 (i, ⟨kg, by omega⟩)
      else colSlope hm P.1 ⟨kg, hkg⟩ := by
  intro kg hkg
  obtain ⟨_, hL, hR⟩ := gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 j hj
  have hcur : expandCol hm hv P ℓ (i, ⟨j, by omega⟩) =
      P.1 (i, ⟨kg, by omega⟩) + expOffset hm P.1 ℓ.1 kg +
        ((j - posOf ℓ.1 kg : ℕ) : ℤ) * colSlope hm P.1 ⟨kg, hkg⟩ := by
    unfold expandCol; dsimp; rw [dif_pos hj]
  rw [hcur]
  by_cases hend : j + 1 = posOf ℓ.1 (kg + 1)
  · have hnext : expandCol hm hv P ℓ (i, ⟨j + 1, hj⟩) =
        P.1 (i, ⟨kg + 1, by omega⟩) + expOffset hm P.1 ℓ.1 (kg + 1) := by
      have h1 := expandCol_at_pos hm hv P ℓ i ⟨kg + 1, by omega⟩
      have heq : (⟨posOf ℓ.1 (kg + 1), posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨kg + 1, by omega⟩⟩ : Fin n) =
          ⟨j + 1, hj⟩ := Fin.ext hend.symm
      rwa [heq] at h1
    rw [hnext, expOffset_succ hm P.1 ℓ.1 hkg]
    have hps := posOf_succ ℓ.1 hkg
    by_cases hstart : j = posOf ℓ.1 kg
    · rw [if_pos hstart]
      have hℓ0 : ℓ.1 ⟨kg, hkg⟩ = 0 := by
        have hps' : posOf ℓ.1 (kg + 1) = posOf ℓ.1 kg + ℓ.1 ⟨kg, hkg⟩ + 1 := hps
        omega
      have hsub0 : j - posOf ℓ.1 kg = 0 := by omega
      have hkg_eq : gapIdxOfPos ℓ.1 j = kg := rfl
      simp only [hkg_eq, hℓ0, hsub0, Nat.cast_zero, zero_mul, add_zero]; ring
    · rw [if_neg hstart]
      have hℓpos : ℓ.1 ⟨kg, hkg⟩ ≠ 0 := by have hps' : posOf ℓ.1 (kg + 1) = posOf ℓ.1 kg + ℓ.1 ⟨kg, hkg⟩ + 1 := hps; omega
      have huni : (⟨kg, hkg⟩ : Fin (v - 1)) ∈ unifCols P.1 := by
        by_contra hnot; exact hℓpos (ℓ.2.1 _ hnot)
      have hst := unifCol_step hm huni i
      have hsub : ((j - posOf ℓ.1 kg : ℕ) : ℤ) = (ℓ.1 ⟨kg, hkg⟩ : ℤ) := by
        have : j - posOf ℓ.1 kg = ℓ.1 ⟨kg, hkg⟩ := by have hps' : posOf ℓ.1 (kg + 1) = posOf ℓ.1 kg + ℓ.1 ⟨kg, hkg⟩ + 1 := hps; omega
        exact_mod_cast this
      rw [hsub]; linarith
  · have hj1lt : j + 1 + 1 < n := by
      have h1 := posOf_mono_le ℓ.1 (k1 := kg + 1) (k2 := v - 1) (by omega) (by omega)
      have h2 := posOf_last hv ℓ.1 ℓ.2.2
      have hne1 : j + 1 < posOf ℓ.1 (kg + 1) := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hR) hend
      omega
    have hkg1 : gapIdxOfPos ℓ.1 (j + 1) = kg :=
      (gapIdxOfPos_eq_iff hv ℓ.1 ℓ.2.2 hj1lt hkg).mpr ⟨by omega, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hR) hend⟩
    have hnext : expandCol hm hv P ℓ (i, ⟨j + 1, hj⟩) =
        P.1 (i, ⟨kg, by omega⟩) + expOffset hm P.1 ℓ.1 kg +
          ((j + 1 - posOf ℓ.1 kg : ℕ) : ℤ) * colSlope hm P.1 ⟨kg, hkg⟩ := by
      unfold expandCol; dsimp; rw [dif_pos hj1lt]
      simp_rw [hkg1]
    rw [hnext]
    have hsub : ((j + 1 - posOf ℓ.1 kg : ℕ) : ℤ) - ((j - posOf ℓ.1 kg : ℕ) : ℤ) = 1 := by rw [Nat.succ_sub hL]; push_cast; ring
    by_cases hstart : j = posOf ℓ.1 kg
    · rw [if_pos hstart]
      have hps := posOf_succ ℓ.1 hkg
      have hℓpos : ℓ.1 ⟨kg, hkg⟩ ≠ 0 := by have hps' : posOf ℓ.1 (kg + 1) = posOf ℓ.1 kg + ℓ.1 ⟨kg, hkg⟩ + 1 := hps; omega
      have huni : (⟨kg, hkg⟩ : Fin (v - 1)) ∈ unifCols P.1 := by
        by_contra hnot; exact hℓpos (ℓ.2.1 _ hnot)
      have hst := unifCol_step hm huni i
      calc _ = (((j + 1 - posOf ℓ.1 kg : ℕ) : ℤ) - ((j - posOf ℓ.1 kg : ℕ) : ℤ)) *
                colSlope hm P.1 ⟨kg, hkg⟩ := by ring
        _ = colSlope hm P.1 ⟨kg, hkg⟩ := by rw [hsub, one_mul]
        _ = _ := hst.symm
    · rw [if_neg hstart]
      calc _ = (((j + 1 - posOf ℓ.1 kg : ℕ) : ℤ) - ((j - posOf ℓ.1 kg : ℕ) : ℤ)) *
                colSlope hm P.1 ⟨kg, hkg⟩ := by ring
        _ = colSlope hm P.1 ⟨kg, hkg⟩ := by rw [hsub, one_mul]

private lemma expandCol_vert_diff {d m v n : ℕ} (hm : 1 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) (i1 i2 : Fin m) (j : Fin n) :
    let kg := if hlt : j.val + 1 < n then gapIdxOfPos ℓ.1 j.val else v - 1
    expandCol hm hv P ℓ (i1, j) - expandCol hm hv P ℓ (i2, j) =
      P.1 (i1, ⟨kg, by
        by_cases h : j.val + 1 < n
        · simp [kg, h]; have := (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 j.val h).1; omega
        · simp [kg, h]; omega⟩) -
      P.1 (i2, ⟨kg, by
        by_cases h : j.val + 1 < n
        · simp [kg, h]; have := (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 j.val h).1; omega
        · simp [kg, h]; omega⟩) := by
  intro kg
  unfold expandCol; dsimp [kg]
  split_ifs with hlt
  · ring
  · ring

private lemma expandCol_isNH {d m v n : ℕ} (hm : 1 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) :
    IsNH (expandCol hm hv P ℓ) := by
  refine ⟨fun u hu => ?_, fun u v' huv => ?_⟩
  · have h0 : u = (⟨0, hm⟩, ⟨posOf ℓ.1 0, posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨0, by omega⟩⟩) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; rw [posOf_zero]; omega))
    rw [h0, expandCol_at_pos hm hv P ℓ ⟨0, hm⟩ ⟨0, by omega⟩, expOffset_zero, add_zero]
    exact P.2.1.1 _ rfl
  · rcases adj1_cases huv with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · rcases hc with hc1 | hc2
      · have hj : u.2.val + 1 < n := by omega
        have heq : v' = (u.1, ⟨u.2.val + 1, hj⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
        have hst := expandCol_horiz_step hm hv P ℓ u.1 hj
        rw [heq]
        dsimp at hst
        split_ifs at hst with hstart
        · have hne := P.2.1.2 (u.1, ⟨gapIdxOfPos ℓ.1 u.2.val, by
            have := (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 u.2.val hj).1; omega⟩)
            (u.1, ⟨gapIdxOfPos ℓ.1 u.2.val + 1, by
            have := (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 u.2.val hj).1; omega⟩)
            (adj1_mk_col u.1 _ _ (Or.inl rfl))
          rw [show expandCol hm hv P ℓ (u.1, u.2) - expandCol hm hv P ℓ (u.1, ⟨u.2.val + 1, hj⟩) =
            -(expandCol hm hv P ℓ (u.1, ⟨u.2.val + 1, hj⟩) - expandCol hm hv P ℓ (u.1, u.2)) by ring, hst]
          omega
        · have hpm := colSlope_pm1 hm P.2.1 ⟨gapIdxOfPos ℓ.1 u.2.val,
            (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 u.2.val hj).1⟩
          rw [show expandCol hm hv P ℓ (u.1, u.2) - expandCol hm hv P ℓ (u.1, ⟨u.2.val + 1, hj⟩) =
            -(expandCol hm hv P ℓ (u.1, ⟨u.2.val + 1, hj⟩) - expandCol hm hv P ℓ (u.1, u.2)) by ring, hst]
          rcases hpm with h1 | h1 <;> rw [h1] <;> decide
      · have hj : v'.2.val + 1 < n := by omega
        have heq : u = (v'.1, ⟨v'.2.val + 1, hj⟩) := Prod.ext hr (Fin.ext hc2.symm)
        have hst := expandCol_horiz_step hm hv P ℓ v'.1 hj
        rw [heq]
        dsimp at hst
        split_ifs at hst with hstart
        · have hne := P.2.1.2 (v'.1, ⟨gapIdxOfPos ℓ.1 v'.2.val, by
            have := (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 v'.2.val hj).1; omega⟩)
            (v'.1, ⟨gapIdxOfPos ℓ.1 v'.2.val + 1, by
            have := (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 v'.2.val hj).1; omega⟩)
            (adj1_mk_col v'.1 _ _ (Or.inl rfl))
          rw [hst]; omega
        · have hpm := colSlope_pm1 hm P.2.1 ⟨gapIdxOfPos ℓ.1 v'.2.val,
            (gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 v'.2.val hj).1⟩
          rw [hst]; rcases hpm with h1 | h1 <;> rw [h1] <;> decide
    · have hd := expandCol_vert_diff hm hv P ℓ u.1 v'.1 u.2
      have hveq : v' = (v'.1, u.2) := Prod.ext rfl hc.symm
      rw [hveq]
      rw [hd]
      exact P.2.1.2 _ _ (adj1_mk_row u.1.isLt v'.1.isLt _ hr)

private lemma expandCol_isExt_at_pos {d m v n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) (i : Fin m) (k : Fin v) :
    isExt (expandCol (by omega) hv P ℓ)
      (i, ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩) ↔ isExt P.1 (i, k) := by
  let h := expandCol (by omega) hv P ℓ
  let j := posOf ℓ.1 k.val
  have hjn : j < n := posOf_lt_n hv ℓ.1 ℓ.2.2 k
  -- Horizontal neighbor steps match P's horizontal neighbor steps
  have hright : ∀ (hk : k.val + 1 < v),
      h (i, ⟨j + 1, by
        have h1 := posOf_mono_lt ℓ.1 (k1 := k.val) (k2 := k.val + 1) (by omega) hk
        have h2 := posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨k.val + 1, hk⟩; dsimp at h2; omega⟩) - h (i, ⟨j, hjn⟩) =
      P.1 (i, ⟨k.val + 1, hk⟩) - P.1 (i, k) := by
    intro hk
    have h1 := posOf_mono_lt ℓ.1 (k1 := k.val) (k2 := k.val + 1) (by omega) hk
    have h2 := posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨k.val + 1, hk⟩
    have hj1 : j + 1 < n := by dsimp [j] at h1 ⊢; dsimp at h2; omega
    have hkg : gapIdxOfPos ℓ.1 j = k.val :=
      (gapIdxOfPos_eq_iff hv ℓ.1 ℓ.2.2 hj1 (by omega)).mpr ⟨le_rfl, h1⟩
    have hst := expandCol_horiz_step (by omega) hv P ℓ i hj1
    dsimp at hst
    simp_rw [hkg] at hst
    rw [if_pos rfl] at hst
    exact hst
  have hleft : ∀ (hk : 0 < k.val),
      h (i, ⟨j, hjn⟩) - h (i, ⟨j - 1, by omega⟩) =
      P.1 (i, k) - P.1 (i, ⟨k.val - 1, by omega⟩) := by
    intro hk
    have hjpos : 0 < j := by
      have := posOf_mono_lt ℓ.1 (k1 := 0) (k2 := k.val) hk k.isLt
      rw [posOf_zero] at this; omega
    have hj1 : (j - 1) + 1 < n := by omega
    have hL : posOf ℓ.1 (k.val - 1) ≤ j - 1 := by
      have := posOf_mono_lt ℓ.1 (k1 := k.val - 1) (k2 := k.val) (by omega) k.isLt; omega
    have hR : j - 1 < posOf ℓ.1 ((k.val - 1) + 1) := by
      have : (k.val - 1) + 1 = k.val := by omega
      rw [this]; omega
    have hkg : gapIdxOfPos ℓ.1 (j - 1) = k.val - 1 :=
      (gapIdxOfPos_eq_iff hv ℓ.1 ℓ.2.2 hj1 (by omega)).mpr ⟨hL, hR⟩
    have hst := expandCol_horiz_step (by omega) hv P ℓ i hj1
    dsimp at hst
    simp_rw [hkg] at hst
    have hjj : (⟨(j - 1) + 1, hj1⟩ : Fin n) = ⟨j, hjn⟩ := Fin.ext (by dsimp; omega)
    rw [hjj] at hst
    split_ifs at hst with hs
    · have : (⟨k.val - 1 + 1, by omega⟩ : Fin v) = k := Fin.ext (by dsimp; omega)
      rwa [this] at hst
    · have hps := posOf_succ ℓ.1 (k := k.val - 1) (by omega)
      have hℓpos : ℓ.1 ⟨k.val - 1, by omega⟩ ≠ 0 := by omega
      have huni : (⟨k.val - 1, by omega⟩ : Fin (v - 1)) ∈ unifCols P.1 := by
        by_contra hnot; exact hℓpos (ℓ.2.1 _ hnot)
      have hust := unifCol_step (by omega) huni i
      have : (⟨k.val - 1 + 1, by omega⟩ : Fin v) = k := Fin.ext (by dsimp; omega)
      rw [this] at hust; linarith
  have hvert : ∀ (i' : Fin m), h (i', ⟨j, hjn⟩) - h (i, ⟨j, hjn⟩) = P.1 (i', k) - P.1 (i, k) := by
    intro i'
    change expandCol (by omega) hv P ℓ (i', ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩) -
      expandCol (by omega) hv P ℓ (i, ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩) = _
    rw [expandCol_at_pos (by omega) hv P ℓ i' k, expandCol_at_pos (by omega) hv P ℓ i k]
    ring
  have hmin : isMin h (i, ⟨j, hjn⟩) ↔ isMin P.1 (i, k) := by
    constructor
    · intro hm' w hw
      rcases adj1_cases hw with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · dsimp at hc; rcases hc with hc1 | hc2
        · have hk1 : k.val + 1 < v := by have := w.2.isLt; omega
          have h1 := posOf_mono_lt ℓ.1 (k1 := k.val) (k2 := k.val + 1) (by omega) hk1
          have h2 := posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨k.val + 1, hk1⟩
          have hr' := hright hk1
          have hjn1 : j + 1 < n := by dsimp [j] at h1 ⊢; dsimp at h2; omega
          have h3 := hm' (i, ⟨j + 1, hjn1⟩) (adj1_mk_col i hjn hjn1 (Or.inl rfl))
          have hweq : w = (i, ⟨k.val + 1, hk1⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
          rw [hweq]; linarith
        · have hk1 : 0 < k.val := by omega
          have hjpos : 0 < j := by
            have := posOf_mono_lt ℓ.1 (k1 := 0) (k2 := k.val) hk1 k.isLt
            rw [posOf_zero] at this; omega
          have hl' := hleft hk1
          have h3 := hm' (i, ⟨j - 1, by omega⟩) (adj1_mk_col i hjn (by omega) (Or.inr (by omega)))
          have hweq : w = (i, ⟨k.val - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          rw [hweq]; linarith
      · have hv' := hvert w.1
        have h3 := hm' (w.1, ⟨j, hjn⟩) (adj1_mk_row i.isLt w.1.isLt ⟨j, hjn⟩ hr)
        have hweq : w = (w.1, k) := Prod.ext rfl hc.symm
        rw [hweq]; linarith
    · intro hm' w hw
      rcases adj1_cases hw with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · dsimp at hc; rcases hc with hc1 | hc2
        · have hk1 : k.val + 1 < v := by
            by_contra hge
            have hkeq : k.val = v - 1 := by omega
            have hpl := posOf_last hv ℓ.1 ℓ.2.2
            have hj_eq : j = n - 1 := by dsimp [j]; rw [hkeq, hpl]
            omega
          have h1 := posOf_mono_lt ℓ.1 (k1 := k.val) (k2 := k.val + 1) (by omega) hk1
          have h2 := posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨k.val + 1, hk1⟩
          have hr' := hright hk1
          have h3 := hm' (i, ⟨k.val + 1, hk1⟩) (adj1_mk_col i k.isLt hk1 (Or.inl rfl))
          have hweq : w = (i, ⟨j + 1, by omega⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
          rw [hweq]; linarith
        · have hk1 : 0 < k.val := by
            by_contra h0
            have hkeq : k.val = 0 := by omega
            have hp0 := posOf_zero ℓ.1
            have hj_eq : j = 0 := by dsimp [j]; rw [hkeq, hp0]
            omega
          have hl' := hleft hk1
          have h3 := hm' (i, ⟨k.val - 1, by omega⟩) (adj1_mk_col i k.isLt (by omega) (Or.inr (by omega)))
          have hweq : w = (i, ⟨j - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          rw [hweq]; linarith
      · have hv' := hvert w.1
        have h3 := hm' (w.1, k) (adj1_mk_row i.isLt w.1.isLt k hr)
        have hweq : w = (w.1, ⟨j, hjn⟩) := Prod.ext rfl hc.symm
        rw [hweq]; linarith
  have hmax : isMax h (i, ⟨j, hjn⟩) ↔ isMax P.1 (i, k) := by
    constructor
    · intro hm' w hw
      rcases adj1_cases hw with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · dsimp at hc; rcases hc with hc1 | hc2
        · have hk1 : k.val + 1 < v := by have := w.2.isLt; omega
          have h1 := posOf_mono_lt ℓ.1 (k1 := k.val) (k2 := k.val + 1) (by omega) hk1
          have h2 := posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨k.val + 1, hk1⟩
          have hr' := hright hk1
          have hjn1 : j + 1 < n := by dsimp [j] at h1 ⊢; dsimp at h2; omega
          have h3 := hm' (i, ⟨j + 1, hjn1⟩) (adj1_mk_col i hjn hjn1 (Or.inl rfl))
          have hweq : w = (i, ⟨k.val + 1, hk1⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
          rw [hweq]; linarith
        · have hk1 : 0 < k.val := by omega
          have hjpos : 0 < j := by
            have := posOf_mono_lt ℓ.1 (k1 := 0) (k2 := k.val) hk1 k.isLt
            rw [posOf_zero] at this; omega
          have hl' := hleft hk1
          have h3 := hm' (i, ⟨j - 1, by omega⟩) (adj1_mk_col i hjn (by omega) (Or.inr (by omega)))
          have hweq : w = (i, ⟨k.val - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          rw [hweq]; linarith
      · have hv' := hvert w.1
        have h3 := hm' (w.1, ⟨j, hjn⟩) (adj1_mk_row i.isLt w.1.isLt ⟨j, hjn⟩ hr)
        have hweq : w = (w.1, k) := Prod.ext rfl hc.symm
        rw [hweq]; linarith
    · intro hm' w hw
      rcases adj1_cases hw with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · dsimp at hc; rcases hc with hc1 | hc2
        · have hk1 : k.val + 1 < v := by
            by_contra hge
            have hkeq : k.val = v - 1 := by omega
            have hpl := posOf_last hv ℓ.1 ℓ.2.2
            have hj_eq : j = n - 1 := by dsimp [j]; rw [hkeq, hpl]
            omega
          have h1 := posOf_mono_lt ℓ.1 (k1 := k.val) (k2 := k.val + 1) (by omega) hk1
          have h2 := posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨k.val + 1, hk1⟩
          have hr' := hright hk1
          have h3 := hm' (i, ⟨k.val + 1, hk1⟩) (adj1_mk_col i k.isLt hk1 (Or.inl rfl))
          have hweq : w = (i, ⟨j + 1, by omega⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
          rw [hweq]; linarith
        · have hk1 : 0 < k.val := by
            by_contra h0
            have hkeq : k.val = 0 := by omega
            have hp0 := posOf_zero ℓ.1
            have hj_eq : j = 0 := by dsimp [j]; rw [hkeq, hp0]
            omega
          have hl' := hleft hk1
          have h3 := hm' (i, ⟨k.val - 1, by omega⟩) (adj1_mk_col i k.isLt (by omega) (Or.inr (by omega)))
          have hweq : w = (i, ⟨j - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          rw [hweq]; linarith
      · have hv' := hvert w.1
        have h3 := hm' (w.1, k) (adj1_mk_row i.isLt w.1.isLt k hr)
        have hweq : w = (w.1, ⟨j, hjn⟩) := Prod.ext rfl hc.symm
        rw [hweq]; linarith
  unfold isExt; rw [hmin, hmax]

private lemma expandCol_no_ext_outside_pos {d m v n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) (i : Fin m) (j : Fin n)
    (hnot : ∀ k : Fin v, posOf ℓ.1 k.val ≠ j.val) :
    ¬isExt (expandCol (by omega) hv P ℓ) (i, j) := by
  have hjn : j.val + 1 < n := by
    by_contra hge
    exact hnot ⟨v - 1, by omega⟩ (by rw [posOf_last hv ℓ.1 ℓ.2.2]; omega)
  have hjpos : 0 < j.val := by
    by_contra h0
    exact hnot ⟨0, by omega⟩ (by rw [posOf_zero]; omega)
  obtain ⟨hkg_lt, hL, hR⟩ := gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 j.val hjn
  set kg := gapIdxOfPos ℓ.1 j.val
  have hneL : posOf ℓ.1 kg ≠ j.val := hnot ⟨kg, by omega⟩
  have hkg_prev : gapIdxOfPos ℓ.1 (j.val - 1) = kg :=
    (gapIdxOfPos_eq_iff hv ℓ.1 ℓ.2.2 (by omega) hkg_lt).mpr ⟨by omega, by omega⟩
  have hstR := expandCol_horiz_step (by omega) hv P ℓ i hjn
  dsimp at hstR
  simp_rw [show gapIdxOfPos ℓ.1 j.val = kg from rfl] at hstR
  rw [if_neg (by omega)] at hstR
  have hstL := expandCol_horiz_step (by omega) hv P ℓ i (j := j.val - 1) (by omega)
  dsimp at hstL
  simp_rw [hkg_prev] at hstL
  have hjj : (⟨(j.val - 1) + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  rw [hjj] at hstL
  have hps := posOf_succ ℓ.1 hkg_lt
  have hℓpos : ℓ.1 ⟨kg, hkg_lt⟩ ≠ 0 := by omega
  have huni : (⟨kg, hkg_lt⟩ : Fin (v - 1)) ∈ unifCols P.1 := by
    by_contra hnot'; exact hℓpos (ℓ.2.1 _ hnot')
  have hslope_eq : expandCol (by omega) hv P ℓ (i, j) - expandCol (by omega) hv P ℓ (i, ⟨j.val - 1, by omega⟩) =
      colSlope (by omega) P.1 ⟨kg, hkg_lt⟩ := by
    split_ifs at hstL
    · rw [hstL]; exact unifCol_step (by omega) huni i
    · exact hstL
  have hpm := colSlope_pm1 (by omega) P.2.1 ⟨kg, hkg_lt⟩
  rintro (hmin | hmax)
  · have h1 := hmin (i, ⟨j.val + 1, hjn⟩) (adj1_mk_col i j.isLt hjn (Or.inl rfl))
    have h2 := hmin (i, ⟨j.val - 1, by omega⟩) (adj1_mk_col i j.isLt (by omega) (Or.inr (by omega)))
    omega
  · have h1 := hmax (i, ⟨j.val + 1, hjn⟩) (adj1_mk_col i j.isLt hjn (Or.inl rfl))
    have h2 := hmax (i, ⟨j.val - 1, by omega⟩) (adj1_mk_col i j.isLt (by omega) (Or.inr (by omega)))
    omega

private lemma expandCol_occCols_and_cnt {d m v n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) :
    occCols (expandCol (by omega) hv P ℓ) =
      Finset.univ.image (fun k : Fin v => (⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩ : Fin n)) ∧
    extCnt (expandCol (by omega) hv P ℓ) = d := by
  let h := expandCol (by omega) hv P ℓ
  let f : Fin v → Fin n := fun k => ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩
  have hf_inj : Function.Injective f := fun k1 k2 heq => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
    · have := posOf_mono_lt ℓ.1 hlt k2.isLt; have := congr_arg Fin.val heq; dsimp [f] at this; omega
    · have := posOf_mono_lt ℓ.1 hgt k1.isLt; have := congr_arg Fin.val heq; dsimp [f] at this; omega
  have hcol_at : ∀ k : Fin v, colExt h (f k) = colExt P.1 k := by
    intro k; ext i
    simp only [colExt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact expandCol_isExt_at_pos hm hv P ℓ i k
  have hocc : occCols h = Finset.univ.image f := by
    ext j; simp only [occCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hpos
      by_contra hnot; push Not at hnot
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact expandCol_no_ext_outside_pos hm hv P ℓ i j (fun k hk => hnot k (Fin.ext hk))
        (Finset.mem_filter.mp hi).2
    · rintro ⟨k, rfl⟩
      rw [hcol_at k]; exact P.2.2.1 k
  refine ⟨hocc, ?_⟩
  rw [extCnt_eq_sum_cols]
  calc ∑ j : Fin n, (colExt h j).card
      = ∑ j ∈ occCols h, (colExt h j).card := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj; simp only [occCols, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
    _ = ∑ k : Fin v, (colExt h (f k)).card := by
          rw [hocc, Finset.sum_image (fun a _ b _ heq => hf_inj heq)]
    _ = ∑ k : Fin v, (colExt P.1 k).card := Finset.sum_congr rfl fun k _ => by rw [hcol_at k]
    _ = extCnt P.1 := (extCnt_eq_sum_cols P.1).symm
    _ = d := P.2.2.2

/-- Key invariance 1: `expandCol` preserves uniform rows. -/
private lemma expandCol_unifRows_eq {d m v n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) :
    unifRows (expandCol (by omega) hv P ℓ) = unifRows P.1 := by
  ext s; simp only [unifRows, Finset.mem_filter, Finset.mem_univ, true_and, isUnifRow]
  constructor
  · intro H k1 k2
    have h1 := H ⟨posOf ℓ.1 k1.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k1⟩
      ⟨posOf ℓ.1 k2.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k2⟩
    rw [expandCol_at_pos (by omega) hv P ℓ _ k1, expandCol_at_pos (by omega) hv P ℓ _ k1,
      expandCol_at_pos (by omega) hv P ℓ _ k2, expandCol_at_pos (by omega) hv P ℓ _ k2] at h1
    omega
  · intro H j1 j2
    have vd1 := expandCol_vert_diff (by omega) hv P ℓ ⟨s.val + 1, by omega⟩ ⟨s.val, by omega⟩ j1
    have vd2 := expandCol_vert_diff (by omega) hv P ℓ ⟨s.val + 1, by omega⟩ ⟨s.val, by omega⟩ j2
    dsimp at vd1 vd2
    rw [vd1, vd2]
    exact H _ _

/-- Key invariance 2: `expandCol` preserves the number of extrema in every row. -/
private lemma expandCol_rowExt_card_eq {d m v n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) (i : Fin m) :
    (rowExt (expandCol (by omega) hv P ℓ) i).card = (rowExt P.1 i).card := by
  let f : Fin v → Fin n := fun k => ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩
  symm
  refine Finset.card_bij (fun k _ => f k) ?_ ?_ ?_
  · intro k hk; simp only [rowExt, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (expandCol_isExt_at_pos hm hv P ℓ i k).mpr hk
  · intro k1 _ k2 _ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
    · have := posOf_mono_lt ℓ.1 hlt k2.isLt; have := congr_arg Fin.val heq; dsimp [f] at this; omega
    · have := posOf_mono_lt ℓ.1 hgt k1.isLt; have := congr_arg Fin.val heq; dsimp [f] at this; omega
  · intro j hj; simp only [rowExt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hex : ∃ k : Fin v, posOf ℓ.1 k.val = j.val := by
      by_contra hnot; push Not at hnot
      exact expandCol_no_ext_outside_pos hm hv P ℓ i j hnot hj
    obtain ⟨k, hk⟩ := hex
    have hfk : f k = j := Fin.ext hk
    refine ⟨k, ?_, hfk⟩
    simp only [rowExt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hfk] at hj
    exact (expandCol_isExt_at_pos hm hv P ℓ i k).mp hj

-- Compression inverse
private def embOf {m n v : ℕ} (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v) :
    Fin v ↪o Fin n :=
  (occCols h).orderEmbOfFin hv_eq

private lemma emb_endpoints {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hv_eq : (occCols h).card = v) :
    (embOf h hv_eq ⟨0, by omega⟩).val = 0 ∧
    (embOf h hv_eq ⟨v - 1, by omega⟩).val = n - 1 := by
  have h0_mem : ⟨0, by omega⟩ ∈ occCols h :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (left_boundary_ext_and_unif hm hn hh).1⟩
  have hl_mem : ⟨n - 1, by omega⟩ ∈ occCols h :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (right_boundary_ext_and_unif hm hn hh).1⟩
  have h0_r : (⟨0, by omega⟩ : Fin n) ∈ Set.range (embOf h hv_eq) := by
    unfold embOf; rw [Finset.range_orderEmbOfFin]; exact h0_mem
  have hl_r : (⟨n - 1, by omega⟩ : Fin n) ∈ Set.range (embOf h hv_eq) := by
    unfold embOf; rw [Finset.range_orderEmbOfFin]; exact hl_mem
  obtain ⟨k0, hk0⟩ := h0_r
  obtain ⟨kl, hkl⟩ := hl_r
  constructor
  · have := (embOf h hv_eq).monotone (show (⟨0, by omega⟩ : Fin v) ≤ k0 from Nat.zero_le k0.val)
    rw [hk0] at this; exact Nat.eq_zero_of_le_zero this
  · have := (embOf h hv_eq).monotone (show kl ≤ (⟨v - 1, by omega⟩ : Fin v) from by
      change kl.val ≤ v - 1; omega)
    rw [hkl] at this; have hlt := (embOf h hv_eq ⟨v - 1, by omega⟩).isLt; change n - 1 ≤ _ at this; omega

private def compLen {m n v : ℕ} (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v)
    (t : Fin (v - 1)) : ℕ :=
  (embOf h hv_eq ⟨t.val + 1, by omega⟩).val - (embOf h hv_eq ⟨t.val, by omega⟩).val - 1

private lemma posOf_compLen {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hv_eq : (occCols h).card = v) :
    ∀ k : Fin v, posOf (compLen h hv_eq) k.val = (embOf h hv_eq k).val := by
  intro k; obtain ⟨kval, hk⟩ := k
  induction kval with
  | zero =>
    rw [posOf_zero, (emb_endpoints hm hn hv hh hv_eq).1]
  | succ k ih =>
    have hlt := (embOf h hv_eq).strictMono (show (⟨k, by omega⟩ : Fin v) < ⟨k + 1, hk⟩ from by
      change k < k + 1; omega)
    rw [posOf_succ _ (by omega), ih (by omega)]
    unfold compLen; dsimp; omega

private lemma compLen_sum {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hv_eq : (occCols h).card = v) :
    (∑ t : Fin (v - 1), compLen h hv_eq t) + v = n := by
  have hp := posOf_compLen hm hn hv hh hv_eq ⟨v - 1, by omega⟩
  rw [(emb_endpoints hm hn hv hh hv_eq).2] at hp
  unfold posOf at hp
  have hall : (Finset.univ.filter fun t : Fin (v - 1) => t.val < v - 1) = Finset.univ := by
    ext t; simp
  rw [hall, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hp
  omega

private lemma compress_gap_const {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hv_eq : (occCols h).card = v)
    (t : Fin (v - 1)) :
    let e := embOf h hv_eq
    let j0 := (e ⟨t.val, by omega⟩).val
    let j1 := (e ⟨t.val + 1, by omega⟩).val
    0 < compLen h hv_eq t →
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ (i : Fin m) (j : ℕ), j0 ≤ j → ∀ hjb : j < j1,
        h (i, ⟨j + 1, by have hlt' := (e ⟨t.val + 1, by omega⟩).isLt; exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjb) hlt'⟩) -
          h (i, ⟨j, by have hlt' := (e ⟨t.val + 1, by omega⟩).isLt; exact Nat.lt_trans hjb hlt'⟩) = σ := by
  intro e j0 j1 hpos
  have hj1lt : j1 < n := (e ⟨t.val + 1, by omega⟩).isLt
  have hj0lt : j0 < n := (e ⟨t.val, by omega⟩).isLt
  have hlt : j0 < j1 := by unfold compLen at hpos; change j1 - j0 - 1 > 0 at hpos; omega
  have hgap_pos : 0 < j1 - j0 - 1 := by unfold compLen at hpos; exact hpos
  have hno_occ : ∀ j : ℕ, j0 < j → ∀ hjb : j < j1, (colExt h ⟨j, Nat.lt_trans hjb hj1lt⟩).card = 0 := by
    intro j hja hjb
    by_contra hne0
    have hmem : (⟨j, by omega⟩ : Fin n) ∈ occCols h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩
    have hr : (⟨j, by omega⟩ : Fin n) ∈ Set.range e := by
      dsimp [e, embOf]; rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨r, hr⟩ := hr
    have h1 : t.val < r.val := by
      by_contra hge
      have := e.monotone (show r ≤ ⟨t.val, by omega⟩ from by change r.val ≤ t.val; omega)
      rw [hr] at this; change j ≤ j0 at this; omega
    have h2 : r.val < t.val + 1 := by
      by_contra hge
      have := e.monotone (show (⟨t.val + 1, by omega⟩ : Fin v) ≤ r from by
        change t.val + 1 ≤ r.val; omega)
      rw [hr] at this; change j1 ≤ j at this; omega
    omega
  have hn3 : 3 ≤ n := by omega
  let σ : ℤ := h (⟨0, by omega⟩, ⟨j0 + 1, by omega⟩) - h (⟨0, by omega⟩, ⟨j0, by omega⟩)
  have hσ_pm : σ = 1 ∨ σ = -1 := by
    have := nh_step_col hh ⟨0, by omega⟩ (j := j0) (by omega); dsimp [σ]; omega
  refine ⟨σ, hσ_pm, fun i j hja hjb => ?_⟩
  have hstep_eq : ∀ k : ℕ, j0 ≤ k → ∀ hkb : k < j1,
      h (i, ⟨k + 1, by omega⟩) - h (i, ⟨k, by omega⟩) =
      h (⟨0, by omega⟩, ⟨k + 1, by omega⟩) - h (⟨0, by omega⟩, ⟨k, by omega⟩) := by
    intro k hka hkb
    by_cases hke : k = j0
    · subst hke
      have hf := frozen_interior_col hm hn3 hh (j0 + 1) (by omega) (by omega)
        (hno_occ (j0 + 1) (by omega) (by omega))
      have hsub : (⟨j0 + 1 - 1, by omega⟩ : Fin n) = ⟨j0, by omega⟩ := Fin.ext (Nat.add_sub_cancel j0 1)
      have h1 := hf.1 i ⟨0, by omega⟩; rw [hsub] at h1; exact h1
    · have hf := frozen_interior_col hm hn3 hh k (by omega) (by omega) (hno_occ k (by omega) hkb)
      have h1 := hf.2 i
      have h2 := hf.2 ⟨0, by omega⟩
      have h3 := hf.1 i ⟨0, by omega⟩
      linarith
  have hconst_j : ∀ k : ℕ, j0 ≤ k → ∀ hkb : k < j1,
      h (⟨0, by omega⟩, ⟨k + 1, by omega⟩) - h (⟨0, by omega⟩, ⟨k, by omega⟩) = σ := by
    intro k; induction k with
    | zero =>
      intro hka hkb
      have hj0eq : j0 = 0 := by omega
      have hfeq1 : (⟨0 + 1, by omega⟩ : Fin n) = ⟨j0 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hfeq0 : (⟨0, by omega⟩ : Fin n) = ⟨j0, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hfeq1, hfeq0]; rfl
    | succ k ih =>
      intro hka hkb
      by_cases hke : j0 = k + 1
      · have hfeq1 : (⟨k + 1 + 1, by omega⟩ : Fin n) = ⟨j0 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hfeq0 : (⟨k + 1, by omega⟩ : Fin n) = ⟨j0, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hfeq1, hfeq0]; rfl
      · have hf := frozen_interior_col hm hn3 hh (k + 1) (by omega) (by omega)
          (hno_occ (k + 1) (by omega) hkb)
        have h2 := hf.2 ⟨0, by omega⟩
        have hsub : (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (Nat.add_sub_cancel k 1)
        simp only [hsub] at h2
        rw [h2, ih (by omega) (by omega)]
  rw [hstep_eq j hja hjb, hconst_j j hja hjb]

private def compOffset {m n v : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v) (k : ℕ) : ℤ :=
  ∑ t ∈ Finset.univ.filter fun t : Fin (v - 1) => t.val < k,
    let j0 := (embOf h hv_eq ⟨t.val, by omega⟩).val
    (compLen h hv_eq t : ℤ) *
      (h (⟨0, hm⟩, ⟨min (j0 + 1) (n - 1), by omega⟩) - h (⟨0, hm⟩, ⟨j0, (embOf h hv_eq ⟨t.val, by omega⟩).isLt⟩))

private lemma compOffset_zero {m n v : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v) :
    compOffset hm hn h hv_eq 0 = 0 := by
  simp [compOffset]

private lemma compOffset_succ {m n v : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v) {k : ℕ} (hk : k < v - 1) :
    compOffset hm hn h hv_eq (k + 1) = compOffset hm hn h hv_eq k +
      let j0 := (embOf h hv_eq ⟨k, by omega⟩).val
      (compLen h hv_eq ⟨k, hk⟩ : ℤ) *
        (h (⟨0, hm⟩, ⟨min (j0 + 1) (n - 1), by omega⟩) - h (⟨0, hm⟩, ⟨j0, (embOf h hv_eq ⟨k, by omega⟩).isLt⟩)) := by
  unfold compOffset
  have hfilt : (Finset.univ.filter fun t : Fin (v - 1) => t.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin (v - 1) => t.val < k) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt; by_cases he : t.val = k
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hlt
  have hnot : (⟨k, hk⟩ : Fin (v - 1)) ∉ Finset.univ.filter (fun t : Fin (v - 1) => t.val < k) := by
    simp
  rw [hfilt, Finset.sum_insert hnot]; ring

private def compRaw {m n v : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v) (u : Fin m × Fin v) : ℤ :=
  h (u.1, embOf h hv_eq u.2) - compOffset hm hn h hv_eq u.2.val

private lemma compRaw_horiz_step {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hv_eq : (occCols h).card = v)
    (i : Fin m) (t : Fin (v - 1)) :
    let j0 := (embOf h hv_eq ⟨t.val, by omega⟩).val
    let j0lt := (embOf h hv_eq ⟨t.val, by omega⟩).isLt
    let j1lt : j0 + 1 < n := by
      have := (embOf h hv_eq).strictMono (show (⟨t.val, by omega⟩ : Fin v) < ⟨t.val + 1, by omega⟩ from by
        change t.val < t.val + 1; omega)
      have := (embOf h hv_eq ⟨t.val + 1, by omega⟩).isLt; omega
    compRaw (by omega) hn h hv_eq (i, ⟨t.val + 1, by omega⟩) -
      compRaw (by omega) hn h hv_eq (i, ⟨t.val, by omega⟩) =
      h (i, ⟨j0 + 1, j1lt⟩) - h (i, ⟨j0, j0lt⟩) := by
  intro j0 j0lt j1lt
  unfold compRaw
  rw [compOffset_succ (by omega) hn h hv_eq t.isLt]
  have hmin : min (j0 + 1) (n - 1) = j0 + 1 := by omega
  by_cases h0 : compLen h hv_eq t = 0
  · have hstep1 : (embOf h hv_eq ⟨t.val + 1, by omega⟩).val = j0 + 1 := by
      have hlt := (embOf h hv_eq).strictMono (show (⟨t.val, by omega⟩ : Fin v) < ⟨t.val + 1, by omega⟩ from by
        change t.val < t.val + 1; omega)
      unfold compLen at h0; change (embOf h hv_eq ⟨t.val + 1, by omega⟩).val - j0 - 1 = 0 at h0; omega
    have heq : embOf h hv_eq ⟨t.val + 1, by omega⟩ = ⟨j0 + 1, j1lt⟩ := Fin.ext hstep1
    rw [h0, heq]; simp; ring
  · have hpos : 0 < compLen h hv_eq t := by omega
    obtain ⟨σ, _, hconst⟩ := compress_gap_const hm hn hh hv_eq t hpos
    have htele : ∀ (d : ℕ), ∀ hd : j0 + d ≤ (embOf h hv_eq ⟨t.val + 1, by omega⟩).val,
        h (i, ⟨j0 + d, by have := (embOf h hv_eq ⟨t.val + 1, by omega⟩).isLt; omega⟩) -
          h (i, ⟨j0, j0lt⟩) = (d : ℤ) * σ := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hconst i (j0 + d) (by omega) (by omega)
        have hstep_eq : h (i, ⟨j0 + (d + 1), by have := (embOf h hv_eq ⟨t.val + 1, by omega⟩).isLt; omega⟩) -
          h (i, ⟨j0 + d, by have := (embOf h hv_eq ⟨t.val + 1, by omega⟩).isLt; omega⟩) = σ := h2
        have h1' : h (i, ⟨j0 + d, by have := (embOf h hv_eq ⟨t.val + 1, by omega⟩).isLt; omega⟩) - h (i, ⟨j0, j0lt⟩) = (d : ℤ) * σ := h1
        push_cast; linarith
    have hlen_eq : (embOf h hv_eq ⟨t.val + 1, by omega⟩).val = j0 + (compLen h hv_eq t + 1) := by
      have hlt := (embOf h hv_eq).strictMono (show (⟨t.val, by omega⟩ : Fin v) < ⟨t.val + 1, by omega⟩ from by
        change t.val < t.val + 1; omega)
      unfold compLen; dsimp [j0]; omega
    have htot := htele (compLen h hv_eq t + 1) (by omega)
    have hfeq : (⟨j0 + (compLen h hv_eq t + 1), by
        have := (embOf h hv_eq ⟨t.val + 1, by omega⟩).isLt; omega⟩ : Fin n) =
        embOf h hv_eq ⟨t.val + 1, by omega⟩ := Fin.ext hlen_eq.symm
    rw [hfeq] at htot
    have hsig0 := hconst ⟨0, by omega⟩ j0 le_rfl (by omega)
    have hsigi := hconst i j0 le_rfl (by omega)


    have htot' : h (i, embOf h hv_eq ⟨t.val + 1, by omega⟩) - h (i, ⟨j0, j0lt⟩) = ((compLen h hv_eq t : ℤ) + 1) * σ := by
      push_cast at htot; exact htot
    have h0' : h (i, embOf h hv_eq ⟨t.val, by omega⟩) = h (i, ⟨j0, j0lt⟩) := rfl
    have hfeq0' : (⟨min ((embOf h hv_eq ⟨t.val, by omega⟩).val + 1) (n - 1), by omega⟩ : Fin n) = ⟨j0 + 1, j1lt⟩ := Fin.ext hmin
    simp_rw [hfeq0']
    have hsig0' : h (⟨0, by omega⟩, ⟨j0 + 1, j1lt⟩) - h (⟨0, by omega⟩, ⟨j0, j0lt⟩) = σ := hsig0
    rw [hsig0']
    have hgoal : h (i, embOf h hv_eq ⟨t.val + 1, by omega⟩) - compOffset (by omega) hn h hv_eq t.val -
        (compLen h hv_eq t : ℤ) * σ -
        (h (i, embOf h hv_eq ⟨t.val, by omega⟩) - compOffset (by omega) hn h hv_eq t.val) = σ := by
      rw [h0']; linarith [htot']
    rw [hsigi]; linarith [hgoal]

private lemma compRaw_vert_diff {m n v : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v) (i1 i2 : Fin m) (k : Fin v) :
    compRaw hm hn h hv_eq (i1, k) - compRaw hm hn h hv_eq (i2, k) =
      h (i1, embOf h hv_eq k) - h (i2, embOf h hv_eq k) := by
  unfold compRaw; ring

private lemma compRaw_isNH {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hv_eq : (occCols h).card = v) :
    IsNH (compRaw (by omega) hn h hv_eq) := by
  refine ⟨fun u hu => ?_, fun u v' huv => ?_⟩
  · have h0 : u = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [h0]; unfold compRaw; rw [compOffset_zero, sub_zero]
    exact hh.1 _ (by dsimp; have := (emb_endpoints hm hn hv hh hv_eq).1; omega)
  · rcases adj1_cases huv with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · rcases hc with hc1 | hc2
      · have hst := compRaw_horiz_step hm hn hh hv_eq u.1 ⟨u.2.val, by omega⟩
        have hveq : v' = (u.1, ⟨u.2.val + 1, by omega⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
        rw [hveq]; dsimp at hst
        rw [show compRaw (by omega) hn h hv_eq (u.1, u.2) - compRaw (by omega) hn h hv_eq (u.1, ⟨u.2.val + 1, by omega⟩) =
          -(compRaw (by omega) hn h hv_eq (u.1, ⟨u.2.val + 1, by omega⟩) - compRaw (by omega) hn h hv_eq (u.1, u.2)) by ring, hst]
        have hne := hh.2 (u.1, ⟨(embOf h hv_eq u.2).val, (embOf h hv_eq u.2).isLt⟩)
          (u.1, ⟨(embOf h hv_eq u.2).val + 1, by
            have := (embOf h hv_eq).strictMono (show u.2 < ⟨u.2.val + 1, by omega⟩ from by
              change u.2.val < u.2.val + 1; omega)
            have := (embOf h hv_eq ⟨u.2.val + 1, by omega⟩).isLt; omega⟩)
          (adj1_mk_col u.1 _ _ (Or.inl rfl))
        change (h (u.1, ⟨(embOf h hv_eq u.2).val, _⟩) - h (u.1, ⟨(embOf h hv_eq u.2).val + 1, _⟩)).natAbs = 1 at hne
        exact (by rwa [show -(h (u.1, ⟨(embOf h hv_eq u.2).val + 1, _⟩) - h (u.1, ⟨(embOf h hv_eq u.2).val, _⟩)) =
          h (u.1, ⟨(embOf h hv_eq u.2).val, _⟩) - h (u.1, ⟨(embOf h hv_eq u.2).val + 1, _⟩) by ring])
      · have hst := compRaw_horiz_step hm hn hh hv_eq v'.1 ⟨v'.2.val, by omega⟩
        have hueq : u = (v'.1, ⟨v'.2.val + 1, by omega⟩) := Prod.ext hr (Fin.ext hc2.symm)
        rw [hueq]; dsimp at hst
        rw [hst]
        have hne := hh.2 (v'.1, ⟨(embOf h hv_eq v'.2).val, (embOf h hv_eq v'.2).isLt⟩)
          (v'.1, ⟨(embOf h hv_eq v'.2).val + 1, by
            have := (embOf h hv_eq).strictMono (show v'.2 < ⟨v'.2.val + 1, by omega⟩ from by
              change v'.2.val < v'.2.val + 1; omega)
            have := (embOf h hv_eq ⟨v'.2.val + 1, by omega⟩).isLt; omega⟩)
          (adj1_mk_col v'.1 _ _ (Or.inl rfl))
        have hcomm : (h (v'.1, ⟨(embOf h hv_eq v'.2).val + 1, by have := (embOf h hv_eq).strictMono (show v'.2 < ⟨v'.2.val + 1, by omega⟩ from by change v'.2.val < v'.2.val + 1; omega); have := (embOf h hv_eq ⟨v'.2.val + 1, by omega⟩).isLt; omega⟩) - h (v'.1, ⟨(embOf h hv_eq v'.2).val, (embOf h hv_eq v'.2).isLt⟩)).natAbs = (h (v'.1, ⟨(embOf h hv_eq v'.2).val, (embOf h hv_eq v'.2).isLt⟩) - h (v'.1, ⟨(embOf h hv_eq v'.2).val + 1, by have := (embOf h hv_eq).strictMono (show v'.2 < ⟨v'.2.val + 1, by omega⟩ from by change v'.2.val < v'.2.val + 1; omega); have := (embOf h hv_eq ⟨v'.2.val + 1, by omega⟩).isLt; omega⟩)).natAbs := by omega
        rw [hcomm]; exact hne
    · have hv' := compRaw_vert_diff (by omega) hn h hv_eq u.1 v'.1 u.2
      have hveq : v' = (v'.1, u.2) := Prod.ext rfl hc.symm
      rw [hveq]
      rw [hv']
      exact hh.2 _ _ (adj1_mk_row u.1.isLt v'.1.isLt _ hr)

private lemma compRaw_isExt_iff {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hv_eq : (occCols h).card = v)
    (i : Fin m) (k : Fin v) :
    isExt (compRaw (by omega) hn h hv_eq) (i, k) ↔ isExt h (i, embOf h hv_eq k) := by
  let P := compRaw (by omega) hn h hv_eq
  let e := embOf h hv_eq
  let j := (e k).val
  have hjn : j < n := (e k).isLt
  have hright : ∀ (hk : k.val + 1 < v),
      P (i, ⟨k.val + 1, hk⟩) - P (i, k) =
      h (i, ⟨j + 1, by
        have := e.strictMono (show k < ⟨k.val + 1, hk⟩ from by change k.val < k.val + 1; omega)
        have := (e ⟨k.val + 1, hk⟩).isLt; omega⟩) - h (i, ⟨j, hjn⟩) := fun hk =>
    compRaw_horiz_step hm hn hh hv_eq i ⟨k.val, by omega⟩
  have hleft : ∀ (hk : 0 < k.val),
      P (i, k) - P (i, ⟨k.val - 1, by omega⟩) =
      h (i, ⟨j, hjn⟩) - h (i, ⟨j - 1, by
        have := e.strictMono (show (⟨k.val - 1, by omega⟩ : Fin v) < k from by
          change k.val - 1 < k.val; omega); omega⟩) := by
    intro hk
    have hst := compRaw_horiz_step hm hn hh hv_eq i ⟨k.val - 1, by omega⟩
    dsimp at hst
    have hke : (⟨k.val - 1 + 1, by omega⟩ : Fin v) = k := Fin.ext (by dsimp; omega)
    simp only [hke] at hst
    rw [hst]
    by_cases h0 : compLen h hv_eq ⟨k.val - 1, by omega⟩ = 0
    · have hj_eq : j = (e ⟨k.val - 1, by omega⟩).val + 1 := by
        have hlt := e.strictMono (show (⟨k.val - 1, by omega⟩ : Fin v) < k from by
          change k.val - 1 < k.val; omega)
        unfold compLen at h0; dsimp at h0
        have he1 : (⟨k.val - 1 + 1, by omega⟩ : Fin v) = k := Fin.ext (Nat.sub_add_cancel hk)
        change (e ⟨k.val - 1 + 1, by omega⟩).val - (e ⟨k.val - 1, by omega⟩).val - 1 = 0 at h0
        rw [he1] at h0; omega
      have h1 : (⟨(e ⟨k.val - 1, by omega⟩).val + 1, by omega⟩ : Fin n) = ⟨j, hjn⟩ := Fin.ext hj_eq.symm
      have h2 : e ⟨k.val - 1, by omega⟩ = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1]; congr 1; exact congr_arg (fun z => h (i, z)) h2
    · obtain ⟨σ, _, hconst⟩ := compress_gap_const hm hn hh hv_eq ⟨k.val - 1, by omega⟩ (by omega)
      have hlt := e.strictMono (show (⟨k.val - 1, by omega⟩ : Fin v) < k from by
        change k.val - 1 < k.val; omega)
      have he1 : (⟨k.val - 1 + 1, by omega⟩ : Fin v) = k := Fin.ext (Nat.sub_add_cancel hk)
      have hlt_j : (e ⟨k.val - 1, by omega⟩).val < j := hlt
      have hlen_pos : 0 < (e k).val - (e ⟨k.val - 1, by omega⟩).val - 1 := by
        have hlen := (show 0 < compLen h hv_eq ⟨k.val - 1, by omega⟩ by omega)
        unfold compLen at hlen; dsimp at hlen; rw [he1] at hlen; exact hlen
      have hj1_lt : (e ⟨k.val - 1, by omega⟩).val < (e ⟨k.val - 1 + 1, by omega⟩).val := by
        rw [he1]; exact hlt_j
      have hjm1_lt : j - 1 < (e ⟨k.val - 1 + 1, by omega⟩).val := by
        rw [he1]; change j - 1 < j; omega
      have hjm1_ge : (e ⟨k.val - 1, by omega⟩).val ≤ j - 1 := by omega
      have ha := hconst i (e ⟨k.val - 1, by omega⟩).val le_rfl hj1_lt
      have hb := hconst i (j - 1) hjm1_ge hjm1_lt
      have hjb : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, hjn⟩ := Fin.ext (by dsimp; omega)
      rw [hjb] at hb; linarith
  have hvert : ∀ i' : Fin m, P (i', k) - P (i, k) = h (i', e k) - h (i, e k) :=
    fun i' => compRaw_vert_diff (by omega) hn h hv_eq i' i k
  have hmin : isMin P (i, k) ↔ isMin h (i, e k) := by
    constructor
    · intro hm' w hw
      rcases adj1_cases hw with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · dsimp at hc; rcases hc with hc1 | hc2
        · have hk1 : k.val + 1 < v := by
            by_contra hge
            have : k = ⟨v - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have he : (e k).val = n - 1 := by rw [this]; exact (emb_endpoints hm hn hv hh hv_eq).2
            change (e k).val + 1 = w.2.val at hc1; have := w.2.isLt; omega
          have h3 := hm' (i, ⟨k.val + 1, hk1⟩) (adj1_mk_col i k.isLt hk1 (Or.inl rfl))
          have hr' := hright hk1
          have hweq : w = (i, ⟨j + 1, by omega⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
          rw [hweq]; linarith
        · have hk1 : 0 < k.val := by
            by_contra h0
            have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have he : (e k).val = 0 := by rw [this]; exact (emb_endpoints hm hn hv hh hv_eq).1
            change w.2.val + 1 = (e k).val at hc2; omega
          have h3 := hm' (i, ⟨k.val - 1, by omega⟩) (adj1_mk_col i k.isLt (by omega) (Or.inr (by omega)))
          have hl' := hleft hk1
          have hweq : w = (i, ⟨j - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          rw [hweq]; linarith
      · have h3 := hm' (w.1, k) (adj1_mk_row i.isLt w.1.isLt k hr)
        have hv' := hvert w.1
        have hweq : w = (w.1, e k) := Prod.ext rfl hc.symm
        rw [hweq]; linarith
    · intro hm' w hw
      rcases adj1_cases hw with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · dsimp at hc; rcases hc with hc1 | hc2
        · have hk1 : k.val + 1 < v := by have := w.2.isLt; omega
          have hlt := e.strictMono (show k < ⟨k.val + 1, hk1⟩ from by change k.val < k.val + 1; omega)
          have hjn1 : j + 1 < n := by have := (e ⟨k.val + 1, hk1⟩).isLt; dsimp [j]; omega
          have h3 := hm' (i, ⟨j + 1, hjn1⟩) (adj1_mk_col i hjn hjn1 (Or.inl rfl))
          have hr' := hright hk1
          have hweq : w = (i, ⟨k.val + 1, hk1⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
          rw [hweq]; linarith
        · have hk1 : 0 < k.val := by omega
          have hlt := e.strictMono (show (⟨k.val - 1, by omega⟩ : Fin v) < k from by
            change k.val - 1 < k.val; omega)
          have h3 := hm' (i, ⟨j - 1, by omega⟩) (adj1_mk_col i hjn (by omega) (Or.inr (by omega)))
          have hl' := hleft hk1
          have hweq : w = (i, ⟨k.val - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          rw [hweq]; linarith
      · have h3 := hm' (w.1, e k) (adj1_mk_row i.isLt w.1.isLt (e k) hr)
        have hv' := hvert w.1
        have hweq : w = (w.1, k) := Prod.ext rfl hc.symm
        rw [hweq]; linarith
  have hmax : isMax P (i, k) ↔ isMax h (i, e k) := by
    constructor
    · intro hm' w hw
      rcases adj1_cases hw with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · dsimp at hc; rcases hc with hc1 | hc2
        · have hk1 : k.val + 1 < v := by
            by_contra hge
            have : k = ⟨v - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have he : (e k).val = n - 1 := by rw [this]; exact (emb_endpoints hm hn hv hh hv_eq).2
            change (e k).val + 1 = w.2.val at hc1; have := w.2.isLt; omega
          have h3 := hm' (i, ⟨k.val + 1, hk1⟩) (adj1_mk_col i k.isLt hk1 (Or.inl rfl))
          have hr' := hright hk1
          have hweq : w = (i, ⟨j + 1, by omega⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
          rw [hweq]; linarith
        · have hk1 : 0 < k.val := by
            by_contra h0
            have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have he : (e k).val = 0 := by rw [this]; exact (emb_endpoints hm hn hv hh hv_eq).1
            change w.2.val + 1 = (e k).val at hc2; omega
          have h3 := hm' (i, ⟨k.val - 1, by omega⟩) (adj1_mk_col i k.isLt (by omega) (Or.inr (by omega)))
          have hl' := hleft hk1
          have hweq : w = (i, ⟨j - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          rw [hweq]; linarith
      · have h3 := hm' (w.1, k) (adj1_mk_row i.isLt w.1.isLt k hr)
        have hv' := hvert w.1
        have hweq : w = (w.1, e k) := Prod.ext rfl hc.symm
        rw [hweq]; linarith
    · intro hm' w hw
      rcases adj1_cases hw with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · dsimp at hc; rcases hc with hc1 | hc2
        · have hk1 : k.val + 1 < v := by have := w.2.isLt; omega
          have hlt := e.strictMono (show k < ⟨k.val + 1, hk1⟩ from by change k.val < k.val + 1; omega)
          have hjn1 : j + 1 < n := by have := (e ⟨k.val + 1, hk1⟩).isLt; dsimp [j]; omega
          have h3 := hm' (i, ⟨j + 1, hjn1⟩) (adj1_mk_col i hjn hjn1 (Or.inl rfl))
          have hr' := hright hk1
          have hweq : w = (i, ⟨k.val + 1, hk1⟩) := Prod.ext hr.symm (Fin.ext hc1.symm)
          rw [hweq]; linarith
        · have hk1 : 0 < k.val := by omega
          have hlt := e.strictMono (show (⟨k.val - 1, by omega⟩ : Fin v) < k from by
            change k.val - 1 < k.val; omega)
          have h3 := hm' (i, ⟨j - 1, by omega⟩) (adj1_mk_col i hjn (by omega) (Or.inr (by omega)))
          have hl' := hleft hk1
          have hweq : w = (i, ⟨k.val - 1, by omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
          rw [hweq]; linarith
      · have h3 := hm' (w.1, e k) (adj1_mk_row i.isLt w.1.isLt (e k) hr)
        have hv' := hvert w.1
        have hweq : w = (w.1, k) := Prod.ext rfl hc.symm
        rw [hweq]; linarith
  unfold isExt; rw [hmin, hmax]

private lemma compRaw_isPrimCol {d m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hd : extCnt h = d) (hv_eq : (occCols h).card = v) :
    IsPrimCol d (compRaw (by omega) hn h hv_eq) := by
  have hcol : ∀ k : Fin v, colExt (compRaw (by omega) hn h hv_eq) k = colExt h (embOf h hv_eq k) := by
    intro k; ext i; simp [colExt, compRaw_isExt_iff hm hn hv hh hv_eq i k]
  refine ⟨compRaw_isNH hm hn hv hh hv_eq, fun k => ?_, ?_⟩
  · rw [hcol k]
    have hmem : embOf h hv_eq k ∈ occCols h := (occCols h).orderEmbOfFin_mem hv_eq k
    exact (Finset.mem_filter.mp hmem).2
  · rw [extCnt_eq_sum_cols, ← hd, extCnt_eq_sum_cols]
    calc ∑ k : Fin v, (colExt (compRaw (by omega) hn h hv_eq) k).card
        = ∑ k : Fin v, (colExt h (embOf h hv_eq k)).card :=
            Finset.sum_congr rfl fun k _ => by rw [hcol k]
      _ = ∑ j ∈ occCols h, (colExt h j).card := by
            rw [← Finset.sum_image (f := fun j => (colExt h j).card) (fun a _ b _ heq => (embOf h hv_eq).injective heq)]
            congr 1; ext j; constructor
            · intro hj; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
              exact (occCols h).orderEmbOfFin_mem hv_eq k
            · intro hj
              have hr : j ∈ Set.range (embOf h hv_eq) := by
                unfold embOf; rw [Finset.range_orderEmbOfFin]; exact hj
              obtain ⟨k, rfl⟩ := hr
              exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      _ = ∑ j : Fin n, (colExt h j).card := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj; simp only [occCols, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega

private lemma compLen_supp {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hv_eq : (occCols h).card = v)
    (t : Fin (v - 1)) (hnot : t ∉ unifCols (compRaw (by omega) hn h hv_eq)) :
    compLen h hv_eq t = 0 := by
  by_contra hne
  obtain ⟨σ, _, hconst⟩ := compress_gap_const hm hn hh hv_eq t (by omega)
  have huni : t ∈ unifCols (compRaw (by omega) hn h hv_eq) := by
    simp only [unifCols, Finset.mem_filter, Finset.mem_univ, true_and, isUnifCol]
    intro i1 i2
    rw [compRaw_horiz_step hm hn hh hv_eq i1 t, compRaw_horiz_step hm hn hh hv_eq i2 t]
    have hlt : (embOf h hv_eq ⟨t.val, by omega⟩).val < (embOf h hv_eq ⟨t.val + 1, by omega⟩).val :=
      (embOf h hv_eq).strictMono (show (⟨t.val, by omega⟩ : Fin v) < ⟨t.val + 1, by omega⟩ from by
        change t.val < t.val + 1; omega)
    rw [hconst i1 _ le_rfl hlt, hconst i2 _ le_rfl hlt]
  exact hnot huni

private lemma strictMono_eq_orderEmb {n v : ℕ} (S : Finset (Fin n)) (hv_eq : S.card = v)
    (f : Fin v → Fin n) (hmono : StrictMono f) (himg : Finset.univ.image f = S) :
    ∀ k : Fin v, S.orderEmbOfFin hv_eq k = f k := by
  have hsub : Set.range f = (S : Set (Fin n)) := by
    ext x; simp [← himg]
  let g : Fin v ↪o Fin n := OrderEmbedding.ofStrictMono f hmono
  have heq : g = S.orderEmbOfFin hv_eq := by
    have h1 := Finset.orderEmbOfFin_unique hv_eq (f := g)
      (fun k => by rw [← himg]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      hmono
    exact RelEmbedding.ext (congr_fun h1)
  intro k; exact (congr_arg (fun e : Fin v ↪o Fin n => e k) heq).symm

private lemma expand_comp_eq {d m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    {h : Fin m × Fin n → ℤ} (hh : IsNH h) (hd : extCnt h = d) (hv_eq : (occCols h).card = v) :
    expandCol (by omega) hv
      ⟨compRaw (by omega) hn h hv_eq, compRaw_isPrimCol hm hn hv hh hd hv_eq⟩
      ⟨compLen h hv_eq, compLen_supp hm hn hv hh hv_eq, compLen_sum hm hn hv hh hv_eq⟩ = h := by
  let P : PrimCol d m v := ⟨compRaw (by omega) hn h hv_eq, compRaw_isPrimCol hm hn hv hh hd hv_eq⟩
  let ℓ : ExpVec P n := ⟨compLen h hv_eq, compLen_supp hm hn hv hh hv_eq, compLen_sum hm hn hv hh hv_eq⟩
  let g := expandCol (by omega) hv P ℓ
  have hpos_eq : ∀ k : Fin v, posOf ℓ.1 k.val = (embOf h hv_eq k).val :=
    posOf_compLen hm hn hv hh hv_eq
  have hcol_slope_eq : ∀ t : Fin (v - 1),
      colSlope (by omega) P.1 t =
        h (⟨0, by omega⟩, ⟨min ((embOf h hv_eq ⟨t.val, by omega⟩).val + 1) (n - 1), by omega⟩) -
        h (⟨0, by omega⟩, embOf h hv_eq ⟨t.val, by omega⟩) := by
    intro t
    unfold colSlope
    have hst := compRaw_horiz_step hm hn hh hv_eq ⟨0, by omega⟩ t
    dsimp at hst
    have hlt : (embOf h hv_eq ⟨t.val, by omega⟩).val + 1 < n := by
      have := (embOf h hv_eq).strictMono (show (⟨t.val, by omega⟩ : Fin v) < ⟨t.val + 1, by omega⟩ from by
        change t.val < t.val + 1; omega)
      have := (embOf h hv_eq ⟨t.val + 1, by omega⟩).isLt; omega
    have hmin : min ((embOf h hv_eq ⟨t.val, by omega⟩).val + 1) (n - 1) =
        (embOf h hv_eq ⟨t.val, by omega⟩).val + 1 := by omega
    rw [show (⟨min _ _, _⟩ : Fin n) = ⟨_, hlt⟩ from Fin.ext hmin]
    exact hst
  have hoff_eq : ∀ k : ℕ, k < v → expOffset (by omega) P.1 ℓ.1 k = compOffset (by omega) hn h hv_eq k := by
    intro k hk; unfold expOffset compOffset
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hcol_slope_eq t]
  funext ⟨i, j⟩
  by_cases hj_last : j.val + 1 < n
  · obtain ⟨hkg_lt, hL, hR⟩ := gapIdxOfPos_bounds hv ℓ.1 ℓ.2.2 j.val hj_last
    set kg := gapIdxOfPos ℓ.1 j.val
    have hL' : (embOf h hv_eq ⟨kg, by omega⟩).val ≤ j.val := by rwa [← hpos_eq ⟨kg, by omega⟩]
    have hR' : j.val < (embOf h hv_eq ⟨kg + 1, by omega⟩).val := by rwa [← hpos_eq ⟨kg + 1, by omega⟩]
    have hg_def : g (i, j) = P.1 (i, ⟨kg, by omega⟩) + expOffset (by omega) P.1 ℓ.1 kg +
        ((j.val - posOf ℓ.1 kg : ℕ) : ℤ) * colSlope (by omega) P.1 ⟨kg, hkg_lt⟩ := by
      change expandCol (by omega) hv P ℓ (i, j) = _
      unfold expandCol; dsimp; rw [dif_pos hj_last]
    change g (i, j) = _; rw [hg_def, hoff_eq kg (by omega), hpos_eq ⟨kg, by omega⟩]
    dsimp [P, compRaw]
    have hcancel : h (i, embOf h hv_eq ⟨kg, by omega⟩) - compOffset (by omega) hn h hv_eq kg +
        compOffset (by omega) hn h hv_eq kg = h (i, embOf h hv_eq ⟨kg, by omega⟩) := by ring
    rw [hcancel]
    by_cases hje : j.val = (embOf h hv_eq ⟨kg, by omega⟩).val
    · have heq_j : j = embOf h hv_eq ⟨kg, by omega⟩ := Fin.ext hje
      have hsub0 : j.val - (embOf h hv_eq ⟨kg, by omega⟩).val = 0 := by omega
      simp only [hsub0, Nat.cast_zero, zero_mul, add_zero]
      exact congr_arg (fun z => h (i, z)) heq_j.symm
    · have hlen_pos : 0 < compLen h hv_eq ⟨kg, hkg_lt⟩ := by
        unfold compLen; dsimp; omega
      obtain ⟨σ, _, hconst⟩ := compress_gap_const hm hn hh hv_eq ⟨kg, hkg_lt⟩ hlen_pos
      have htele : ∀ (s : ℕ), ∀ hs : (embOf h hv_eq ⟨kg, by omega⟩).val + s ≤ j.val,
          h (i, ⟨(embOf h hv_eq ⟨kg, by omega⟩).val + s, by have := j.isLt; omega⟩) -
            h (i, embOf h hv_eq ⟨kg, by omega⟩) = (s : ℤ) * σ := by
        intro s; induction s with
        | zero => intro _; simp
        | succ s ih =>
          intro hs
          have h1 := ih (by omega)
          have h2 := hconst i ((embOf h hv_eq ⟨kg, by omega⟩).val + s) (by change (embOf h hv_eq ⟨kg, by omega⟩).val ≤ _; omega) (by change _ < (embOf h hv_eq ⟨kg + 1, by omega⟩).val; omega)
          have h1' : h (i, ⟨(embOf h hv_eq ⟨kg, by omega⟩).val + s, by have := j.isLt; omega⟩) - h (i, embOf h hv_eq ⟨kg, by omega⟩) = (s : ℤ) * σ := h1
          have h2' : h (i, ⟨(embOf h hv_eq ⟨kg, by omega⟩).val + (s + 1), by have := j.isLt; omega⟩) - h (i, ⟨(embOf h hv_eq ⟨kg, by omega⟩).val + s, by have := j.isLt; omega⟩) = σ := h2
          push_cast; linarith
      have ht := htele (j.val - (embOf h hv_eq ⟨kg, by omega⟩).val) (by omega)
      have hjeq : (⟨(embOf h hv_eq ⟨kg, by omega⟩).val + (j.val - (embOf h hv_eq ⟨kg, by omega⟩).val),
          by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [hjeq] at ht
      have hsig0 := hconst ⟨0, by omega⟩ (embOf h hv_eq ⟨kg, by omega⟩).val le_rfl (by change (embOf h hv_eq ⟨kg, by omega⟩).val < (embOf h hv_eq ⟨kg + 1, by omega⟩).val; omega)
      rw [hcol_slope_eq ⟨kg, hkg_lt⟩]
      have hmin : min ((embOf h hv_eq ⟨kg, by omega⟩).val + 1) (n - 1) =
          (embOf h hv_eq ⟨kg, by omega⟩).val + 1 := by omega
      rw [show (⟨min _ _, _⟩ : Fin n) = ⟨_, by omega⟩ from Fin.ext hmin]
      have h0' : h (i, embOf h hv_eq ⟨kg, by omega⟩) = h (i, ⟨(embOf h hv_eq ⟨kg, by omega⟩).val, (embOf h hv_eq ⟨kg, by omega⟩).isLt⟩) := rfl
      have hmul : ((j.val - (embOf h hv_eq ⟨kg, by omega⟩).val : ℕ) : ℤ) * (h (⟨0, by omega⟩, ⟨(embOf h hv_eq ⟨kg, by omega⟩).val + 1, by omega⟩) - h (⟨0, by omega⟩, embOf h hv_eq ⟨kg, by omega⟩)) = ((j.val - (embOf h hv_eq ⟨kg, by omega⟩).val : ℕ) : ℤ) * σ := by rw [hsig0]
      linarith [ht, hmul, h0']
  · have hje : j.val = n - 1 := by omega
    have hlast : embOf h hv_eq ⟨v - 1, by omega⟩ = j := Fin.ext ((emb_endpoints hm hn hv hh hv_eq).2.trans hje.symm)
    have hg_def : g (i, j) = P.1 (i, ⟨v - 1, by omega⟩) + expOffset (by omega) P.1 ℓ.1 (v - 1) := by
      change expandCol (by omega) hv P ℓ (i, j) = _
      unfold expandCol; dsimp; rw [dif_neg hj_last]
    change g (i, j) = _; rw [hg_def, hoff_eq (v - 1) (by omega)]
    dsimp [P, compRaw]; rw [hlast]; ring

private lemma comp_expand_eq {d m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n)
    (hv_eq : (occCols (expandCol (by omega) hv P ℓ)).card = v) :
    compRaw (by omega) hn (expandCol (by omega) hv P ℓ) hv_eq = P.1 ∧
    compLen (expandCol (by omega) hv P ℓ) hv_eq = ℓ.1 := by
  let h := expandCol (by omega) hv P ℓ
  let f : Fin v → Fin n := fun k => ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩
  have hf_mono : StrictMono f := fun a b hab => posOf_mono_lt ℓ.1 hab b.isLt
  have hocc := (expandCol_occCols_and_cnt hm hv P ℓ).1
  have hemb : ∀ k : Fin v, embOf h hv_eq k = f k :=
    strictMono_eq_orderEmb (occCols h) hv_eq f hf_mono hocc.symm
  have hℓ_eq : compLen h hv_eq = ℓ.1 := by
    funext t; unfold compLen
    rw [hemb ⟨t.val + 1, by omega⟩, hemb ⟨t.val, by omega⟩]
    have hp := posOf_succ ℓ.1 t.isLt; dsimp [f]; rw [hp]; change (posOf ℓ.1 t.val + ℓ.1 t + 1) - posOf ℓ.1 t.val - 1 = ℓ.1 t; omega
  refine ⟨?_, hℓ_eq⟩
  have hslope_eq : ∀ t : Fin (v - 1),
      h (⟨0, by omega⟩, ⟨min ((embOf h hv_eq ⟨t.val, by omega⟩).val + 1) (n - 1), by omega⟩) -
      h (⟨0, by omega⟩, embOf h hv_eq ⟨t.val, by omega⟩) =
      colSlope (by omega) P.1 t := by
    intro t
    have hj_eq : (embOf h hv_eq ⟨t.val, by omega⟩).val = posOf ℓ.1 t.val := by
      rw [hemb ⟨t.val, by omega⟩]
    have hlt : posOf ℓ.1 t.val + 1 < n := by
      have h1 := posOf_mono_lt ℓ.1 (k1 := t.val) (k2 := t.val + 1) (Nat.lt_succ_self _) (by omega)
      have h2 := posOf_lt_n hv ℓ.1 ℓ.2.2 ⟨t.val + 1, by omega⟩; dsimp at h2; omega
    have hmin : min ((embOf h hv_eq ⟨t.val, by omega⟩).val + 1) (n - 1) = posOf ℓ.1 t.val + 1 := by
      omega
    have h1 : (⟨min ((embOf h hv_eq ⟨t.val, by omega⟩).val + 1) (n - 1), by omega⟩ : Fin n) = ⟨posOf ℓ.1 t.val + 1, hlt⟩ := Fin.ext hmin
    have h2 : embOf h hv_eq ⟨t.val, by omega⟩ = ⟨posOf ℓ.1 t.val, by omega⟩ := Fin.ext hj_eq
    rw [h1, h2]
    have hst := expandCol_horiz_step (by omega) hv P ℓ ⟨0, by omega⟩ hlt
    dsimp at hst
    have hkg : gapIdxOfPos ℓ.1 (posOf ℓ.1 t.val) = t.val :=
      (gapIdxOfPos_eq_iff hv ℓ.1 ℓ.2.2 hlt t.isLt).mpr
        ⟨le_rfl, posOf_mono_lt ℓ.1 (by omega) (by omega)⟩
    simp_rw [hkg] at hst
    have hst' : _ = _ := hst; simp only [if_true] at hst'; exact hst'

  have hoff_eq : ∀ k : ℕ, k < v →
      compOffset (by omega) hn h hv_eq k = expOffset (by omega) P.1 ℓ.1 k := by
    intro k hk; unfold compOffset expOffset
    refine Finset.sum_congr rfl fun t _ => ?_
    have hℓt : compLen h hv_eq t = ℓ.1 t := congr_fun hℓ_eq t
    have hst := hslope_eq t
    dsimp at hst ⊢
    rw [hℓt, hst]
  funext ⟨i, k⟩
  unfold compRaw
  rw [hemb k, hoff_eq k.val k.isLt]
  dsimp [h, f]
  rw [expandCol_at_pos (by omega) hv P ℓ i k]
  ring

/-! ## Section 5: 1D & 2D Cardinality Identities -/

private noncomputable def primColCard (d m v c : ℕ) : ℕ :=
  Nat.card {P : PrimCol d m v // (unifCols P.1).card = c}

private noncomputable def prim2DCard (d u v b c : ℕ) : ℕ :=
  Nat.card {Q : Prim2D d u v // (unifRows Q.1).card = b ∧ (unifCols Q.1).card = c}

private noncomputable def nhCount (d m n : ℕ) : ℕ :=
  Nat.card {h : Fin m × Fin n → ℤ // IsNH h ∧ extCnt h = d}

private lemma nhCount_comm (d m n : ℕ) : nhCount d m n = nhCount d n m := by
  unfold nhCount
  refine Nat.card_congr
    { toFun := fun ⟨h, hh, hd⟩ => ⟨transp h, isNH_transp hh, by rw [extCnt_transp, hd]⟩
      invFun := fun ⟨h, hh, hd⟩ => ⟨transp h, isNH_transp hh, by rw [extCnt_transp, hd]⟩
      left_inv := fun ⟨_, _, _⟩ => Subtype.ext rfl
      right_inv := fun ⟨_, _, _⟩ => Subtype.ext rfl }

private lemma expandCol_occCols_card {d m v n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimCol d m v) (ℓ : ExpVec P n) :
    (occCols (expandCol (by omega) hv P ℓ)).card = v := by
  have hocc := (expandCol_occCols_and_cnt hm hv P ℓ).1
  let f : Fin v → Fin n := fun k => ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩
  have hf_inj : Function.Injective f := fun a b h => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
    · have := posOf_mono_lt ℓ.1 hlt b.isLt; have := congr_arg Fin.val h; dsimp [f] at this; omega
    · have := posOf_mono_lt ℓ.1 hgt a.isLt; have := congr_arg Fin.val h; dsimp [f] at this; omega
  rw [hocc, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

private def col_bij {d m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v) :
    {h : Fin m × Fin n → ℤ // IsNH h ∧ extCnt h = d ∧ (occCols h).card = v} ≃
      Σ P : PrimCol d m v, ExpVec P n :=
  { toFun := fun ⟨h, hh, hd, hv_eq⟩ =>
      ⟨⟨compRaw (by omega) hn h hv_eq, compRaw_isPrimCol hm hn hv hh hd hv_eq⟩,
       ⟨compLen h hv_eq, compLen_supp hm hn hv hh hv_eq, compLen_sum hm hn hv hh hv_eq⟩⟩
    invFun := fun ⟨P, ℓ⟩ =>
      ⟨expandCol (by omega) hv P ℓ, expandCol_isNH (by omega) hv P ℓ,
       (expandCol_occCols_and_cnt hm hv P ℓ).2,
       expandCol_occCols_card hm hv P ℓ⟩
    left_inv := fun ⟨h, hh, hd, hv_eq⟩ => Subtype.ext (expand_comp_eq hm hn hv hh hd hv_eq)
    right_inv := fun ⟨P, ℓ⟩ => by
      have hce := comp_expand_eq hm hn hv P ℓ (expandCol_occCols_card hm hv P ℓ)
      have hP : (⟨compRaw (by omega) hn (expandCol (by omega) hv P ℓ)
          (expandCol_occCols_card hm hv P ℓ),
          compRaw_isPrimCol hm hn hv (expandCol_isNH (by omega) hv P ℓ)
            (expandCol_occCols_and_cnt hm hv P ℓ).2 (expandCol_occCols_card hm hv P ℓ)⟩ :
          PrimCol d m v) = P := Subtype.ext hce.1
      have hmk : ∀ (Q : PrimCol d m v) (ℓQ : ExpVec Q n),
          Q = P → (∀ t, ℓQ.1 t = ℓ.1 t) →
          (⟨Q, ℓQ⟩ : Σ P0 : PrimCol d m v, ExpVec P0 n) = ⟨P, ℓ⟩ := by
        intro Q ℓQ hQ hℓQ; subst hQ; congr 1; apply Subtype.ext; funext t; exact hℓQ t
      exact hmk _ _ hP (fun t => congr_fun hce.2 t) }

private lemma nhCount_eq_sum_primCol {d m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    nhCount d m n =
      ∑ v ∈ Finset.Icc 2 d, ∑ c ∈ Finset.range v, primColCard d m v c * expCard v c n := by
  classical
  unfold nhCount
  let S := {h : Fin m × Fin n → ℤ // IsNH h ∧ extCnt h = d}
  letI : Fintype S := @Fintype.ofFinite S (finite_nh_sub (by omega) (by omega) _)
  rw [Nat.card_eq_fintype_card]
  have hmaps : ∀ x ∈ (Finset.univ : Finset S), (occCols x.1).card ∈ Finset.Icc 2 d := fun x _ => by
    have hb := occCols_card_bounds hm hn x.2.1
    exact Finset.mem_Icc.mpr ⟨hb.1, hb.2.trans_eq x.2.2⟩
  change (Finset.univ : Finset S).card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v hv_mem => ?_
  have hv : 2 ≤ v := (Finset.mem_Icc.mp hv_mem).1
  have heq1 : (Finset.univ.filter fun x : S => (occCols x.1).card = v).card =
      Nat.card {h : Fin m × Fin n → ℤ // IsNH h ∧ extCnt h = d ∧ (occCols h).card = v} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨⟨h, hh, hd⟩, hv_eq⟩ => ⟨h, hh, hd, hv_eq⟩
        invFun := fun ⟨h, hh, hd, hv_eq⟩ => ⟨⟨h, hh, hd⟩, hv_eq⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [heq1, Nat.card_congr (col_bij hm hn hv)]
  letI : Fintype (PrimCol d m v) :=
    @Fintype.ofFinite (PrimCol d m v) (finite_primCol d m v (by omega) (by omega))
  letI : ∀ P : PrimCol d m v, Fintype (ExpVec P n) :=
    fun P => @Fintype.ofFinite (ExpVec P n) (finite_expVec P n)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ P : PrimCol d m v, Fintype.card (ExpVec P n) = expCard v (unifCols P.1).card n :=
    fun P => by rw [← Nat.card_eq_fintype_card, card_expVec_eq P]
  simp_rw [hterm]
  have hcm : ∀ P ∈ (Finset.univ : Finset (PrimCol d m v)), (unifCols P.1).card ∈ Finset.range v :=
    fun P _ => Finset.mem_range.mpr (by
      have := Finset.card_le_univ (unifCols P.1); rw [Fintype.card_fin] at this; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hcm]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc ∑ x ∈ Finset.univ.filter (fun P : PrimCol d m v => (unifCols P.1).card = c),
        expCard v (unifCols x.1).card n
      = ∑ _x ∈ Finset.univ.filter (fun P : PrimCol d m v => (unifCols P.1).card = c),
          expCard v c n := Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    _ = (Finset.univ.filter (fun P : PrimCol d m v => (unifCols P.1).card = c)).card *
          expCard v c n := by simp
    _ = primColCard d m v c * expCard v c n := by
          congr 1; unfold primColCard; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Boundary forcing: for `v = d` and `m ≥ 2`, `d ≥ 3`, every column-primitive has `c ≥ 2`. -/
private lemma primColCard_d_lt_two {d m c : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) (hc : c < 2) :
    primColCard d m d c = 0 := by
  have hemp : IsEmpty {P : PrimCol d m d // (unifCols P.1).card = c} := ⟨fun ⟨P, hce⟩ => by
    have hsum : ∑ j : Fin d, (colExt P.1 j).card = d := by rw [← extCnt_eq_sum_cols, P.2.2.2]
    have hall1 : ∀ j : Fin d, (colExt P.1 j).card = 1 := by
      intro j
      by_contra hne
      have hge2 : 2 ≤ (colExt P.1 j).card := by have := P.2.2.1 j; omega
      have hlb : d + 1 ≤ ∑ k : Fin d, (colExt P.1 k).card := by
        calc d + 1 = 2 + (d - 1) := by omega
          _ = 2 + ∑ _k ∈ Finset.univ.erase j, 1 := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
          _ ≤ (colExt P.1 j).card + ∑ k ∈ Finset.univ.erase j, (colExt P.1 k).card :=
                add_le_add hge2 (Finset.sum_le_sum fun k _ => P.2.2.1 k)
          _ = ∑ k : Fin d, (colExt P.1 k).card :=
                Finset.add_sum_erase Finset.univ (fun k => (colExt P.1 k).card) (Finset.mem_univ j)
      omega
    have h0 : ⟨0, by omega⟩ ∈ unifCols P.1 :=
      (left_boundary_ext_and_unif hm (by omega) P.2.1).2 (hall1 ⟨0, by omega⟩)
    have hl : ⟨d - 2, by omega⟩ ∈ unifCols P.1 :=
      (right_boundary_ext_and_unif hm (by omega) P.2.1).2 (hall1 ⟨d - 1, by omega⟩)
    have hne : (⟨0, by omega⟩ : Fin (d - 1)) ≠ ⟨d - 2, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    have hle := Finset.card_le_card (show ({⟨0, by omega⟩, ⟨d - 2, by omega⟩} : Finset (Fin (d - 1))) ⊆
        unifCols P.1 from fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption)
    rw [Finset.card_pair hne, hce] at hle
    omega⟩
  unfold primColCard; exact @Nat.card_of_isEmpty _ hemp

/-- Boundary forcing: for `v = d - 1` and `m ≥ 2`, `d ≥ 3`, every column-primitive has `c ≥ 1`. -/
private lemma primColCard_pred_zero {d m : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) :
    primColCard d m (d - 1) 0 = 0 := by
  have hemp : IsEmpty {P : PrimCol d m (d - 1) // (unifCols P.1).card = 0} := ⟨fun ⟨P, hc0⟩ => by
    have hsum : ∑ j : Fin (d - 1), (colExt P.1 j).card = d := by rw [← extCnt_eq_sum_cols, P.2.2.2]
    have h0_ge2 : 2 ≤ (colExt P.1 ⟨0, by omega⟩).card := by
      by_contra hlt
      have h1 : (colExt P.1 ⟨0, by omega⟩).card = 1 := by have := P.2.2.1 ⟨0, by omega⟩; omega
      have hu := (left_boundary_ext_and_unif hm (by omega) P.2.1).2 h1
      have hpos : 0 < (unifCols P.1).card := Finset.card_pos.mpr ⟨⟨0, by omega⟩, hu⟩; omega
    have hl_ge2 : 2 ≤ (colExt P.1 ⟨d - 2, by omega⟩).card := by
      by_contra hlt
      have h1 : (colExt P.1 ⟨d - 2, by omega⟩).card = 1 := by have := P.2.2.1 ⟨d - 2, by omega⟩; omega
      have hu := (right_boundary_ext_and_unif hm (by omega) P.2.1).2 h1
      have hpos : 0 < (unifCols P.1).card := Finset.card_pos.mpr ⟨⟨d - 1 - 2, by omega⟩, hu⟩; omega
    have hne : (⟨0, by omega⟩ : Fin (d - 1)) ≠ ⟨d - 2, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    have hpair : ({⟨0, by omega⟩, ⟨d - 2, by omega⟩} : Finset (Fin (d - 1))) ⊆ Finset.univ := Finset.subset_univ _
    let pairS : Finset (Fin (d - 1)) := {⟨0, by omega⟩, ⟨d - 2, by omega⟩}
    let restS : Finset (Fin (d - 1)) := Finset.univ \ pairS
    have hrest_ge : restS.card ≤ ∑ j ∈ restS, (colExt P.1 j).card := by
      have : restS.card = ∑ _j ∈ restS, 1 := by simp
      rw [this]
      exact Finset.sum_le_sum fun j _ => Nat.succ_le_of_lt (P.2.2.1 j)
    have hrest_card : restS.card = d - 3 := by
      change (Finset.univ \ pairS).card = d - 3
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne]; omega
    have hpair_sum : ∑ j ∈ pairS, (colExt P.1 j).card =
        (colExt P.1 ⟨0, by omega⟩).card + (colExt P.1 ⟨d - 2, by omega⟩).card :=
      Finset.sum_pair hne
    have htot : ∑ j ∈ pairS, (colExt P.1 j).card + ∑ j ∈ restS, (colExt P.1 j).card = d := by
      change ∑ j ∈ pairS, _ + ∑ j ∈ Finset.univ \ pairS, _ = d
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _), hsum]
    omega⟩
  unfold primColCard; exact @Nat.card_of_isEmpty _ hemp

private def prim2DTransp {d u v : ℕ} (Q : Prim2D d u v) : PrimCol d v u :=
  ⟨transp Q.1, isNH_transp Q.2.1,
    fun i => by rw [colExt_transp]; exact Q.2.2.2.1 i,
    by rw [extCnt_transp, Q.2.2.2.2]⟩

private lemma unifRows_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) :
    unifRows (transp h) = unifCols h := by
  ext t; simp [unifRows, unifCols, isUnifRow, isUnifCol, transp]

private lemma rowExt_transp {m n : ℕ} (h : Fin m × Fin n → ℤ) (j : Fin n) :
    rowExt (transp h) j = colExt h j := by
  ext i; simp [rowExt, colExt, isExt_transp]

private def row_bij {d m u v c : ℕ} (hm : 2 ≤ m) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    {x : {P : PrimCol d m v // (unifCols P.1).card = c} // (occRows x.1.1).card = u} ≃
      Σ Q : {Q : Prim2D d u v // (unifCols Q.1).card = c}, ExpVec (prim2DTransp Q.1) m :=
  { toFun := fun ⟨⟨⟨P, hP⟩, hcP⟩, huP⟩ =>
      let ht : Σ R : PrimCol d v u, ExpVec R m := ⟨⟨compRaw (by omega) hm (transp P) (by rw [occCols_transp, huP]), compRaw_isPrimCol hv hm hu (isNH_transp hP.1) (by rw [extCnt_transp, hP.2.2]) (by rw [occCols_transp, huP])⟩, ⟨compLen (transp P) (by rw [occCols_transp, huP]), compLen_supp hv hm hu (isNH_transp hP.1) (by rw [occCols_transp, huP]), compLen_sum hv hm hu (isNH_transp hP.1) (by rw [occCols_transp, huP])⟩⟩
      have hexp : expandCol (by omega) hu ht.1 ht.2 = transp P :=
        expand_comp_eq hv hm hu (isNH_transp hP.1) (by rw [extCnt_transp, hP.2.2]) (by rw [occCols_transp, huP])
      have hQ_unif : (unifCols (transp ht.1.1)).card = c := by
        have h1 := expandCol_unifRows_eq hv hu ht.1 ht.2
        rw [hexp, unifRows_transp] at h1
        rw [unifCols_transp, ← h1, hcP]
      have hQ_row : ∀ i : Fin u, 0 < (rowExt (transp ht.1.1) i).card := fun i => by
        rw [rowExt_transp]; exact ht.1.2.2.1 i
      have hQ_col : ∀ j : Fin v, 0 < (colExt (transp ht.1.1) j).card := fun j => by
        have h1 := expandCol_rowExt_card_eq hv hu ht.1 ht.2 j
        rw [hexp, rowExt_transp] at h1
        rw [colExt_transp, ← h1]; exact hP.2.1 j
      ⟨⟨⟨transp ht.1.1, isNH_transp ht.1.2.1, hQ_col, hQ_row,
          by rw [extCnt_transp, ht.1.2.2.2]⟩, hQ_unif⟩,
       ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩⟩
    invFun := fun ⟨⟨⟨Q, hQ⟩, hcQ⟩, ℓ⟩ =>
      let QT := prim2DTransp ⟨Q, hQ⟩
      let ℓ' : ExpVec QT m := ⟨ℓ.1, ℓ.2.1, ℓ.2.2⟩
      let P := transp (expandCol (by omega) hu QT ℓ')
      have hP_nh : IsNH P := isNH_transp (expandCol_isNH (by omega) hu QT ℓ')
      have hP_col : ∀ j : Fin v, 0 < (colExt P j).card := fun j => by
        rw [colExt_transp, expandCol_rowExt_card_eq hv hu QT ℓ' j]
        change 0 < (rowExt (transp Q) j).card
        rw [rowExt_transp]; exact hQ.2.1 j
      have hP_cnt : extCnt P = d := by
        rw [extCnt_transp, (expandCol_occCols_and_cnt hv hu QT ℓ').2]
      have hP_unif : (unifCols P).card = c := by
        have h1 : unifCols P = unifRows (expandCol (by omega) hu QT ℓ') := unifCols_transp _
        rw [h1, expandCol_unifRows_eq hv hu QT ℓ']
        change (unifRows (transp Q)).card = c
        rw [unifRows_transp, hcQ]
      have hP_row : (occRows P).card = u := by
        rw [← occCols_transp, show transp P = expandCol (by omega) hu QT ℓ' from rfl]
        exact expandCol_occCols_card hv hu QT ℓ'
      ⟨⟨⟨P, hP_nh, hP_col, hP_cnt⟩, hP_unif⟩, hP_row⟩
    left_inv := fun ⟨⟨⟨P, hP⟩, hcP⟩, huP⟩ => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      exact congr_arg (fun z => transp z.1) ((col_bij hv hm hu).left_inv
        ⟨transp P, isNH_transp hP.1, by rw [extCnt_transp, hP.2.2], by rw [occCols_transp, huP]⟩)
    right_inv := fun ⟨⟨⟨Q, hQ⟩, hcQ⟩, ℓ⟩ => by
      let QT := prim2DTransp ⟨Q, hQ⟩
      let ℓ' : ExpVec QT m := ⟨ℓ.1, ℓ.2.1, ℓ.2.2⟩
      have hce := comp_expand_eq hv hm hu QT ℓ' (expandCol_occCols_card hv hu QT ℓ')
      have hmk : ∀ (A1 A2 : {R : Prim2D d u v // (unifCols R.1).card = c})
          (ℓ1 : ExpVec (prim2DTransp A1.1) m) (ℓ2 : ExpVec (prim2DTransp A2.1) m),
          A1.1.1 = A2.1.1 → (∀ t, ℓ1.1 t = ℓ2.1 t) →
          (⟨A1, ℓ1⟩ : Σ R : {R : Prim2D d u v // (unifCols R.1).card = c}, ExpVec (prim2DTransp R.1) m) =
            ⟨A2, ℓ2⟩ := by
        intro A1 A2 ℓ1 ℓ2 hA hℓ
        have : A1 = A2 := Subtype.ext (Subtype.ext hA)
        subst this; congr 1; apply Subtype.ext; funext t; exact hℓ t
      refine hmk _ _ _ _ ?_ (fun t => ?_)
      · change transp (compRaw (by omega) hm (expandCol (by omega) hu QT ℓ') _) = Q
        rw [hce.1]; rfl
      · change compLen (expandCol (by omega) hu QT ℓ') _ t = ℓ.1 t
        exact congr_fun hce.2 t }

/-- 2D decomposition of `primColCard`: apply column compression to `transp P`. -/
private lemma primColCard_eq_sum_prim2D {d m v c : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v) :
    primColCard d m v c =
      ∑ u ∈ Finset.Icc 2 d, ∑ b ∈ Finset.range u, prim2DCard d u v b c * expCard u b m := by
  classical
  let S := {P : PrimCol d m v // (unifCols P.1).card = c}
  letI : Fintype S := @Fintype.ofFinite S (by
    have := finite_primCol d m v (by omega) (by omega)
    exact Finite.of_injective (fun x : S => x.1) (fun _ _ h => Subtype.ext h))
  unfold primColCard
  rw [Nat.card_eq_fintype_card]
  have hmaps : ∀ x ∈ (Finset.univ : Finset S), (occRows x.1.1).card ∈ Finset.Icc 2 d := fun x _ => by
    have hb := occCols_card_bounds hv hm (isNH_transp x.1.2.1)
    rw [occCols_transp, extCnt_transp, x.1.2.2.2] at hb
    exact Finset.mem_Icc.mpr hb
  change (Finset.univ : Finset S).card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu_mem => ?_
  have hu : 2 ≤ u := (Finset.mem_Icc.mp hu_mem).1
  let A := {Q : Prim2D d u v // (unifCols Q.1).card = c}
  have heq1 : (Finset.univ.filter fun x : S => (occRows x.1.1).card = u).card =
      Nat.card (Σ Q : A, ExpVec (prim2DTransp Q.1) m) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (row_bij hm hu hv)
  rw [heq1]
  letI : Fintype A := @Fintype.ofFinite A (by
    have := finite_prim2D d u v (by omega) (by omega)
    exact Finite.of_injective (fun x : A => x.1) (fun _ _ h => Subtype.ext h))
  letI : ∀ Q : A, Fintype (ExpVec (prim2DTransp Q.1) m) :=
    fun Q => @Fintype.ofFinite _ (finite_expVec _ m)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ Q : A, Fintype.card (ExpVec (prim2DTransp Q.1) m) = expCard u (unifRows Q.1.1).card m :=
    fun Q => by rw [← Nat.card_eq_fintype_card, card_expVec_eq]; change expCard u (unifCols (transp Q.1.1)).card m = _; rw [unifCols_transp]
  simp_rw [hterm]
  have hbm : ∀ Q ∈ (Finset.univ : Finset A), (unifRows Q.1.1).card ∈ Finset.range u :=
    fun Q _ => Finset.mem_range.mpr (by
      have := Finset.card_le_univ (unifRows Q.1.1); rw [Fintype.card_fin] at this; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hbm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ Q ∈ Finset.univ.filter (fun Q : A => (unifRows Q.1.1).card = b),
        expCard u (unifRows Q.1.1).card m
      = ∑ _Q ∈ Finset.univ.filter (fun Q : A => (unifRows Q.1.1).card = b),
          expCard u b m := Finset.sum_congr rfl fun Q hQ => by rw [(Finset.mem_filter.mp hQ).2]
    _ = (Finset.univ.filter (fun Q : A => (unifRows Q.1.1).card = b)).card * expCard u b m := by simp
    _ = prim2DCard d u v b c * expCard u b m := by
          congr 1; unfold prim2DCard
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact Nat.card_congr
            { toFun := fun ⟨⟨Q, hcQ⟩, hbQ⟩ => ⟨Q, hbQ, hcQ⟩
              invFun := fun ⟨Q, hbQ, hcQ⟩ => ⟨⟨Q, hcQ⟩, hbQ⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _, _⟩ => rfl }

private lemma prim2DCard_eq_zero_of_gt {d u v b c : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hgt : d < b + c) : prim2DCard d u v b c = 0 := by
  have hemp : IsEmpty {Q : Prim2D d u v // (unifRows Q.1).card = b ∧ (unifCols Q.1).card = c} :=
    ⟨fun ⟨Q, hb, hc⟩ => by
      have hle := unif_sum_le_d hu hv Q.2
      omega⟩
  unfold prim2DCard; exact @Nat.card_of_isEmpty _ hemp

/-! ## Section 6: Polynomiality, Lagrange Interpolation, and Proof of `H1` -/

private noncomputable def choosePoly : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 =>
      Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) *
        choosePoly k

private lemma choosePoly_eval_nat (k m : ℕ) :
    (choosePoly k).eval (m : ℚ) = ((m + k).choose k : ℚ) := by
  induction k with
  | zero => simp [choosePoly]
  | succ k ih =>
    unfold choosePoly
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ih]
    have hbin : (k + 1) * (m + (k + 1)).choose (k + 1) = (m + k + 1) * (m + k).choose k := by
      have := Nat.add_one_mul_choose_eq (m + k) k
      have heq : m + (k + 1) = m + k + 1 := by omega
      rw [heq]; linarith
    have hbinQ : ((k + 1 : ℕ) : ℚ) * ((m + (k + 1)).choose (k + 1) : ℚ) =
        ((m : ℚ) + ((k + 1 : ℕ) : ℚ)) * ((m + k).choose k : ℚ) := by
      have := congr_arg (Nat.cast (R := ℚ)) hbin
      push_cast at this ⊢; linarith
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hne]; linarith

private lemma choosePoly_eval_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (choosePoly k).eval (-1 : ℚ) = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => unfold choosePoly; simp
    | succ k ih =>
      unfold choosePoly
      rw [Polynomial.eval_mul, ih (by omega), mul_zero]

private lemma choosePoly_natDegree_le (k : ℕ) : (choosePoly k).natDegree ≤ k := by
  induction k with
  | zero => simp [choosePoly]
  | succ k ih =>
    unfold choosePoly
    calc (Polynomial.C _ * (Polynomial.X + Polynomial.C _) * choosePoly k).natDegree
        ≤ (Polynomial.C _ * (Polynomial.X + Polynomial.C _)).natDegree + (choosePoly k).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C _).natDegree + (Polynomial.X + Polynomial.C _).natDegree) + k :=
            add_le_add Polynomial.natDegree_mul_le ih
      _ ≤ (0 + 1) + k := by
            refine add_le_add (add_le_add (Polynomial.natDegree_C _).le ?_) le_rfl
            exact (Polynomial.natDegree_add_le _ _).trans
              (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; omega))
      _ = k + 1 := by omega

private noncomputable def epPoly (v c : ℕ) : Polynomial ℚ :=
  if c = 0 then 0 else (choosePoly (c - 1)).comp (Polynomial.X - Polynomial.C (v : ℚ))

private lemma epPoly_natDegree_le (v c : ℕ) : (epPoly v c).natDegree ≤ c - 1 := by
  unfold epPoly
  split_ifs with hc
  · simp
  · rw [Polynomial.natDegree_comp]
    calc (choosePoly (c - 1)).natDegree * (Polynomial.X - Polynomial.C (v : ℚ)).natDegree
        ≤ (c - 1) * 1 := Nat.mul_le_mul (choosePoly_natDegree_le (c - 1))
            (Polynomial.natDegree_X_sub_C _).le
      _ = c - 1 := mul_one _

private lemma epPoly_eval_ge {v c n : ℕ} (hc : 1 ≤ c) (hn : v ≤ n) :
    (epPoly v c).eval (n : ℚ) = (expCard v c n : ℚ) := by
  have hc0 : c ≠ 0 := by omega
  unfold epPoly expCard
  rw [if_neg hc0, if_neg (by omega), if_neg hc0,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    (Nat.cast_sub hn).symm, choosePoly_eval_nat]
  congr 1; congr 1; omega

private lemma epPoly_eval_zero_of_zero {v n : ℕ} (hn : v < n) :
    (epPoly v 0).eval (n : ℚ) = (expCard v 0 n : ℚ) := by
  unfold epPoly expCard
  rw [if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega)]
  simp

private lemma epPoly_eval_pred {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) :
    (epPoly d c).eval ((d - 1 : ℕ) : ℚ) = 0 := by
  unfold epPoly
  rw [if_neg (by omega), Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  have hsub : ((d - 1 : ℕ) : ℚ) - (d : ℚ) = -1 := by rw [Nat.cast_sub hd]; push_cast; ring
  rw [hsub, choosePoly_eval_neg_one (by omega)]

private noncomputable def rowPoly (d m : ℕ) : Polynomial ℚ :=
  ∑ v ∈ Finset.Icc 2 d, ∑ c ∈ Finset.range v,
    Polynomial.C (primColCard d m v c : ℚ) * epPoly v c

private lemma rowPoly_natDegree_le (d m : ℕ) : (rowPoly d m).natDegree ≤ d - 2 := by
  unfold rowPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun v hv => ?_⟩
  have hvd : v ≤ d := (Finset.mem_Icc.mp hv).2
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun c hc => ?_⟩
  have hcv : c < v := Finset.mem_range.mp hc
  calc (Polynomial.C (primColCard d m v c : ℚ) * epPoly v c).natDegree
      ≤ (Polynomial.C (primColCard d m v c : ℚ)).natDegree + (epPoly v c).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 0 + (c - 1) := add_le_add (Polynomial.natDegree_C _).le (epPoly_natDegree_le v c)
    _ ≤ d - 2 := by omega

private lemma rowPoly_eval_ge {d m n : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) (hn : d - 1 ≤ n) :
    (rowPoly d m).eval (n : ℚ) = (nhCount d m n : ℚ) := by
  rw [nhCount_eq_sum_primCol hm (by omega)]
  unfold rowPoly
  rw [Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : v ≤ d := (Finset.mem_Icc.mp hv).2
  rw [Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_mul]
  by_cases hveq : v = d
  · subst hveq
    by_cases hc2 : c < 2
    · rw [primColCard_d_lt_two hd hm hc2]; simp
    · by_cases hneq : n = v - 1
      · subst hneq
        rw [epPoly_eval_pred (by omega) (by omega)]
        unfold expCard; rw [if_pos (by omega)]; simp
      · rw [epPoly_eval_ge (by omega) (by omega)]
  · by_cases hc0 : c = 0
    · subst hc0
      by_cases hvp : v = d - 1
      · subst hvp; rw [primColCard_pred_zero hd hm]; simp
      · have hvlt : v < n := by omega
        rw [epPoly_eval_zero_of_zero hvlt]
    · rw [epPoly_eval_ge (by omega) (by omega)]

private lemma poly_eq_of_eval_nat_ge {p q : Polynomial ℚ} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let k := (p - q).natDegree
  let S : Finset ℚ := (Finset.Icc N (N + k)).image (Nat.cast (R := ℚ))
  have hScard : S.card = k + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have hsub_roots : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h n (Finset.mem_Icc.mp hn).1, sub_self]
  have hle : S.card ≤ k :=
    (Finset.card_le_card hsub_roots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

private lemma poly_eq_of_agree_on_Icc {d : ℕ} (hd : 3 ≤ d) {p q : Polynomial ℚ}
    (hp : p.natDegree ≤ d - 2) (hq : q.natDegree ≤ d - 2)
    (h : ∀ n ∈ Finset.Icc (d - 1) (2 * d - 3), p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ d - 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hp hq)
  let S : Finset ℚ := (Finset.Icc (d - 1) (2 * d - 3)).image (Nat.cast (R := ℚ))
  have hScard : S.card = d - 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have hsub_roots : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h n hn, sub_self]
  have hle : S.card ≤ d - 2 :=
    ((Finset.card_le_card hsub_roots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))).trans hdeg
  omega

private noncomputable def lagBasis (d a : ℕ) : Polynomial ℚ :=
  ∏ b ∈ (Finset.Icc (d - 1) (2 * d - 3)).erase a,
    Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (b : ℚ))

private lemma lagBasis_eval_self (d a : ℕ) : (lagBasis d a).eval (a : ℚ) = 1 := by
  unfold lagBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  have hne : (a : ℚ) - (b : ℚ) ≠ 0 := by
    intro h0
    have : a = b := Nat.cast_injective (sub_eq_zero.mp h0)
    exact (Finset.mem_erase.mp hb).1 this.symm
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, inv_mul_cancel₀ hne]

private lemma lagBasis_eval_other {d a b : ℕ} (hb : b ∈ Finset.Icc (d - 1) (2 * d - 3))
    (hne : b ≠ a) : (lagBasis d a).eval (b : ℚ) = 0 := by
  unfold lagBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hb⟩) ?_
  simp

private lemma lagBasis_natDegree_le {d a : ℕ} (hd : 3 ≤ d)
    (ha : a ∈ Finset.Icc (d - 1) (2 * d - 3)) : (lagBasis d a).natDegree ≤ d - 2 := by
  classical
  have hprod : ∀ s : Finset ℕ,
      (∏ b ∈ s, (Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) *
        (Polynomial.X - Polynomial.C (b : ℚ)))).natDegree ≤ s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb]
      have h1 : (Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) *
          (Polynomial.X - Polynomial.C (b : ℚ))).natDegree ≤ 1 := by
        have hm := (Polynomial.natDegree_mul_le (p := Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹))
          (q := Polynomial.X - Polynomial.C (b : ℚ)))
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C, zero_add] at hm; exact hm
      have hm : ((Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (b : ℚ))) *
        ∏ x ∈ s, (Polynomial.C (((a : ℚ) - (x : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (x : ℚ)))).natDegree ≤
        (Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (b : ℚ))).natDegree +
        (∏ x ∈ s, (Polynomial.C (((a : ℚ) - (x : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (x : ℚ)))).natDegree :=
          Polynomial.natDegree_mul_le
      omega
  unfold lagBasis
  exact (hprod _).trans (by rw [Finset.card_erase_of_mem ha, Nat.card_Icc]; omega)

private lemma nhCount_eq_rawCount (d m n : ℕ) :
    nhCount d m n =
      Nat.card {h : Fin m × Fin n → ℤ //
        (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
        (∀ u v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 →
          (h u - h v).natAbs = 1) ∧
        (Finset.univ.filter fun u =>
          (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
          (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1)).card = d} := by
  classical
  unfold nhCount
  refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
  have hf : extCnt h =
      (Finset.univ.filter fun u =>
        (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
        (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1)).card := by
    unfold extCnt extFinset
    congr 1
  unfold IsNH adj1
  rw [hf, and_assoc]

private lemma rowPoly_coeff_eq_lag {d r m : ℕ} (hd : 3 ≤ d) (hm : d - 1 ≤ m) :
    let G : Polynomial ℚ :=
      ∑ a ∈ Finset.Icc (d - 1) (2 * d - 3),
        Polynomial.C ((rowPoly d a).coeff (d - 2 - r)) * lagBasis d a
    (rowPoly d m).coeff (d - 2 - r) = G.eval (m : ℚ) := by
  intro G
  let nodes := Finset.Icc (d - 1) (2 * d - 3)
  have hpoly_eq : rowPoly d m =
      ∑ a ∈ nodes, Polynomial.C ((lagBasis d a).eval (m : ℚ)) * rowPoly d a := by
    refine poly_eq_of_eval_nat_ge (N := d - 1) fun n hn => ?_
    let fn : Polynomial ℚ :=
      ∑ a ∈ nodes, Polynomial.C ((rowPoly d a).eval (n : ℚ)) * lagBasis d a
    have hfn_deg : fn.natDegree ≤ d - 2 := by
      dsimp [fn]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun a ha => ?_⟩
      exact Polynomial.natDegree_mul_le.trans
        (by have := lagBasis_natDegree_le hd ha; have := Polynomial.natDegree_C ((rowPoly d a).eval (n : ℚ)); omega)
    have hfn_eq : fn = rowPoly d n := by
      refine poly_eq_of_agree_on_Icc hd hfn_deg (rowPoly_natDegree_le d n) fun b hb => ?_
      have hbg : d - 1 ≤ b := (Finset.mem_Icc.mp hb).1
      dsimp [fn]
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single b]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, lagBasis_eval_self, mul_one,
          rowPoly_eval_ge hd (by omega) hn, rowPoly_eval_ge hd (by omega) hbg,
          nhCount_comm d b n]
      · intro a _ hne
        rw [Polynomial.eval_mul, Polynomial.eval_C, lagBasis_eval_other hb hne.symm, mul_zero]
      · intro hnot; exact absurd hb hnot
    calc (rowPoly d m).eval (n : ℚ)
        = (nhCount d m n : ℚ) := rowPoly_eval_ge hd (by omega) hn
      _ = (nhCount d n m : ℚ) := by rw [nhCount_comm d m n]
      _ = (rowPoly d n).eval (m : ℚ) := (rowPoly_eval_ge hd (by omega) hm).symm
      _ = fn.eval (m : ℚ) := by rw [← hfn_eq]
      _ = (∑ a ∈ nodes, Polynomial.C ((lagBasis d a).eval (m : ℚ)) * rowPoly d a).eval (n : ℚ) := by
          dsimp [fn]; rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rw [hpoly_eq, OMA.R_arxiv_2606_22614_R1.coeff_finset_sum]
  dsimp [G]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

theorem h1_proof : OMA.R_arxiv_2606_22614_R1.H1 := by
  intro d hd r hr hr_le
  let g : Polynomial ℚ :=
    ∑ u ∈ Finset.Icc 2 d, ∑ v ∈ Finset.Icc 2 d,
      ∑ b ∈ Finset.Ico 1 u, ∑ c ∈ Finset.Ico 1 v,
        Polynomial.C ((prim2DCard d u v b c : ℚ) * (epPoly v c).coeff (d - 2 - r)) * epPoly u b
  have hg_deg : g.natDegree ≤ r := by
    dsimp [g]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun u hu => ?_⟩
    have hu2 : 2 ≤ u := (Finset.mem_Icc.mp hu).1
    refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun v hv => ?_⟩
    have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1
    refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun b hb => ?_⟩
    refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun c hc => ?_⟩
    by_cases hgt : d < b + c
    · dsimp only [Function.comp_apply]
      rw [prim2DCard_eq_zero_of_gt hu2 hv2 hgt, Nat.cast_zero, zero_mul, map_zero, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le r
    · by_cases hcz : (epPoly v c).coeff (d - 2 - r) = 0
      · dsimp only [Function.comp_apply]
        rw [hcz, mul_zero, map_zero, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le r
      · have hdeg_c : d - 2 - r ≤ c - 1 :=
          (Polynomial.le_natDegree_of_ne_zero hcz).trans (epPoly_natDegree_le v c)
        have hb_le : b - 1 ≤ r := by
          have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
          have hc1 : 1 ≤ c := (Finset.mem_Ico.mp hc).1
          omega
        exact Polynomial.natDegree_mul_le.trans
          (by have := epPoly_natDegree_le u b; have := Polynomial.natDegree_C ((prim2DCard d u v b c : ℚ) * (epPoly v c).coeff (d - 2 - r)); omega)
  let G : Polynomial ℚ :=
    ∑ a ∈ Finset.Icc (d - 1) (2 * d - 3),
      Polynomial.C ((rowPoly d a).coeff (d - 2 - r)) * lagBasis d a
  have hGg_ge : ∀ m : ℕ, d + 1 ≤ m → G.eval (m : ℚ) = g.eval (m : ℚ) := by
    intro m hm
    rw [← rowPoly_coeff_eq_lag (by omega) (by omega)]
    -- Rewrite rowPoly d m as a polynomial in n using 2D compression!
    have hrm_eq : rowPoly d m =
        ∑ u ∈ Finset.Icc 2 d, ∑ v ∈ Finset.Icc 2 d,
          ∑ b ∈ Finset.Ico 1 u, ∑ c ∈ Finset.Ico 1 v,
            Polynomial.C ((prim2DCard d u v b c : ℚ) * (epPoly u b).eval (m : ℚ)) * epPoly v c := by
      refine poly_eq_of_eval_nat_ge (N := d + 1) fun n hn => ?_
      have hLHS : (rowPoly d m).eval (n : ℚ) =
          ∑ v ∈ Finset.Icc 2 d, ∑ c ∈ Finset.Ico 1 v,
            ∑ u ∈ Finset.Icc 2 d, ∑ b ∈ Finset.Ico 1 u,
              (prim2DCard d u v b c : ℚ) * (epPoly u b).eval (m : ℚ) * (epPoly v c).eval (n : ℚ) := by
        rw [rowPoly_eval_ge (by omega) (by omega) (by omega),
          nhCount_eq_sum_primCol (by omega) (by omega), Nat.cast_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1
        have hvd : v ≤ d := (Finset.mem_Icc.mp hv).2
        rw [Nat.cast_sum]
        have hdrop_c : ∑ c ∈ Finset.range v, (primColCard d m v c * expCard v c n : ℕ) =
            ∑ c ∈ Finset.Ico 1 v, primColCard d m v c * expCard v c n := by
          symm; refine Finset.sum_subset (fun c hc => Finset.mem_range.mpr (Finset.mem_Ico.mp hc).2) ?_
          intro c hc hnot
          have hc0 : c = 0 := by simp only [Finset.mem_Ico, Finset.mem_range] at hc hnot; omega
          subst hc0; unfold expCard; rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]; simp
        rw [← Nat.cast_sum, hdrop_c, Nat.cast_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc1 : 1 ≤ c := (Finset.mem_Ico.mp hc).1
        rw [Nat.cast_mul, primColCard_eq_sum_prim2D (by omega) hv2, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hud : u ≤ d := (Finset.mem_Icc.mp hu).2
        have hdrop_b : ∑ b ∈ Finset.range u, prim2DCard d u v b c * expCard u b m =
            ∑ b ∈ Finset.Ico 1 u, prim2DCard d u v b c * expCard u b m := by
          symm; refine Finset.sum_subset (fun b hb => Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2) ?_
          intro b hb hnot
          have hb0 : b = 0 := by simp only [Finset.mem_Ico, Finset.mem_range] at hb hnot; omega
          subst hb0; unfold expCard; rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]; simp
        rw [hdrop_b, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
        rw [Nat.cast_mul, epPoly_eval_ge hb1 (by omega), epPoly_eval_ge hc1 (by omega)]
      rw [hLHS, Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.sum_comm
    rw [hrm_eq]
    dsimp [g]
    simp_rw [OMA.R_arxiv_2606_22614_R1.coeff_finset_sum, Polynomial.eval_finsetSum,
      Polynomial.coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have hGg : G = g := poly_eq_of_eval_nat_ge hGg_ge
  refine ⟨g, hg_deg, fun m hm q hq_deg hq_eval => ?_⟩
  have hq_eq : q = rowPoly d m := by
    refine poly_eq_of_eval_nat_ge (N := d - 1) fun n hn => ?_
    rw [hq_eval n hn, rowPoly_eval_ge (by omega) (by omega) hn, nhCount_eq_rawCount d m n]
  rw [hq_eq]
  have := rowPoly_coeff_eq_lag (d := d) (r := r) (m := m) (by omega) hm
  dsimp at this
  exact this.trans (congr_arg (fun p => p.eval (m : ℚ)) hGg)

end A2606H1

theorem OMA.solution : OMA.R_arxiv_2606_22614_R1.H1 := A2606H1.h1_proof
