import OMAReductions.R_oeis_a288247_R1

/-!
# Coherently Oriented Triangulation of Simple Lattice Polygons (`oeis-a288247.R1.H1`)

We prove by strong induction on the number of vertices `m ≥ 3` that every simple polygon
`P : Fin m → ℤ × ℤ` (injective vertices, disjoint non-adjacent closed edges, adjacent edges
meeting only at their shared vertex) has a triangulation into `m - 2` triangles whose
signed areas all share the sign of the corner determinant at the lexicographically smallest
vertex, and whose oriented edges sum to the polygon boundary for every antisymmetric weight
function `w : Fin m → Fin m → ℤ`.

- After cyclically shifting the lexicographically smallest vertex to index `0`, the corner
  `(u, v, w) = (P (m - 1), P 0, P 1)` is strictly non-collinear (`D₀ ≠ 0`).
- If some other vertex lies in the closed triangle `Δ(u, v, w)`, we pick one maximizing the
  barycentric coordinate `bB` of `v` and split along the interior diagonal `0 ↔ k` into two
  strictly smaller simple polygons that both retain `0` as their lexicographically smallest
  vertex with the same corner sign.
- Otherwise `(u, v, w)` is an empty ear: removing vertex `0` yields a simple `(m - 1)`-gon
  `P'`. Using an oriented backward ray-crossing functional along a generic line through `v`
  and an interior point of `uw`, we verify that the triangulation of `P'` has the same
  orientation sign as `(u, v, w)`.
-/

open scoped BigOperators Classical
open OMA.S_oeis_a288247 OMA.R_oeis_a288247_R1

namespace OMA.Proof_oeis_a288247_R1_H1

-- Section 1: 2D real determinant, segments, and barycentric coordinates

private def rdet (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private lemma overReals_sub (a b : ℤ × ℤ) :
    overReals (a - b) = overReals a - overReals b := by
  ext <;> simp [overReals]

private lemma overReals_inj {a b : ℤ × ℤ} (h : overReals a = overReals b) : a = b :=
  Prod.ext (Int.cast_injective (congrArg Prod.fst h)) (Int.cast_injective (congrArg Prod.snd h))

private lemma rdet_overReals (a b : ℤ × ℤ) :
    rdet (overReals a) (overReals b) = (det a b : ℝ) := by
  simp [rdet, det, overReals]

private lemma rdet_antisymm (u v : ℝ × ℝ) : rdet u v = -rdet v u := by
  simp only [rdet]; ring

private lemma rdet_sub_cyclic (a b c : ℝ × ℝ) :
    rdet (b - a) (c - a) = rdet (c - b) (a - b) := by
  simp only [rdet, Prod.fst_sub, Prod.snd_sub]; ring

private lemma det_ear_eq (u v w : ℤ × ℤ) :
    det (v - u) (w - u) = det (w - v) (u - v) := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

private lemma left_mem_seg (a b : ℝ × ℝ) : a ∈ segment ℝ a b :=
  left_mem_segment ℝ a b

private lemma right_mem_seg (a b : ℝ × ℝ) : b ∈ segment ℝ a b :=
  right_mem_segment ℝ a b

private lemma seg_symm_mem {a b p : ℝ × ℝ} :
    p ∈ segment ℝ a b ↔ p ∈ segment ℝ b a := by
  rw [segment_symm]

private noncomputable def bA (u v w p : ℝ × ℝ) : ℝ :=
  rdet (w - v) (p - v) / rdet (w - v) (u - v)

private noncomputable def bC (u v w p : ℝ × ℝ) : ℝ :=
  rdet (p - v) (u - v) / rdet (w - v) (u - v)

private noncomputable def bB (u v w p : ℝ × ℝ) : ℝ :=
  1 - bA u v w p - bC u v w p

private def inTri (u v w p : ℝ × ℝ) : Prop :=
  0 ≤ bA u v w p ∧ 0 ≤ bB u v w p ∧ 0 ≤ bC u v w p

private lemma bA_u {u v w : ℝ × ℝ} (hD : rdet (w - v) (u - v) ≠ 0) :
    bA u v w u = 1 := div_self hD

private lemma bC_u {u v w : ℝ × ℝ} : bC u v w u = 0 := by
  simp only [bC, rdet, Prod.fst_sub, Prod.snd_sub]
  rw [show (u.1 - v.1) * (u.2 - v.2) - (u.2 - v.2) * (u.1 - v.1) = 0 by ring, zero_div]

private lemma bB_u {u v w : ℝ × ℝ} (hD : rdet (w - v) (u - v) ≠ 0) :
    bB u v w u = 0 := by
  simp [bB, bA_u hD, bC_u]

private lemma bA_v {u v w : ℝ × ℝ} : bA u v w v = 0 := by
  simp [bA, rdet]

private lemma bC_v {u v w : ℝ × ℝ} : bC u v w v = 0 := by
  simp [bC, rdet]

private lemma bB_v {u v w : ℝ × ℝ} : bB u v w v = 1 := by
  simp [bB, bA_v, bC_v]

private lemma bA_w {u v w : ℝ × ℝ} : bA u v w w = 0 := by
  simp only [bA, rdet, Prod.fst_sub, Prod.snd_sub]
  rw [show (w.1 - v.1) * (w.2 - v.2) - (w.2 - v.2) * (w.1 - v.1) = 0 by ring, zero_div]

private lemma bC_w {u v w : ℝ × ℝ} (hD : rdet (w - v) (u - v) ≠ 0) :
    bC u v w w = 1 := div_self hD

private lemma bB_w {u v w : ℝ × ℝ} (hD : rdet (w - v) (u - v) ≠ 0) :
    bB u v w w = 0 := by
  simp [bB, bA_w, bC_w hD]

private lemma bary_reconstruct {u v w p : ℝ × ℝ} (hD : rdet (w - v) (u - v) ≠ 0) :
    p.1 = bA u v w p * u.1 + bB u v w p * v.1 + bC u v w p * w.1 ∧
    p.2 = bA u v w p * u.2 + bB u v w p * v.2 + bC u v w p * w.2 := by
  have hD' : (w.1 - v.1) * (u.2 - v.2) - (w.2 - v.2) * (u.1 - v.1) ≠ 0 := hD
  constructor <;>
  · simp only [bB, bA, bC, rdet, Prod.fst_sub, Prod.snd_sub]
    field_simp [hD']
    ring

private lemma bA_affine {u v w a b p : ℝ × ℝ} {t : ℝ}
    (hp1 : p.1 = a.1 + t * (b.1 - a.1)) (hp2 : p.2 = a.2 + t * (b.2 - a.2)) :
    bA u v w p = (1 - t) * bA u v w a + t * bA u v w b := by
  simp only [bA, rdet, Prod.fst_sub, Prod.snd_sub, hp1, hp2]
  ring

private lemma bC_affine {u v w a b p : ℝ × ℝ} {t : ℝ}
    (hp1 : p.1 = a.1 + t * (b.1 - a.1)) (hp2 : p.2 = a.2 + t * (b.2 - a.2)) :
    bC u v w p = (1 - t) * bC u v w a + t * bC u v w b := by
  simp only [bC, rdet, Prod.fst_sub, Prod.snd_sub, hp1, hp2]
  ring

private lemma bB_affine {u v w a b p : ℝ × ℝ} {t : ℝ}
    (hp1 : p.1 = a.1 + t * (b.1 - a.1)) (hp2 : p.2 = a.2 + t * (b.2 - a.2)) :
    bB u v w p = (1 - t) * bB u v w a + t * bB u v w b := by
  simp only [bB, bA_affine hp1 hp2, bC_affine hp1 hp2]
  ring

private lemma mem_seg_uv_iff {u v w p : ℝ × ℝ} (hD : rdet (w - v) (u - v) ≠ 0) :
    p ∈ segment ℝ u v ↔ inTri u v w p ∧ bC u v w p = 0 := by
  rw [on_segment]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hp1, hp2⟩
    have hA : bA u v w p = 1 - t := by rw [bA_affine hp1 hp2, bA_u hD, bA_v]; ring
    have hB : bB u v w p = t := by rw [bB_affine hp1 hp2, bB_u hD, bB_v]; ring
    have hC : bC u v w p = 0 := by rw [bC_affine hp1 hp2, bC_u, bC_v]; ring
    exact ⟨⟨by linarith, by linarith, by linarith⟩, hC⟩
  · rintro ⟨⟨hA, hB, _⟩, hC⟩
    have hsum : bA u v w p + bB u v w p = 1 := by simp [bB] at hB ⊢; linarith
    refine ⟨bB u v w p, ⟨hB, by linarith⟩, ?_⟩
    obtain ⟨h1, h2⟩ := bary_reconstruct (p := p) hD
    rw [hC, zero_mul, add_zero] at h1 h2
    have hAeq : bA u v w p = 1 - bB u v w p := by linarith
    rw [hAeq] at h1 h2
    exact ⟨by linarith, by linarith⟩

private lemma mem_seg_vw_iff {u v w p : ℝ × ℝ} (hD : rdet (w - v) (u - v) ≠ 0) :
    p ∈ segment ℝ v w ↔ inTri u v w p ∧ bA u v w p = 0 := by
  rw [on_segment]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hp1, hp2⟩
    have hA : bA u v w p = 0 := by rw [bA_affine hp1 hp2, bA_v, bA_w]; ring
    have hB : bB u v w p = 1 - t := by rw [bB_affine hp1 hp2, bB_v, bB_w hD]; ring
    have hC : bC u v w p = t := by rw [bC_affine hp1 hp2, bC_v, bC_w hD]; ring
    exact ⟨⟨by linarith, by linarith, by linarith⟩, hA⟩
  · rintro ⟨⟨_, hB, hC⟩, hA⟩
    have hsum : bB u v w p + bC u v w p = 1 := by simp [bB] at hB ⊢; linarith
    refine ⟨bC u v w p, ⟨hC, by linarith⟩, ?_⟩
    obtain ⟨h1, h2⟩ := bary_reconstruct (p := p) hD
    rw [hA, zero_mul, zero_add] at h1 h2
    have hBeq : bB u v w p = 1 - bC u v w p := by linarith
    rw [hBeq] at h1 h2
    exact ⟨by linarith, by linarith⟩

private lemma mem_seg_uw_iff {u v w p : ℝ × ℝ} (hD : rdet (w - v) (u - v) ≠ 0) :
    p ∈ segment ℝ u w ↔ inTri u v w p ∧ bB u v w p = 0 := by
  rw [on_segment]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hp1, hp2⟩
    have hA : bA u v w p = 1 - t := by rw [bA_affine hp1 hp2, bA_u hD, bA_w]; ring
    have hB : bB u v w p = 0 := by rw [bB_affine hp1 hp2, bB_u hD, bB_w hD]; ring
    have hC : bC u v w p = t := by rw [bC_affine hp1 hp2, bC_u, bC_w hD]; ring
    exact ⟨⟨by linarith, by linarith, by linarith⟩, hB⟩
  · rintro ⟨⟨hA, _, hC⟩, hB⟩
    have hsum : bA u v w p + bC u v w p = 1 := by simp [bB] at hB; linarith
    refine ⟨bC u v w p, ⟨hC, by linarith⟩, ?_⟩
    obtain ⟨h1, h2⟩ := bary_reconstruct (p := p) hD
    rw [hB, zero_mul, add_zero] at h1 h2
    have hAeq : bA u v w p = 1 - bC u v w p := by linarith
    rw [hAeq] at h1 h2
    exact ⟨by linarith, by linarith⟩

private lemma seg_avoid_subtri {u v w a b q : ℝ × ℝ} {c : ℝ}
    (hD : rdet (w - v) (u - v) ≠ 0) (hc : 0 ≤ c)
    (hq_seg : q ∈ segment ℝ a b)
    (hqA : 0 < bA u v w q) (hqB : c < bB u v w q) (hqC : 0 < bC u v w q)
    (ha_out : ¬ (inTri u v w a ∧ c < bB u v w a))
    (hb_out : ¬ (inTri u v w b ∧ c < bB u v w b))
    (h_uv : ∀ p ∈ segment ℝ a b, p ∈ segment ℝ u v → p = u)
    (h_vw : ∀ p ∈ segment ℝ a b, p ∈ segment ℝ v w → p = w) : False := by
  have step : ∀ x y : ℝ × ℝ,
      q ∈ segment ℝ x y →
      ¬ (inTri u v w x ∧ c < bB u v w x) →
      c < bB u v w x →
      (∀ p ∈ segment ℝ x y, p ∈ segment ℝ u v → p = u) →
      (∀ p ∈ segment ℝ x y, p ∈ segment ℝ v w → p = w) → False := by
    intro x y hqxy hx_out hxB huv hvw
    have hneg : bA u v w x < 0 ∨ bC u v w x < 0 := by
      by_contra! h
      exact hx_out ⟨⟨h.1, by linarith, h.2⟩, hxB⟩
    let sA : ℝ := if bA u v w x < 0 then (-bA u v w x) / (bA u v w q - bA u v w x) else 0
    let sC : ℝ := if bC u v w x < 0 then (-bC u v w x) / (bC u v w q - bC u v w x) else 0
    let s : ℝ := max sA sC
    have hsA_ge : 0 ≤ sA := by
      dsimp only [sA]; split_ifs with h
      · exact div_nonneg (by linarith) (by linarith)
      · exact le_refl 0
    have hsA_lt : sA < 1 := by
      dsimp only [sA]; split_ifs with h
      · rw [div_lt_one (by linarith)]; linarith
      · exact zero_lt_one
    have hsC_ge : 0 ≤ sC := by
      dsimp only [sC]; split_ifs with h
      · exact div_nonneg (by linarith) (by linarith)
      · exact le_refl 0
    have hsC_lt : sC < 1 := by
      dsimp only [sC]; split_ifs with h
      · rw [div_lt_one (by linarith)]; linarith
      · exact zero_lt_one
    have hs0 : 0 ≤ s := le_trans hsA_ge (le_max_left _ _)
    have hs1 : s < 1 := max_lt hsA_lt hsC_lt
    let p : ℝ × ℝ := (x.1 + s * (q.1 - x.1), x.2 + s * (q.2 - x.2))
    have hp_seg : p ∈ segment ℝ x y := by
      have hp_xq : p ∈ segment ℝ x q := (on_segment x q p).2 ⟨s, ⟨hs0, le_of_lt hs1⟩, rfl, rfl⟩
      exact (convex_segment x y).segment_subset (left_mem_seg x y) hqxy hp_xq
    have hpB : c < bB u v w p := by
      rw [bB_affine (a := x) (b := q) (t := s) rfl rfl]; nlinarith
    have hpA_ge : 0 ≤ bA u v w p := by
      rw [bA_affine (a := x) (b := q) (t := s) rfl rfl]
      by_cases hA : bA u v w x < 0
      · have hsA_eq : sA = (-bA u v w x) / (bA u v w q - bA u v w x) := if_pos hA
        have hs_ge : sA ≤ s := le_max_left _ _
        have hdenom : 0 < bA u v w q - bA u v w x := by linarith
        have hmul : -bA u v w x ≤ s * (bA u v w q - bA u v w x) := by
          have := mul_le_mul_of_nonneg_right hs_ge hdenom.le
          rwa [hsA_eq, div_mul_cancel₀ _ hdenom.ne'] at this
        linarith
      · have hAge : 0 ≤ bA u v w x := le_of_not_gt hA
        nlinarith
    have hpC_ge : 0 ≤ bC u v w p := by
      rw [bC_affine (a := x) (b := q) (t := s) rfl rfl]
      by_cases hC : bC u v w x < 0
      · have hsC_eq : sC = (-bC u v w x) / (bC u v w q - bC u v w x) := if_pos hC
        have hs_ge : sC ≤ s := le_max_right _ _
        have hdenom : 0 < bC u v w q - bC u v w x := by linarith
        have hmul : -bC u v w x ≤ s * (bC u v w q - bC u v w x) := by
          have := mul_le_mul_of_nonneg_right hs_ge hdenom.le
          rwa [hsC_eq, div_mul_cancel₀ _ hdenom.ne'] at this
        linarith
      · have hCge : 0 ≤ bC u v w x := le_of_not_gt hC
        nlinarith
    have hzero : bA u v w p = 0 ∨ bC u v w p = 0 := by
      rcases le_total sA sC with hle | hle
      · have hs_eq : s = sC := max_eq_right hle
        have hC : bC u v w x < 0 := by
          rcases hneg with hA | hC
          · by_contra hC'
            have hsC0 : sC = 0 := if_neg hC'
            have hsA_pos : 0 < sA := by
              rw [show sA = (-bA u v w x) / (bA u v w q - bA u v w x) from if_pos hA]
              exact div_pos (by linarith) (by linarith)
            linarith
          · exact hC
        right
        rw [bC_affine (a := x) (b := q) (t := s) rfl rfl, hs_eq]
        dsimp only [sC]
        rw [if_pos hC]
        have hdenom : bC u v w q - bC u v w x ≠ 0 := by linarith
        field_simp [hdenom]
        ring
      · have hs_eq : s = sA := max_eq_left hle
        have hA : bA u v w x < 0 := by
          rcases hneg with hA | hC
          · exact hA
          · by_contra hA'
            have hsA0 : sA = 0 := if_neg hA'
            have hsC_pos : 0 < sC := by
              rw [show sC = (-bC u v w x) / (bC u v w q - bC u v w x) from if_pos hC]
              exact div_pos (by linarith) (by linarith)
            linarith
        left
        rw [bA_affine (a := x) (b := q) (t := s) rfl rfl, hs_eq]
        dsimp only [sA]
        rw [if_pos hA]
        have hdenom : bA u v w q - bA u v w x ≠ 0 := by linarith
        field_simp [hdenom]
        ring
    rcases hzero with hA0 | hC0
    · have hp_vw : p ∈ segment ℝ v w := (mem_seg_vw_iff hD).2 ⟨⟨hpA_ge, by linarith, hpC_ge⟩, hA0⟩
      have hpw : p = w := hvw p hp_seg hp_vw
      rw [hpw, bB_w hD] at hpB; linarith
    · have hp_uv : p ∈ segment ℝ u v := (mem_seg_uv_iff hD).2 ⟨⟨hpA_ge, by linarith, hpC_ge⟩, hC0⟩
      have hpu : p = u := huv p hp_seg hp_uv
      rw [hpu, bB_u hD] at hpB; linarith
  obtain ⟨t, ⟨ht0, ht1⟩, hq1, hq2⟩ := (on_segment a b q).1 hq_seg
  have hqB_eq := bB_affine (u := u) (v := v) (w := w) hq1 hq2
  by_cases haB : c < bB u v w a
  · exact step a b hq_seg ha_out haB h_uv h_vw
  · have hbB : c < bB u v w b := by nlinarith
    exact step b a (seg_symm_mem.1 hq_seg) hb_out hbB
      (fun p hp => h_uv p (seg_symm_mem.1 hp))
      (fun p hp => h_vw p (seg_symm_mem.1 hp))

-- Section 2: Oriented backward ray-crossing functional

private noncomputable def rayBack (p a b : ℝ × ℝ) : ℤ :=
  if b.2 < p.2 ∧ p.2 < a.2 ∧ 0 < rdet (a - p) (b - p) then 1
  else if a.2 < p.2 ∧ p.2 < b.2 ∧ 0 < rdet (b - p) (a - p) then -1
  else 0

private lemma rayBack_antisymm (p a b : ℝ × ℝ) :
    rayBack p a b = -rayBack p b a := by
  unfold rayBack
  by_cases h1 : b.2 < p.2 ∧ p.2 < a.2 ∧ 0 < rdet (a - p) (b - p)
  · have h2 : ¬ (a.2 < p.2 ∧ p.2 < b.2 ∧ 0 < rdet (b - p) (a - p)) := by rintro ⟨h, _⟩; linarith
    rw [if_pos h1, if_neg h2, if_pos h1]; rfl
  · by_cases h2 : a.2 < p.2 ∧ p.2 < b.2 ∧ 0 < rdet (b - p) (a - p)
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]; rfl

private lemma rayBack_flipY (p a b : ℝ × ℝ) :
    rayBack (p.1, -p.2) (a.1, -a.2) (b.1, -b.2) = -rayBack p a b := by
  have hr1 : rdet ((a.1, -a.2) - (p.1, -p.2)) ((b.1, -b.2) - (p.1, -p.2)) =
      rdet (b - p) (a - p) := by
    simp only [rdet, Prod.fst_sub, Prod.snd_sub]; ring
  have hr2 : rdet ((b.1, -b.2) - (p.1, -p.2)) ((a.1, -a.2) - (p.1, -p.2)) =
      rdet (a - p) (b - p) := by
    simp only [rdet, Prod.fst_sub, Prod.snd_sub]; ring
  unfold rayBack
  simp only [hr1, hr2, neg_lt_neg_iff]
  by_cases h1 : b.2 < p.2 ∧ p.2 < a.2 ∧ 0 < rdet (a - p) (b - p)
  · have h2 : ¬ (p.2 < b.2 ∧ a.2 < p.2 ∧ 0 < rdet (b - p) (a - p)) := by rintro ⟨h, _⟩; linarith
    have h1' : p.2 < a.2 ∧ b.2 < p.2 ∧ 0 < rdet (a - p) (b - p) := ⟨h1.2.1, h1.1, h1.2.2⟩
    rw [if_neg h2, if_pos h1', if_pos h1]
  · by_cases h2 : a.2 < p.2 ∧ p.2 < b.2 ∧ 0 < rdet (b - p) (a - p)
    · have h2' : p.2 < b.2 ∧ a.2 < p.2 ∧ 0 < rdet (b - p) (a - p) := ⟨h2.2.1, h2.1, h2.2.2⟩
      rw [if_pos h2', if_neg h1, if_pos h2]; rfl
    · have h2' : ¬ (p.2 < b.2 ∧ a.2 < p.2 ∧ 0 < rdet (b - p) (a - p)) := fun h => h2 ⟨h.2.1, h.1, h.2.2⟩
      have h1' : ¬ (p.2 < a.2 ∧ b.2 < p.2 ∧ 0 < rdet (a - p) (b - p)) := fun h => h1 ⟨h.2.1, h.1, h.2.2⟩
      rw [if_neg h2', if_neg h1', if_neg h1, if_neg h2]; rfl

private lemma rayBack_tri_one_below (p a b c : ℝ × ℝ)
    (ha : a.2 < p.2) (hb : p.2 < b.2) (hc : p.2 < c.2) :
    0 ≤ rdet (b - a) (c - a) * (rayBack p a b + rayBack p b c + rayBack p c a : ℝ) := by
  have hbc : rayBack p b c = 0 := by
    unfold rayBack
    rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
  let xab : ℝ := a.1 + (p.2 - a.2) / (b.2 - a.2) * (b.1 - a.1)
  let xca : ℝ := a.1 + (p.2 - a.2) / (c.2 - a.2) * (c.1 - a.1)
  have hba_pos : 0 < b.2 - a.2 := by linarith
  have hca_pos : 0 < c.2 - a.2 := by linarith
  have hpa_pos : 0 < p.2 - a.2 := by linarith
  have hab_iff : 0 < rdet (b - p) (a - p) ↔ xab < p.1 := by
    have hmul : (b.2 - a.2) * (p.1 - xab) = rdet (b - p) (a - p) := by
      simp only [xab, rdet, Prod.fst_sub, Prod.snd_sub]
      field_simp [hba_pos.ne']
      ring
    constructor <;> (intro h; nlinarith)
  have hca_iff : 0 < rdet (c - p) (a - p) ↔ xca < p.1 := by
    have hmul : (c.2 - a.2) * (p.1 - xca) = rdet (c - p) (a - p) := by
      simp only [xca, rdet, Prod.fst_sub, Prod.snd_sub]
      field_simp [hca_pos.ne']
      ring
    constructor <;> (intro h; nlinarith)
  have hdiff : (b.2 - a.2) * (c.2 - a.2) * (xab - xca) =
      (p.2 - a.2) * rdet (b - a) (c - a) := by
    simp only [xab, xca, rdet, Prod.fst_sub, Prod.snd_sub]
    field_simp [hba_pos.ne', hca_pos.ne']
    ring
  have hab_val : rayBack p a b = if xab < p.1 then -1 else 0 := by
    unfold rayBack
    rw [if_neg (by intro h; linarith)]
    by_cases h : xab < p.1
    · rw [if_pos ⟨ha, hb, hab_iff.2 h⟩, if_pos h]
    · rw [if_neg (by intro h'; exact h (hab_iff.1 h'.2.2)), if_neg h]
  have hca_val : rayBack p c a = if xca < p.1 then 1 else 0 := by
    unfold rayBack
    by_cases h : xca < p.1
    · rw [if_pos ⟨ha, hc, hca_iff.2 h⟩, if_pos h]
    · rw [if_neg (by intro h'; exact h (hca_iff.1 h'.2.2)),
          if_neg (by intro h'; linarith), if_neg h]
  rw [hbc, hab_val, hca_val]
  by_cases h1 : xab < p.1 <;> by_cases h2 : xca < p.1
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte, Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero]
    have hlt : xab - xca < 0 := by linarith
    have hprod : (b.2 - a.2) * (c.2 - a.2) * (xab - xca) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hba_pos hca_pos) hlt
    have hr : rdet (b - a) (c - a) < 0 := by nlinarith [hdiff]
    nlinarith
  · simp only [h1, h2, ↓reduceIte, Int.cast_one, Int.cast_zero, zero_add]
    have hgt : 0 < xab - xca := by linarith
    have hprod : 0 < (b.2 - a.2) * (c.2 - a.2) * (xab - xca) :=
      mul_pos (mul_pos hba_pos hca_pos) hgt
    have hr : 0 < rdet (b - a) (c - a) := by nlinarith [hdiff]
    nlinarith
  · simp [h1, h2]

private lemma rayBack_triangle_sign (p a b c : ℝ × ℝ)
    (ha : a.2 ≠ p.2) (hb : b.2 ≠ p.2) (hc : c.2 ≠ p.2) :
    0 ≤ rdet (b - a) (c - a) * (rayBack p a b + rayBack p b c + rayBack p c a : ℝ) := by
  have flip_step : ∀ x y z : ℝ × ℝ,
      p.2 < x.2 → y.2 < p.2 → z.2 < p.2 →
      0 ≤ rdet (y - x) (z - x) * (rayBack p x y + rayBack p y z + rayBack p z x : ℝ) := by
    intro x y z hx hy hz
    have h := rayBack_tri_one_below (p.1, -p.2) (x.1, -x.2) (y.1, -y.2) (z.1, -z.2)
      (by linarith) (by linarith) (by linarith)
    rw [rayBack_flipY, rayBack_flipY, rayBack_flipY] at h
    have hr : rdet ((y.1, -y.2) - (x.1, -x.2)) ((z.1, -z.2) - (x.1, -x.2)) =
        -rdet (y - x) (z - x) := by
      simp only [rdet, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hr] at h
    push_cast at h ⊢
    linarith
  have hcyc1 : rdet (b - a) (c - a) = rdet (c - b) (a - b) := rdet_sub_cyclic a b c
  have hcyc2 : rdet (b - a) (c - a) = rdet (a - c) (b - c) := by rw [hcyc1, rdet_sub_cyclic]
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
  rcases lt_or_gt_of_ne hb with hb' | hb' <;>
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · have h1 : rayBack p a b = 0 := by unfold rayBack; rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
    have h2 : rayBack p b c = 0 := by unfold rayBack; rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
    have h3 : rayBack p c a = 0 := by unfold rayBack; rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
    simp [h1, h2, h3]
  · rw [hcyc2]
    have h := flip_step c a b hc' ha' hb'
    have hs : (rayBack p c a + rayBack p a b + rayBack p b c : ℝ) =
        (rayBack p a b + rayBack p b c + rayBack p c a : ℝ) := by ring
    rwa [← hs]
  · rw [hcyc1]
    have h := flip_step b c a hb' hc' ha'
    have hs : (rayBack p b c + rayBack p c a + rayBack p a b : ℝ) =
        (rayBack p a b + rayBack p b c + rayBack p c a : ℝ) := by ring
    rwa [← hs]
  · exact rayBack_tri_one_below p a b c ha' hb' hc'
  · exact flip_step a b c ha' hb' hc'
  · rw [hcyc1]
    have h := rayBack_tri_one_below p b c a hb' hc' ha'
    have hs : (rayBack p b c + rayBack p c a + rayBack p a b : ℝ) =
        (rayBack p a b + rayBack p b c + rayBack p c a : ℝ) := by ring
    rwa [← hs]
  · rw [hcyc2]
    have h := rayBack_tri_one_below p c a b hc' ha' hb'
    have hs : (rayBack p c a + rayBack p a b + rayBack p b c : ℝ) =
        (rayBack p a b + rayBack p b c + rayBack p c a : ℝ) := by ring
    rwa [← hs]
  · have h1 : rayBack p a b = 0 := by unfold rayBack; rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
    have h2 : rayBack p b c = 0 := by unfold rayBack; rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
    have h3 : rayBack p c a = 0 := by unfold rayBack; rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
    simp [h1, h2, h3]

-- Section 3: Simple polygon structure, lex-min corner, and cyclic rotation

private def prevVertex {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma next_prev {m : ℕ} (i : Fin m) : nextVertex (prevVertex i) = i := by
  ext
  simp only [nextVertex, prevVertex]
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hi : i.val < m := i.isLt
  by_cases h0 : i.val = 0
  · simp only [h0, zero_add]
    rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
  · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m),
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma prev_next {m : ℕ} (i : Fin m) : prevVertex (nextVertex i) = i := by
  ext
  simp only [nextVertex, prevVertex]
  have hi : i.val < m := i.isLt
  by_cases hlast : i.val + 1 = m
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m),
        show i.val + 1 + m - 1 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma nextVertex_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    nextVertex i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextVertex] at hv
  have hi := i.isLt
  by_cases hlast : i.val + 1 = m
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv; omega

private lemma nextVertex_injective {m : ℕ} : Function.Injective (@nextVertex m) := by
  intro i j h
  have := congrArg prevVertex h
  rwa [prev_next, prev_next] at this

private def edgeSeg {m : ℕ} (P : Fin m → ℤ × ℤ) (i : Fin m) : Set (ℝ × ℝ) :=
  segment ℝ (overReals (P i)) (overReals (P (nextVertex i)))

private structure SimplePoly {m : ℕ} (P : Fin m → ℤ × ℤ) : Prop where
  hm : 3 ≤ m
  inj : Function.Injective P
  disj : ∀ i j : Fin m, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
    Disjoint (edgeSeg P i) (edgeSeg P j)
  adj : ∀ i : Fin m, ∀ p : ℝ × ℝ,
    p ∈ edgeSeg P i → p ∈ edgeSeg P (nextVertex i) → p = overReals (P (nextVertex i))

private lemma SimplePoly.mem_edge_eq_endpoints {m : ℕ} {P : Fin m → ℤ × ℤ}
    (hP : SimplePoly P) (k i : Fin m) (hmem : overReals (P k) ∈ edgeSeg P i) :
    k = i ∨ k = nextVertex i := by
  by_contra h
  push Not at h
  rcases h with ⟨hki, hkni⟩
  have hmem_k : overReals (P k) ∈ edgeSeg P k := left_mem_seg _ _
  by_cases hnk : nextVertex k = i
  · have heq := hP.adj k (overReals (P k)) hmem_k (hnk ▸ hmem)
    rw [hnk] at heq
    exact hki (hP.inj (overReals_inj heq))
  · exact Set.disjoint_left.1 (hP.disj i k hki.symm hkni.symm hnk) hmem hmem_k

private lemma valid_to_simplePoly {n : ℕ} (hn : 15 < n) (x y : Equiv.Perm (Fin n))
    (hV : Valid (point x y)) : SimplePoly (point x y) where
  hm := by omega
  inj := by
    intro i j h
    have h1 : (x i).val + 1 = (x j).val + 1 := by
      have := congrArg Prod.fst h
      simpa [point] using this
    exact x.injective (Fin.ext (by omega))
  disj := hV.2
  adj := by
    intro i p hp1 hp2
    have hne : i ≠ nextVertex i := (nextVertex_ne_self (by omega) i).symm
    have hdet : det (point x y (nextVertex i) - point x y i)
        (point x y (nextVertex (nextVertex i)) - point x y (nextVertex i)) ≠ 0 :=
      hV.1 i (nextVertex i) hne
    obtain ⟨t1, _, h1x, h1y⟩ := (on_segment _ _ _).1 hp1
    obtain ⟨t2, _, h2x, h2y⟩ := (on_segment _ _ _).1 hp2
    have hD : rdet (overReals (point x y (nextVertex i)) - overReals (point x y i))
        (overReals (point x y (nextVertex (nextVertex i))) -
          overReals (point x y (nextVertex i))) ≠ 0 := by
      rw [← overReals_sub, ← overReals_sub, rdet_overReals]
      exact_mod_cast hdet
    set a := overReals (point x y i)
    set b := overReals (point x y (nextVertex i))
    set c := overReals (point x y (nextVertex (nextVertex i)))
    have hcx : (1 - t1) * (b.1 - a.1) + t2 * (c.1 - b.1) = 0 := by linarith
    have hcy : (1 - t1) * (b.2 - a.2) + t2 * (c.2 - b.2) = 0 := by linarith
    have ht2 : t2 * rdet (b - a) (c - b) = 0 := by
      have : t2 * ((b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)) =
          (b.1 - a.1) * ((1 - t1) * (b.2 - a.2) + t2 * (c.2 - b.2)) -
          (b.2 - a.2) * ((1 - t1) * (b.1 - a.1) + t2 * (c.1 - b.1)) := by ring
      rw [hcx, hcy] at this
      simpa [rdet] using this
    have ht20 : t2 = 0 := (mul_eq_zero.1 ht2).resolve_right hD
    ext <;> simp [h2x, h2y, ht20, b]

private def lexLt (a b : ℤ × ℤ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private lemma exists_lexMin {m : ℕ} (hm : 0 < m) (P : Fin m → ℤ × ℤ)
    (hinj : Function.Injective P) :
    ∃ i₀ : Fin m, ∀ j : Fin m, j ≠ i₀ → lexLt (P i₀) (P j) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i1, _, hi1⟩ := Finset.exists_min_image Finset.univ (fun i => (P i).1) hne
  let S := Finset.univ.filter fun i : Fin m => (P i).1 = (P i1).1
  have hSne : S.Nonempty := ⟨i1, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i₀, hi₀S, hi₀⟩ := Finset.exists_min_image S (fun i => (P i).2) hSne
  have hx₀ : (P i₀).1 = (P i1).1 := (Finset.mem_filter.1 hi₀S).2
  refine ⟨i₀, fun j hj => ?_⟩
  have hle : (P i₀).1 ≤ (P j).1 := hx₀.symm ▸ hi1 j (Finset.mem_univ j)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq.symm.trans hx₀⟩
    have hyle : (P i₀).2 ≤ (P j).2 := hi₀ j hjS
    rcases lt_or_eq_of_le hyle with hylt | hyeq
    · exact Or.inr ⟨heq, hylt⟩
    · exact absurd (hinj (Prod.ext heq hyeq)) hj.symm

private lemma lexMin_corner_ne_zero {m : ℕ} {P : Fin m → ℤ × ℤ} (hP : SimplePoly P)
    (hm : 3 ≤ m)
    (hmin : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → lexLt (P ⟨0, by omega⟩) (P j)) :
    det (P ⟨1, by omega⟩ - P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩ - P ⟨0, by omega⟩) ≠ 0 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  have hnext_im : nextVertex im = i0 := by
    ext; simp [nextVertex, im, i0, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hnext_i0 : nextVertex i0 = i1 := by
    ext; simp [nextVertex, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hlu : lexLt (P i0) (P im) :=
    hmin im (by intro h; have := congrArg Fin.val h; simp [im] at this; omega)
  have hlw : lexLt (P i0) (P i1) :=
    hmin i1 (by intro h; have := congrArg Fin.val h; simp [i1] at this)
  have hu_ne_v : P im ≠ P i0 := fun h => by
    have := hP.inj h; have := congrArg Fin.val this; simp [im, i0] at this; omega
  have hw_ne_v : P i1 ≠ P i0 := fun h => by
    have := hP.inj h; have := congrArg Fin.val this; simp [i1, i0] at this
  intro hdet
  set u := P im
  set v := P i0
  set w := P i1
  have hdet_eq : (w.1 - v.1) * (u.2 - v.2) = (w.2 - v.2) * (u.1 - v.1) := by
    simp only [det, Prod.fst_sub, Prod.snd_sub] at hdet; omega
  have hbad_u : overReals u ∈ segment ℝ (overReals v) (overReals w) → False := by
    intro hmem
    have hmem1 : overReals u ∈ edgeSeg P i0 := by simpa [edgeSeg, hnext_i0, v, w] using hmem
    have hmem2 : overReals u ∈ edgeSeg P im := left_mem_seg _ _
    have heq := hP.adj im (overReals u) hmem2 (by rwa [hnext_im])
    rw [hnext_im] at heq
    exact hu_ne_v (overReals_inj heq)
  have hbad_w : overReals w ∈ segment ℝ (overReals u) (overReals v) → False := by
    intro hmem
    have hmem1 : overReals w ∈ edgeSeg P im := by simpa [edgeSeg, hnext_im, u, v] using hmem
    have hmem2 : overReals w ∈ edgeSeg P i0 := by
      simpa [edgeSeg, hnext_i0] using right_mem_seg (overReals v) (overReals w)
    have heq := hP.adj im (overReals w) hmem1 (by rwa [hnext_im])
    rw [hnext_im] at heq
    exact hw_ne_v (overReals_inj heq)
  rcases hlu with hux | ⟨hux, huy⟩
  · rcases hlw with hwx | ⟨hwx, hwy⟩
    · rcases le_total u.1 w.1 with hle | hle
      · apply hbad_u; rw [on_segment]
        let t : ℝ := ((u.1 - v.1 : ℤ) : ℝ) / ((w.1 - v.1 : ℤ) : ℝ)
        have hwx_pos : (0 : ℝ) < ((w.1 - v.1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < w.1 - v.1)
        have hux_pos : (0 : ℝ) < ((u.1 - v.1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < u.1 - v.1)
        have hleR : ((u.1 - v.1 : ℤ) : ℝ) ≤ ((w.1 - v.1 : ℤ) : ℝ) := by exact_mod_cast (by omega : u.1 - v.1 ≤ w.1 - v.1)
        refine ⟨t, ⟨div_nonneg hux_pos.le hwx_pos.le, (div_le_one hwx_pos).2 hleR⟩, ?_, ?_⟩
        · dsimp only [t, overReals]; push_cast at hwx_pos ⊢; field_simp [hwx_pos.ne']; ring
        · have hdetR : ((w.1 - v.1 : ℤ) : ℝ) * ((u.2 - v.2 : ℤ) : ℝ) =
              ((w.2 - v.2 : ℤ) : ℝ) * ((u.1 - v.1 : ℤ) : ℝ) := by exact_mod_cast hdet_eq
          dsimp only [t, overReals]; push_cast at hdetR hwx_pos ⊢; field_simp [hwx_pos.ne']; linarith
      · apply hbad_w; rw [on_segment]
        let t : ℝ := 1 - ((w.1 - v.1 : ℤ) : ℝ) / ((u.1 - v.1 : ℤ) : ℝ)
        have hwx_pos : (0 : ℝ) < ((w.1 - v.1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < w.1 - v.1)
        have hux_pos : (0 : ℝ) < ((u.1 - v.1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < u.1 - v.1)
        have hleR : ((w.1 - v.1 : ℤ) : ℝ) ≤ ((u.1 - v.1 : ℤ) : ℝ) := by exact_mod_cast (by omega : w.1 - v.1 ≤ u.1 - v.1)
        have hdiv_le : ((w.1 - v.1 : ℤ) : ℝ) / ((u.1 - v.1 : ℤ) : ℝ) ≤ 1 := (div_le_one hux_pos).2 hleR
        have hdiv_ge : 0 ≤ ((w.1 - v.1 : ℤ) : ℝ) / ((u.1 - v.1 : ℤ) : ℝ) := div_nonneg hwx_pos.le hux_pos.le
        refine ⟨t, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · dsimp only [t, overReals]; push_cast at hux_pos ⊢; field_simp [hux_pos.ne']; ring
        · have hdetR : ((w.1 - v.1 : ℤ) : ℝ) * ((u.2 - v.2 : ℤ) : ℝ) =
              ((w.2 - v.2 : ℤ) : ℝ) * ((u.1 - v.1 : ℤ) : ℝ) := by exact_mod_cast hdet_eq
          dsimp only [t, overReals]; push_cast at hdetR hux_pos ⊢; field_simp [hux_pos.ne']; linarith
    · have : (w.2 - v.2) * (u.1 - v.1) = 0 := by rw [← hdet_eq, hwx]; ring
      nlinarith
  · rcases hlw with hwx | ⟨hwx, hwy⟩
    · have : (w.1 - v.1) * (u.2 - v.2) = 0 := by rw [hdet_eq, hux]; ring
      nlinarith
    · rcases le_total u.2 w.2 with hle | hle
      · apply hbad_u; rw [on_segment]
        let t : ℝ := ((u.2 - v.2 : ℤ) : ℝ) / ((w.2 - v.2 : ℤ) : ℝ)
        have hwy_pos : (0 : ℝ) < ((w.2 - v.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < w.2 - v.2)
        have huy_pos : (0 : ℝ) < ((u.2 - v.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < u.2 - v.2)
        have hleR : ((u.2 - v.2 : ℤ) : ℝ) ≤ ((w.2 - v.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : u.2 - v.2 ≤ w.2 - v.2)
        refine ⟨t, ⟨div_nonneg huy_pos.le hwy_pos.le, (div_le_one hwy_pos).2 hleR⟩, ?_, ?_⟩
        · dsimp only [overReals]; rw [← hux, ← hwx]; ring
        · dsimp only [t, overReals]; push_cast at hwy_pos ⊢; field_simp [hwy_pos.ne']; ring
      · apply hbad_w; rw [on_segment]
        let t : ℝ := 1 - ((w.2 - v.2 : ℤ) : ℝ) / ((u.2 - v.2 : ℤ) : ℝ)
        have hwy_pos : (0 : ℝ) < ((w.2 - v.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < w.2 - v.2)
        have huy_pos : (0 : ℝ) < ((u.2 - v.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < u.2 - v.2)
        have hleR : ((w.2 - v.2 : ℤ) : ℝ) ≤ ((u.2 - v.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : w.2 - v.2 ≤ u.2 - v.2)
        have hdiv_le : ((w.2 - v.2 : ℤ) : ℝ) / ((u.2 - v.2 : ℤ) : ℝ) ≤ 1 := (div_le_one huy_pos).2 hleR
        have hdiv_ge : 0 ≤ ((w.2 - v.2 : ℤ) : ℝ) / ((u.2 - v.2 : ℤ) : ℝ) := div_nonneg hwy_pos.le huy_pos.le
        refine ⟨t, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · dsimp only [overReals]; rw [← hux, ← hwx]; ring
        · dsimp only [t, overReals]; push_cast at huy_pos ⊢; field_simp [huy_pos.ne']; ring

-- Section 4: Cyclic shift of simple polygons

private def rotEquiv {m : ℕ} (i₀ : Fin m) : Fin m ≃ Fin m where
  toFun j := ⟨(i₀.val + j.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)⟩
  invFun k := ⟨(k.val + m - i₀.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)⟩
  left_inv j := by
    ext
    dsimp only
    have hi := i₀.isLt
    have hj := j.isLt
    by_cases h : i₀.val + j.val < m
    · rw [Nat.mod_eq_of_lt h, show i₀.val + j.val + m - i₀.val = j.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have h1 : (i₀.val + j.val) % m = i₀.val + j.val - m := by
        have hadd : i₀.val + j.val = (i₀.val + j.val - m) + m := by omega
        conv_lhs => rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i₀.val + j.val - m < m)]
      rw [h1, show i₀.val + j.val - m + m - i₀.val = j.val by omega, Nat.mod_eq_of_lt hj]
  right_inv k := by
    ext
    dsimp only
    have hi := i₀.isLt
    have hk := k.isLt
    by_cases h : i₀.val ≤ k.val
    · have h1 : (k.val + m - i₀.val) % m = k.val - i₀.val := by
        have hadd : k.val + m - i₀.val = (k.val - i₀.val) + m := by omega
        conv_lhs => rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - i₀.val < m)]
      rw [h1, show i₀.val + (k.val - i₀.val) = k.val by omega, Nat.mod_eq_of_lt hk]
    · have h1 : (k.val + m - i₀.val) % m = k.val + m - i₀.val :=
        Nat.mod_eq_of_lt (by omega : k.val + m - i₀.val < m)
      rw [h1, show i₀.val + (k.val + m - i₀.val) = k.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private lemma rotEquiv_zero {m : ℕ} (hm : 0 < m) (i₀ : Fin m) :
    rotEquiv i₀ ⟨0, hm⟩ = i₀ := by
  ext; simp [rotEquiv, Nat.mod_eq_of_lt i₀.isLt]

private lemma rotEquiv_next {m : ℕ} (i₀ j : Fin m) :
    rotEquiv i₀ (nextVertex j) = nextVertex (rotEquiv i₀ j) := by
  ext
  simp only [rotEquiv, nextVertex, Equiv.coe_fn_mk]
  have h1 : (i₀.val + (j.val + 1) % m) % m = (i₀.val + (j.val + 1)) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : ((i₀.val + j.val) % m + 1) % m = ((i₀.val + j.val) + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2, Nat.add_assoc]

private lemma simplePoly_rot {m : ℕ} {P : Fin m → ℤ × ℤ} (hP : SimplePoly P) (i₀ : Fin m) :
    SimplePoly (P ∘ rotEquiv i₀) where
  hm := hP.hm
  inj := hP.inj.comp (rotEquiv i₀).injective
  disj := by
    intro i j hij hni hnj
    have h1 : rotEquiv i₀ i ≠ rotEquiv i₀ j := fun h => hij ((rotEquiv i₀).injective h)
    have h2 : nextVertex (rotEquiv i₀ i) ≠ rotEquiv i₀ j := by
      rw [← rotEquiv_next]; exact fun h => hni ((rotEquiv i₀).injective h)
    have h3 : nextVertex (rotEquiv i₀ j) ≠ rotEquiv i₀ i := by
      rw [← rotEquiv_next]; exact fun h => hnj ((rotEquiv i₀).injective h)
    simpa only [edgeSeg, Function.comp_apply, rotEquiv_next] using hP.disj _ _ h1 h2 h3
  adj := by
    intro i p hp1 hp2
    have hp1' : p ∈ edgeSeg P (rotEquiv i₀ i) := by
      simpa only [edgeSeg, Function.comp_apply, rotEquiv_next] using hp1
    have hp2' : p ∈ edgeSeg P (nextVertex (rotEquiv i₀ i)) := by
      simpa only [edgeSeg, Function.comp_apply, rotEquiv_next] using hp2
    simpa only [Function.comp_apply, rotEquiv_next] using hP.adj (rotEquiv i₀ i) p hp1' hp2'

-- Section 5: Coherent triangulation specification and shared helpers

private def HasTriangulation {m : ℕ} (P : Fin m → ℤ × ℤ) (D₀ : ℤ) : Prop :=
  ∃ a b c : Fin (m - 2) → Fin m,
    (∀ j : Fin (m - 2), 0 < D₀ * det (P (b j) - P (a j)) (P (c j) - P (a j))) ∧
    ∀ w : Fin m → Fin m → ℤ, (∀ r s, w r s = -w s r) →
      ∑ i : Fin m, w i (nextVertex i) =
        ∑ j : Fin (m - 2), (w (a j) (b j) + w (b j) (c j) + w (c j) (a j))

private lemma hasTriangulation_rot {m : ℕ} {P : Fin m → ℤ × ℤ} {D₀ : ℤ} (i₀ : Fin m)
    (h : HasTriangulation (P ∘ rotEquiv i₀) D₀) : HasTriangulation P D₀ := by
  rcases h with ⟨a, b, c, harea, hsum⟩
  refine ⟨fun j => rotEquiv i₀ (a j), fun j => rotEquiv i₀ (b j), fun j => rotEquiv i₀ (c j),
    harea, fun w hw => ?_⟩
  let w' : Fin m → Fin m → ℤ := fun r s => w (rotEquiv i₀ r) (rotEquiv i₀ s)
  have hw' : ∀ r s, w' r s = -w' s r := fun r s => hw _ _
  have h1 := hsum w' hw'
  have h2 : ∑ i : Fin m, w (rotEquiv i₀ i) (nextVertex (rotEquiv i₀ i)) =
      ∑ i : Fin m, w i (nextVertex i) :=
    Equiv.sum_comp (rotEquiv i₀) (fun i => w i (nextVertex i))
  rw [← h2]
  simpa only [w', rotEquiv_next] using h1

private lemma hasTriangulation_scale {m : ℕ} {P : Fin m → ℤ × ℤ} {D₁ D₂ : ℤ}
    (hpos : 0 < D₁ * D₂) (h : HasTriangulation P D₁) : HasTriangulation P D₂ := by
  rcases h with ⟨a, b, c, harea, hsum⟩
  have hD1_ne : D₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at hpos; omega
  have hsq : 0 < D₁ * D₁ := mul_self_pos.2 hD1_ne
  refine ⟨a, b, c, fun j => ?_, hsum⟩
  have hprod : 0 < (D₁ * D₁) * (D₂ * det (P (b j) - P (a j)) (P (c j) - P (a j))) := by
    have heq : (D₁ * D₁) * (D₂ * det (P (b j) - P (a j)) (P (c j) - P (a j))) =
        (D₁ * D₂) * (D₁ * det (P (b j) - P (a j)) (P (c j) - P (a j))) := by ring
    rw [heq]
    exact mul_pos hpos (harea j)
  exact pos_of_mul_pos_right hprod hsq.le

private lemma edge_avoid_uv_vw {m : ℕ} {P : Fin m → ℤ × ℤ} (hP : SimplePoly P) (hm : 3 ≤ m)
    (r : Fin m) (hr0 : r.val ≠ 0) (hrm : r.val ≠ m - 1) :
    let u := overReals (P ⟨m - 1, by omega⟩)
    let v := overReals (P ⟨0, by omega⟩)
    let w := overReals (P ⟨1, by omega⟩)
    (∀ p ∈ edgeSeg P r, p ∈ segment ℝ u v → p = u) ∧
    (∀ p ∈ edgeSeg P r, p ∈ segment ℝ v w → p = w) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  have hnext_im : nextVertex im = i0 := by
    ext; simp [nextVertex, im, i0, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hnext_i0 : nextVertex i0 = i1 := by
    ext; simp [nextVertex, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < m)]
  constructor
  · intro p hpr hpuv
    have hp_im : p ∈ edgeSeg P im := by simpa [edgeSeg, hnext_im] using hpuv
    by_cases hnr : nextVertex r = im
    · have := hP.adj r p hpr (hnr ▸ hp_im)
      rwa [hnr] at this
    · have hne1 : r ≠ im := fun h => hrm (congrArg Fin.val h)
      have hne2 : nextVertex im ≠ r := by rw [hnext_im]; exact fun h => hr0 (congrArg Fin.val h).symm
      exact False.elim (Set.disjoint_left.1 (hP.disj r im hne1 hnr hne2) hpr hp_im)
  · intro p hpr hpvw
    have hp_i0 : p ∈ edgeSeg P i0 := by simpa [edgeSeg, hnext_i0] using hpvw
    by_cases hr1 : r = i1
    · have := hP.adj i0 p hp_i0 (by rwa [hnext_i0, ← hr1])
      rwa [hnext_i0] at this
    · have hne1 : i0 ≠ r := fun h => hr0 (congrArg Fin.val h).symm
      have hne2 : nextVertex i0 ≠ r := by rw [hnext_i0]; exact fun h => hr1 h.symm
      have hne3 : nextVertex r ≠ i0 := by
        intro h
        have := congrArg prevVertex h
        rw [prev_next] at this
        have hp0 : prevVertex i0 = im := by
          ext; simp [prevVertex, i0, im, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        rw [hp0] at this
        exact hrm (congrArg Fin.val this)
      exact False.elim (Set.disjoint_left.1 (hP.disj i0 r hne1 hne2 hne3) hp_i0 hpr)

-- Section 6: Case 2 (interior diagonal split)

private lemma case2_diag_split {m : ℕ} (hm4 : 4 ≤ m) {P : Fin m → ℤ × ℤ} (hP : SimplePoly P)
    (hmin : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → lexLt (P ⟨0, by omega⟩) (P j))
    (ih : ∀ m' < m, ∀ Q : Fin m' → ℤ × ℤ, SimplePoly Q →
      ∀ i₀ : Fin m', (∀ j : Fin m', j ≠ i₀ → lexLt (Q i₀) (Q j)) →
        HasTriangulation Q (det (Q (nextVertex i₀) - Q i₀) (Q (prevVertex i₀) - Q i₀)))
    (k : Fin m) (hk2 : 2 ≤ k.val) (hkm2 : k.val ≤ m - 2)
    (hkin : inTri (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
      (overReals (P ⟨1, by omega⟩)) (overReals (P k)))
    (hkmax : ∀ j : Fin m, 2 ≤ j.val → j.val ≤ m - 2 →
      inTri (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
        (overReals (P ⟨1, by omega⟩)) (overReals (P j)) →
      bB (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
        (overReals (P ⟨1, by omega⟩)) (overReals (P j)) ≤
      bB (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
        (overReals (P ⟨1, by omega⟩)) (overReals (P k))) :
    HasTriangulation P
      (det (P ⟨1, by omega⟩ - P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩ - P ⟨0, by omega⟩)) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let D₀ : ℤ := det (P i1 - P i0) (P im - P i0)
  have hD₀ : D₀ ≠ 0 := lexMin_corner_ne_zero hP (by omega) hmin
  let u : ℝ × ℝ := overReals (P im)
  let v : ℝ × ℝ := overReals (P i0)
  let w : ℝ × ℝ := overReals (P i1)
  let z : ℝ × ℝ := overReals (P k)
  have hDR : rdet (w - v) (u - v) ≠ 0 := by
    have : rdet (w - v) (u - v) = (D₀ : ℝ) := by
      dsimp only [u, v, w, D₀]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
    rw [this]; exact_mod_cast hD₀
  have hnext_im : nextVertex im = i0 := by
    ext; simp [nextVertex, im, i0, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hnext_i0 : nextVertex i0 = i1 := by
    ext; simp [nextVertex, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hzA : 0 < bA u v w z := by
    rcases lt_or_eq_of_le hkin.1 with h | h
    · exact h
    · have hmem : overReals (P k) ∈ edgeSeg P i0 := by
        have := (mem_seg_vw_iff hDR).2 ⟨hkin, h.symm⟩
        simpa [edgeSeg, hnext_i0, v, w] using this
      rcases hP.mem_edge_eq_endpoints k i0 hmem with heq | heq
      · have := congrArg Fin.val heq; simp [i0] at this; omega
      · rw [hnext_i0] at heq; have := congrArg Fin.val heq; simp [i1] at this; omega
  have hzC : 0 < bC u v w z := by
    rcases lt_or_eq_of_le hkin.2.2 with h | h
    · exact h
    · have hmem : overReals (P k) ∈ edgeSeg P im := by
        have := (mem_seg_uv_iff hDR).2 ⟨hkin, h.symm⟩
        simpa [edgeSeg, hnext_im, u, v] using this
      rcases hP.mem_edge_eq_endpoints k im hmem with heq | heq
      · have := congrArg Fin.val heq; simp [im] at this; omega
      · rw [hnext_im] at heq; have := congrArg Fin.val heq; simp [i0] at this; omega
  have hzB_lt : bB u v w z < 1 := by simp only [bB]; linarith
  have hdiag_clean : ∀ r : Fin m, ∀ q : ℝ × ℝ,
      q ∈ segment ℝ v z → q ∈ edgeSeg P r →
      (q = v ∧ (r = i0 ∨ r = im)) ∨ (q = z ∧ (r = k ∨ nextVertex r = k)) := by
    intro r q hqvz hqr
    obtain ⟨t, ⟨ht0, ht1⟩, hq1, hq2⟩ := (on_segment v z q).1 hqvz
    by_cases ht_zero : t = 0
    · have hqv : q = v := by ext <;> simp [hq1, hq2, ht_zero]
      rw [hqv] at hqr
      rcases hP.mem_edge_eq_endpoints i0 r hqr with h | h
      · left; exact ⟨hqv, Or.inl h.symm⟩
      · left; refine ⟨hqv, Or.inr ?_⟩
        have := congrArg prevVertex h; rw [prev_next] at this
        have hp0 : prevVertex i0 = im := by
          ext; simp [prevVertex, i0, im, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        rw [hp0] at this; exact this.symm
    · by_cases ht_one : t = 1
      · have hqz : q = z := by ext <;> simp [hq1, hq2, ht_one]
        rw [hqz] at hqr
        rcases hP.mem_edge_eq_endpoints k r hqr with h | h
        · right; exact ⟨hqz, Or.inl h.symm⟩
        · right; exact ⟨hqz, Or.inr h.symm⟩
      · exfalso
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_one
        have hqA : 0 < bA u v w q := by rw [bA_affine hq1 hq2, bA_v]; nlinarith
        have hqC : 0 < bC u v w q := by rw [bC_affine hq1 hq2, bC_v]; nlinarith
        have hqB : bB u v w z < bB u v w q := by rw [bB_affine hq1 hq2, bB_v]; nlinarith
        by_cases hr0 : r.val = 0
        · have hr_eq : r = i0 := Fin.ext hr0; rw [hr_eq] at hqr
          have hA0 := ((mem_seg_vw_iff hDR).1 (by simpa [edgeSeg, hnext_i0, v, w] using hqr)).2
          linarith
        · by_cases hrm : r.val = m - 1
          · have hr_eq : r = im := Fin.ext hrm; rw [hr_eq] at hqr
            have hC0 := ((mem_seg_uv_iff hDR).1 (by simpa [edgeSeg, hnext_im, u, v] using hqr)).2
            linarith
          · have h_avoid := edge_avoid_uv_vw hP (by omega) r hr0 hrm
            have hout : ∀ j : Fin m, j ≠ i0 →
                ¬ (inTri u v w (overReals (P j)) ∧ bB u v w z < bB u v w (overReals (P j))) := by
              intro j hj0 ⟨hjin, hjb⟩
              by_cases hj1 : j.val = 1
              · have : j = i1 := Fin.ext hj1; rw [this] at hjb
                change bB u v w z < bB u v w w at hjb; rw [bB_w hDR] at hjb; linarith [hkin.2.1]
              · by_cases hjm : j.val = m - 1
                · have : j = im := Fin.ext hjm; rw [this] at hjb
                  change bB u v w z < bB u v w u at hjb; rw [bB_u hDR] at hjb; linarith [hkin.2.1]
                · have hj0' : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
                  have hjlt := j.isLt
                  linarith [hkmax j (by omega) (by omega) hjin]
            have hr_ne0 : r ≠ i0 := fun h => hr0 (congrArg Fin.val h)
            have hnr_ne0 : nextVertex r ≠ i0 := by
              intro h; have := congrArg Fin.val h; simp only [nextVertex, i0] at this
              have hrlt := r.isLt; rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < m)] at this; omega
            exact seg_avoid_subtri hDR hkin.2.1 hqr hqA hqB hqC
              (hout r hr_ne0) (hout (nextVertex r) hnr_ne0) h_avoid.1 h_avoid.2
  set m1 : ℕ := k.val + 1 with hm1_def
  set m2 : ℕ := m - k.val + 1 with hm2_def
  have hm1_ge : 3 ≤ m1 := by omega
  have hm1_lt : m1 < m := by omega
  have hm2_ge : 3 ≤ m2 := by omega
  have hm2_lt : m2 < m := by omega
  let ι1 : Fin m1 → Fin m := fun j => ⟨j.val, by have := j.isLt; omega⟩
  let ι2 : Fin m2 → Fin m := fun j =>
    if j.val = 0 then i0 else ⟨k.val + j.val - 1, by have := j.isLt; omega⟩
  have hι1_inj : Function.Injective ι1 := by
    intro a b h
    exact Fin.ext (by simpa [ι1] using congrArg Fin.val h)
  have hι2_inj : Function.Injective ι2 := by
    intro a b h
    dsimp only [ι2] at h
    split_ifs at h with ha hb hb
    · exact Fin.ext (by omega)
    · have := congrArg Fin.val h; simp [i0] at this; omega
    · have := congrArg Fin.val h; simp [i0] at this; omega
    · have hval : k.val + a.val - 1 = k.val + b.val - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
  let P1 : Fin m1 → ℤ × ℤ := P ∘ ι1
  let P2 : Fin m2 → ℤ × ℤ := P ∘ ι2
  have hP1_edge : ∀ j : Fin m1,
      (j.val < k.val ∧ edgeSeg P1 j = edgeSeg P (ι1 j) ∧
        ι1 (nextVertex j) = nextVertex (ι1 j)) ∨
      (j.val = k.val ∧ edgeSeg P1 j = segment ℝ z v ∧
        ι1 j = k ∧ ι1 (nextVertex j) = i0) := by
    intro j
    have hjlt := j.isLt
    by_cases hj : j.val < k.val
    · left
      have hnj : ι1 (nextVertex j) = nextVertex (ι1 j) := by
        ext; simp [ι1, nextVertex, Nat.mod_eq_of_lt (by omega : j.val + 1 < m1),
          Nat.mod_eq_of_lt (by omega : j.val + 1 < m)]
      exact ⟨hj, by simp [edgeSeg, P1, hnj], hnj⟩
    · right
      have hjk : j.val = k.val := by omega
      have hnj : nextVertex j = ⟨0, by omega⟩ := by
        ext; simp [nextVertex, hjk, show k.val + 1 = m1 by omega]
      have hιj : ι1 j = k := Fin.ext hjk
      have hιnj : ι1 (nextVertex j) = i0 := by rw [hnj]
      exact ⟨hjk, by simp [edgeSeg, P1, hιj, hιnj, z, v], hιj, hιnj⟩
  have hP2_edge : ∀ j : Fin m2,
      (j.val = 0 ∧ edgeSeg P2 j = segment ℝ v z ∧
        ι2 j = i0 ∧ ι2 (nextVertex j) = k) ∨
      (0 < j.val ∧ edgeSeg P2 j = edgeSeg P (ι2 j) ∧
        ι2 (nextVertex j) = nextVertex (ι2 j)) := by
    intro j
    have hjlt := j.isLt
    by_cases hj : j.val = 0
    · left
      have hnj : nextVertex j = ⟨1, by omega⟩ := by
        ext; simp [nextVertex, hj, Nat.mod_eq_of_lt (by omega : 1 < m2)]
      have hιj : ι2 j = i0 := by dsimp only [ι2]; rw [if_pos hj]
      have hιnj : ι2 (nextVertex j) = k := by rw [hnj]; ext; simp [ι2]
      exact ⟨hj, by simp [edgeSeg, P2, hιj, hιnj, v, z], hιj, hιnj⟩
    · right
      have hjpos : 0 < j.val := by omega
      have hιj_val : (ι2 j).val = k.val + j.val - 1 := by dsimp only [ι2]; rw [if_neg hj]
      have hnj : ι2 (nextVertex j) = nextVertex (ι2 j) := by
        by_cases hlast : j.val + 1 = m2
        · have h1 : nextVertex j = ⟨0, by omega⟩ := by ext; simp [nextVertex, hlast]
          have h2 : (ι2 j).val = m - 1 := by omega
          rw [h1]; ext
          dsimp only [ι2, nextVertex, i0]
          rw [if_pos rfl, h2, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
        · have h1 : (nextVertex j).val = j.val + 1 := by
            simp [nextVertex, Nat.mod_eq_of_lt (by omega : j.val + 1 < m2)]
          have hιnj_val : (ι2 (nextVertex j)).val = k.val + (nextVertex j).val - 1 := by
            dsimp only [ι2]; rw [if_neg (by omega)]
          ext
          rw [hιnj_val, h1]
          dsimp only [nextVertex]
          rw [hιj_val, Nat.mod_eq_of_lt (by omega : k.val + j.val - 1 + 1 < m)]
          omega
      exact ⟨hjpos, by simp [edgeSeg, P2, hnj], hnj⟩
  have hP1 : SimplePoly P1 := {
    hm := hm1_ge
    inj := hP.inj.comp hι1_inj
    disj := by
      intro a b hab hna hnb
      rcases hP1_edge a with ⟨ha, ha_seg, ha_nxt⟩ | ⟨ha, ha_seg, ha_k, _⟩ <;>
      rcases hP1_edge b with ⟨hb, hb_seg, hb_nxt⟩ | ⟨hb, hb_seg, hb_k, _⟩
      · rw [ha_seg, hb_seg]
        refine hP.disj (ι1 a) (ι1 b) (fun h => hab (hι1_inj h)) ?_ ?_
        · rw [← ha_nxt]; exact fun h => hna (hι1_inj h)
        · rw [← hb_nxt]; exact fun h => hnb (hι1_inj h)
      · rw [ha_seg, hb_seg, Set.disjoint_left]
        intro q hqa hqb
        rcases hdiag_clean (ι1 a) q (seg_symm_mem.1 hqb) hqa with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩
        · have ha0 : a.val = 0 := congrArg Fin.val h1
          exact hnb (Fin.ext (by simp [nextVertex, hb, show k.val + 1 = m1 by omega, ha0]))
        · have := congrArg Fin.val h1; simp [ι1, im] at this; omega
        · have := congrArg Fin.val h1; simp [ι1] at this; omega
        · exact hna (hι1_inj (by rw [ha_nxt, h1, hb_k]))
      · rw [ha_seg, hb_seg, Set.disjoint_left]
        intro q hqa hqb
        rcases hdiag_clean (ι1 b) q (seg_symm_mem.1 hqa) hqb with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩
        · have hb0 : b.val = 0 := congrArg Fin.val h1
          exact hna (Fin.ext (by simp [nextVertex, ha, show k.val + 1 = m1 by omega, hb0]))
        · have := congrArg Fin.val h1; simp [ι1, im] at this; omega
        · have := congrArg Fin.val h1; simp [ι1] at this; omega
        · exact hnb (hι1_inj (by rw [hb_nxt, h1, ha_k]))
      · exact absurd (Fin.ext (by omega)) hab
    adj := by
      intro a p hp1 hp2
      rcases hP1_edge a with ⟨ha, ha_seg, ha_nxt⟩ | ⟨ha, ha_seg, _, ha_0⟩
      · rcases hP1_edge (nextVertex a) with ⟨_, hb_seg, _⟩ | ⟨_, hb_seg, hb_k, _⟩
        · rw [ha_seg] at hp1; rw [hb_seg, ha_nxt] at hp2
          simpa [P1, ha_nxt] using hP.adj (ι1 a) p hp1 hp2
        · rw [ha_seg] at hp1; rw [hb_seg] at hp2
          have hnxt_k : nextVertex (ι1 a) = k := by rw [← ha_nxt, hb_k]
          rcases hdiag_clean (ι1 a) p (seg_symm_mem.1 hp2) hp1 with ⟨_, h1 | h1⟩ | ⟨hpz, _⟩
          · have ha0 : a.val = 0 := congrArg Fin.val h1
            have := congrArg Fin.val hnxt_k
            simp [ι1, nextVertex, ha0, Nat.mod_eq_of_lt (by omega : 1 < m)] at this; omega
          · have := congrArg Fin.val h1; simp [ι1, im] at this; omega
          · simpa [P1, hb_k, z] using hpz
      · have hna0 : nextVertex a = ⟨0, by omega⟩ := by
          ext; simp [nextVertex, ha, show k.val + 1 = m1 by omega]
        rcases hP1_edge (nextVertex a) with ⟨_, hb_seg, _⟩ | ⟨hb, _, _, _⟩
        · rw [ha_seg] at hp1; rw [hb_seg, hna0] at hp2
          rcases hdiag_clean (ι1 ⟨0, by omega⟩) p (seg_symm_mem.1 hp1) hp2 with ⟨hpv, _⟩ | ⟨_, h1 | h1⟩
          · simpa [P1, ha_0, v] using hpv
          · have := congrArg Fin.val h1; simp [ι1] at this; omega
          · have := congrArg Fin.val h1
            simp [ι1, nextVertex, Nat.mod_eq_of_lt (by omega : 1 < m)] at this; omega
        · rw [hna0] at hb; simp at hb; omega
  }
  have hP2 : SimplePoly P2 := {
    hm := hm2_ge
    inj := hP.inj.comp hι2_inj
    disj := by
      intro a b hab hna hnb
      rcases hP2_edge a with ⟨ha, ha_seg, _, _⟩ | ⟨ha, ha_seg, ha_nxt⟩ <;>
      rcases hP2_edge b with ⟨hb, hb_seg, _, _⟩ | ⟨hb, hb_seg, hb_nxt⟩
      · exact absurd (Fin.ext (by omega)) hab
      · rw [ha_seg, hb_seg, Set.disjoint_left]
        intro q hqa hqb
        have hb0 : b.val ≠ 0 := by omega
        have hblt := b.isLt
        have hιb_val : (ι2 b).val = k.val + b.val - 1 := by dsimp only [ι2]; rw [if_neg hb0]
        rcases hdiag_clean (ι2 b) q hqa hqb with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩
        · have := congrArg Fin.val h1; rw [hιb_val] at this; simp [i0] at this; omega
        · have := congrArg Fin.val h1; rw [hιb_val] at this; simp [im] at this
          have hbl : b.val + 1 = m2 := by omega
          exact hnb (Fin.ext (by simp [nextVertex, hbl, ha]))
        · have := congrArg Fin.val h1; rw [hιb_val] at this
          have hb1 : b.val = 1 := by omega
          exact hna (Fin.ext (by simp [nextVertex, ha, hb1, Nat.mod_eq_of_lt (by omega : 1 < m2)]))
        · have := congrArg Fin.val h1
          by_cases hbl : b.val + 1 = m2
          · simp [nextVertex, hιb_val, show k.val + b.val - 1 + 1 = m by omega] at this; omega
          · simp [nextVertex, hιb_val, Nat.mod_eq_of_lt (by omega : k.val + b.val - 1 + 1 < m)] at this
            omega
      · rw [ha_seg, hb_seg, Set.disjoint_left]
        intro q hqa hqb
        have ha0 : a.val ≠ 0 := by omega
        have halt := a.isLt
        have hιa_val : (ι2 a).val = k.val + a.val - 1 := by dsimp only [ι2]; rw [if_neg ha0]
        rcases hdiag_clean (ι2 a) q hqb hqa with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩
        · have := congrArg Fin.val h1; rw [hιa_val] at this; simp [i0] at this; omega
        · have := congrArg Fin.val h1; rw [hιa_val] at this; simp [im] at this
          have hal : a.val + 1 = m2 := by omega
          exact hna (Fin.ext (by simp [nextVertex, hal, hb]))
        · have := congrArg Fin.val h1; rw [hιa_val] at this
          have ha1 : a.val = 1 := by omega
          exact hnb (Fin.ext (by simp [nextVertex, hb, ha1, Nat.mod_eq_of_lt (by omega : 1 < m2)]))
        · have := congrArg Fin.val h1
          by_cases hal : a.val + 1 = m2
          · simp [nextVertex, hιa_val, show k.val + a.val - 1 + 1 = m by omega] at this; omega
          · simp [nextVertex, hιa_val, Nat.mod_eq_of_lt (by omega : k.val + a.val - 1 + 1 < m)] at this
            omega
      · rw [ha_seg, hb_seg]
        refine hP.disj (ι2 a) (ι2 b) (fun h => hab (hι2_inj h)) ?_ ?_
        · rw [← ha_nxt]; exact fun h => hna (hι2_inj h)
        · rw [← hb_nxt]; exact fun h => hnb (hι2_inj h)
    adj := by
      intro a p hp1 hp2
      rcases hP2_edge a with ⟨ha, ha_seg, _, ha_k⟩ | ⟨ha, ha_seg, ha_nxt⟩
      · have hna1 : (nextVertex a).val = 1 := by
          simp [nextVertex, ha, Nat.mod_eq_of_lt (by omega : 1 < m2)]
        rcases hP2_edge (nextVertex a) with ⟨hb, _, _, _⟩ | ⟨_, hb_seg, _⟩
        · omega
        · rw [ha_seg] at hp1; rw [hb_seg, ha_k] at hp2
          rcases hdiag_clean k p hp1 hp2 with ⟨_, h1 | h1⟩ | ⟨hpz, _⟩
          · have := congrArg Fin.val h1; simp [i0] at this; omega
          · have := congrArg Fin.val h1; simp [im] at this; omega
          · simpa [P2, ha_k, z] using hpz
      · rcases hP2_edge (nextVertex a) with ⟨_, hb_seg, hb_0, _⟩ | ⟨_, hb_seg, _⟩
        · rw [ha_seg] at hp1; rw [hb_seg] at hp2
          have hnxt_0 : nextVertex (ι2 a) = i0 := by rw [← ha_nxt, hb_0]
          have hιa_im : ι2 a = im := by
            have := congrArg prevVertex hnxt_0; rw [prev_next] at this
            have hp0 : prevVertex i0 = im := by
              ext; simp [prevVertex, i0, im, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            rwa [hp0] at this
          rcases hdiag_clean (ι2 a) p hp2 hp1 with ⟨hpv, _⟩ | ⟨_, h1 | h1⟩
          · simpa [P2, hb_0, v] using hpv
          · rw [hιa_im] at h1; have := congrArg Fin.val h1; simp [im] at this; omega
          · rw [hnxt_0] at h1; have := congrArg Fin.val h1; simp [i0] at this; omega
        · rw [ha_seg] at hp1; rw [hb_seg, ha_nxt] at hp2
          simpa [P2, ha_nxt] using hP.adj (ι2 a) p hp1 hp2
  }
  have hP1_min : ∀ j : Fin m1, j ≠ ⟨0, by omega⟩ → lexLt (P1 ⟨0, by omega⟩) (P1 j) := by
    intro j hj
    exact hmin (ι1 j) fun h => hj (Fin.ext (by simpa [ι1] using congrArg Fin.val h))
  have hP2_min : ∀ j : Fin m2, j ≠ ⟨0, by omega⟩ → lexLt (P2 ⟨0, by omega⟩) (P2 j) := by
    intro j hj
    have h0 : P2 ⟨0, by omega⟩ = P i0 := by simp [P2, ι2]
    rw [h0]
    exact hmin (ι2 j) fun h => hj (hι2_inj (h.trans (by dsimp only [ι2]; rw [if_pos rfl])))
  have htri1 := ih m1 hm1_lt P1 hP1 ⟨0, by omega⟩ hP1_min
  have htri2 := ih m2 hm2_lt P2 hP2 ⟨0, by omega⟩ hP2_min
  have hD1_eq : det (P1 (nextVertex ⟨0, by omega⟩) - P1 ⟨0, by omega⟩)
      (P1 (prevVertex ⟨0, by omega⟩) - P1 ⟨0, by omega⟩) = det (P i1 - P i0) (P k - P i0) := by
    have h1 : ι1 (nextVertex ⟨0, by omega⟩) = i1 := by
      ext; simp [ι1, nextVertex, i1, Nat.mod_eq_of_lt (by omega : 1 < m1)]
    have h2 : ι1 (prevVertex ⟨0, by omega⟩) = k := by
      ext; simp [ι1, prevVertex, show m1 - 1 = k.val by omega, Nat.mod_eq_of_lt (by omega : k.val < m1)]
    simp only [P1, Function.comp_apply, h1, h2]; rfl
  have hD2_eq : det (P2 (nextVertex ⟨0, by omega⟩) - P2 ⟨0, by omega⟩)
      (P2 (prevVertex ⟨0, by omega⟩) - P2 ⟨0, by omega⟩) = det (P k - P i0) (P im - P i0) := by
    have h0 : ι2 ⟨0, by omega⟩ = i0 := by simp [ι2]
    have h1 : ι2 (nextVertex ⟨0, by omega⟩) = k := by
      ext; simp [ι2, nextVertex, Nat.mod_eq_of_lt (by omega : 1 < m2)]
    have h2 : ι2 (prevVertex ⟨0, by omega⟩) = im := by
      have hpv : (prevVertex (⟨0, by omega⟩ : Fin m2)).val = m2 - 1 := by
        simp [prevVertex, Nat.mod_eq_of_lt (by omega : m2 - 1 < m2)]
      ext; simp only [ι2, hpv, show m2 - 1 ≠ 0 by omega, ↓reduceIte, im]; omega
    simp only [P2, Function.comp_apply, h0, h1, h2]
  have hD1_sign : 0 < det (P i1 - P i0) (P k - P i0) * D₀ := by
    have hR : ((det (P i1 - P i0) (P k - P i0) * D₀ : ℤ) : ℝ) = bA u v w z * (D₀ : ℝ) ^ 2 := by
      have h1 : (det (P i1 - P i0) (P k - P i0) : ℝ) = rdet (w - v) (z - v) := by
        dsimp only [w, v, z]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
      have h2 : (D₀ : ℝ) = rdet (w - v) (u - v) := by
        dsimp only [D₀, w, v, u]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
      push_cast; rw [h1, bA, ← h2]
      have hD0R : (D₀ : ℝ) ≠ 0 := by exact_mod_cast hD₀
      field_simp [hD0R]
    have hposR : (0 : ℝ) < ((det (P i1 - P i0) (P k - P i0) * D₀ : ℤ) : ℝ) := by
      rw [hR]; exact mul_pos hzA (sq_pos_of_ne_zero (by exact_mod_cast hD₀))
    exact_mod_cast hposR
  have hD2_sign : 0 < det (P k - P i0) (P im - P i0) * D₀ := by
    have hR : ((det (P k - P i0) (P im - P i0) * D₀ : ℤ) : ℝ) = bC u v w z * (D₀ : ℝ) ^ 2 := by
      have h1 : (det (P k - P i0) (P im - P i0) : ℝ) = rdet (z - v) (u - v) := by
        dsimp only [z, v, u]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
      have h2 : (D₀ : ℝ) = rdet (w - v) (u - v) := by
        dsimp only [D₀, w, v, u]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
      push_cast; rw [h1, bC, ← h2]
      have hD0R : (D₀ : ℝ) ≠ 0 := by exact_mod_cast hD₀
      field_simp [hD0R]
    have hposR : (0 : ℝ) < ((det (P k - P i0) (P im - P i0) * D₀ : ℤ) : ℝ) := by
      rw [hR]; exact mul_pos hzC (sq_pos_of_ne_zero (by exact_mod_cast hD₀))
    exact_mod_cast hposR
  rw [hD1_eq] at htri1
  rw [hD2_eq] at htri2
  rcases hasTriangulation_scale hD1_sign htri1 with ⟨a1, b1, c1, harea1, hsum1⟩
  rcases hasTriangulation_scale hD2_sign htri2 with ⟨a2, b2, c2, harea2, hsum2⟩
  have hcnt : (m1 - 2) + (m2 - 2) = m - 2 := by omega
  let a : Fin (m - 2) → Fin m := fun j =>
    if h : j.val < m1 - 2 then ι1 (a1 ⟨j.val, h⟩) else ι2 (a2 ⟨j.val - (m1 - 2), by have := j.isLt; omega⟩)
  let b : Fin (m - 2) → Fin m := fun j =>
    if h : j.val < m1 - 2 then ι1 (b1 ⟨j.val, h⟩) else ι2 (b2 ⟨j.val - (m1 - 2), by have := j.isLt; omega⟩)
  let c : Fin (m - 2) → Fin m := fun j =>
    if h : j.val < m1 - 2 then ι1 (c1 ⟨j.val, h⟩) else ι2 (c2 ⟨j.val - (m1 - 2), by have := j.isLt; omega⟩)
  refine ⟨a, b, c, ?_, ?_⟩
  · intro j
    dsimp only [a, b, c]
    split_ifs with h
    · exact harea1 ⟨j.val, h⟩
    · exact harea2 ⟨j.val - (m1 - 2), by have := j.isLt; omega⟩
  · intro wf hwf
    let wf1 : Fin m1 → Fin m1 → ℤ := fun r s => wf (ι1 r) (ι1 s)
    let wf2 : Fin m2 → Fin m2 → ℤ := fun r s => wf (ι2 r) (ι2 s)
    have hs1 := hsum1 wf1 (fun r s => hwf _ _)
    have hs2 := hsum2 wf2 (fun r s => hwf _ _)
    have htri_sum :
        ∑ j : Fin (m - 2), (wf (a j) (b j) + wf (b j) (c j) + wf (c j) (a j)) =
        (∑ j : Fin (m1 - 2), (wf1 (a1 j) (b1 j) + wf1 (b1 j) (c1 j) + wf1 (c1 j) (a1 j))) +
        (∑ j : Fin (m2 - 2), (wf2 (a2 j) (b2 j) + wf2 (b2 j) (c2 j) + wf2 (c2 j) (a2 j))) := by
      let e : Fin (m1 - 2) ⊕ Fin (m2 - 2) ≃ Fin (m - 2) := (finSumFinEquiv).trans (finCongr hcnt)
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (e (Sum.inl j)).val = j.val := by simp [e]
        simp [a, b, c, wf1, hj, j.isLt]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (e (Sum.inr j)).val = (m1 - 2) + j.val := by simp [e]
        have hnot : ¬ (m1 - 2) + j.val < m1 - 2 := by omega
        have hsub : (m1 - 2) + j.val - (m1 - 2) = j.val := by omega
        simp [a, b, c, wf2, hj, hnot, hsub]
    rw [htri_sum, ← hs1, ← hs2]
    have hb1 : ∑ j : Fin m1, wf1 j (nextVertex j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k.val), wf j (nextVertex j)) +
          wf k i0 := by
      have hk_mem : (⟨k.val, by omega⟩ : Fin m1) ∈ (Finset.univ : Finset (Fin m1)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hk_mem, add_comm]
      congr 1
      · refine Finset.sum_bij (fun j _ => ι1 j) ?_ ?_ ?_ ?_
        · intro j hj
          have hne : j ≠ ⟨k.val, by omega⟩ := (Finset.mem_erase.1 hj).1
          have hjlt := j.isLt
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            dsimp only [ι1]; have : j.val ≠ k.val := fun h => hne (Fin.ext h); omega⟩
        · intro j1 _ j2 _ h; exact hι1_inj h
        · intro j hj
          have hjlt : j.val < k.val := (Finset.mem_filter.1 hj).2
          refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.2 ⟨fun h => by
            have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, rfl⟩
        · intro j hj
          have hne : j ≠ ⟨k.val, by omega⟩ := (Finset.mem_erase.1 hj).1
          have hjlt : j.val < k.val := by
            have := j.isLt; have : j.val ≠ k.val := fun h => hne (Fin.ext h); omega
          rcases hP1_edge j with ⟨_, _, hnxt⟩ | ⟨heq, _, _, _⟩
          · simp [wf1, hnxt]
          · omega
      · rcases hP1_edge ⟨k.val, by omega⟩ with ⟨hlt, _, _⟩ | ⟨_, _, h1, h2⟩
        · simp at hlt
        · dsimp only [wf1]; rw [h1, h2]
    have hb2 : ∑ j : Fin m2, wf2 j (nextVertex j) =
        wf i0 k +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < k.val), wf j (nextVertex j) := by
      have h0_mem : (⟨0, by omega⟩ : Fin m2) ∈ (Finset.univ : Finset (Fin m2)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0_mem]
      congr 1
      · rcases hP2_edge ⟨0, by omega⟩ with ⟨_, _, h1, h2⟩ | ⟨hpos, _, _⟩
        · dsimp only [wf2]; rw [h1, h2]
        · simp at hpos
      · refine Finset.sum_bij (fun j _ => ι2 j) ?_ ?_ ?_ ?_
        · intro j hj
          have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.1 hj).1
          have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
          have hιj : (ι2 j).val = k.val + j.val - 1 := by dsimp only [ι2]; rw [if_neg hj0]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hιj]; omega⟩
        · intro j1 _ j2 _ h; exact hι2_inj h
        · intro j hj
          have hjge : ¬ j.val < k.val := (Finset.mem_filter.1 hj).2
          have hjlt := j.isLt
          refine ⟨⟨j.val - k.val + 1, by omega⟩, Finset.mem_erase.2 ⟨fun h => by
            have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩, ?_⟩
          ext; simp only [ι2, Nat.succ_ne_zero, ↓reduceIte]; omega
        · intro j hj
          have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.1 hj).1
          have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
          rcases hP2_edge j with ⟨heq, _, _, _⟩ | ⟨_, _, hnxt⟩
          · omega
          · simp [wf2, hnxt]
    rw [hb1, hb2]
    have hcancel : wf k i0 + wf i0 k = 0 := by rw [hwf k i0]; ring
    have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin m => j.val < k.val) (f := fun j => wf j (nextVertex j))
    linarith

-- Section 7: Case 1 (empty ear clip and orientation matching)

private lemma case1_ear_clean {m : ℕ} (hm4 : 4 ≤ m) {P : Fin m → ℤ × ℤ} (hP : SimplePoly P)
    (hmin : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → lexLt (P ⟨0, by omega⟩) (P j))
    (hSempty : ∀ k : Fin m, 2 ≤ k.val → k.val ≤ m - 2 →
      ¬ inTri (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
        (overReals (P ⟨1, by omega⟩)) (overReals (P k))) :
    let u := overReals (P ⟨m - 1, by omega⟩)
    let v := overReals (P ⟨0, by omega⟩)
    let w := overReals (P ⟨1, by omega⟩)
    (∀ r : Fin m, r.val ≠ 0 → r.val ≠ m - 1 → ∀ q ∈ edgeSeg P r,
      ¬ (0 < bA u v w q ∧ 0 < bB u v w q ∧ 0 < bC u v w q)) ∧
    (∀ r : Fin m, r.val ≠ 0 → r.val ≠ m - 1 → ∀ q ∈ edgeSeg P r,
      q ∈ segment ℝ u w → (q = u ∧ r.val = m - 2) ∨ (q = w ∧ r.val = 1)) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let D₀ : ℤ := det (P i1 - P i0) (P im - P i0)
  have hD₀ : D₀ ≠ 0 := lexMin_corner_ne_zero hP (by omega) hmin
  let u : ℝ × ℝ := overReals (P im)
  let v : ℝ × ℝ := overReals (P i0)
  let w : ℝ × ℝ := overReals (P i1)
  have hDR : rdet (w - v) (u - v) ≠ 0 := by
    have : rdet (w - v) (u - v) = (D₀ : ℝ) := by
      dsimp only [u, v, w, D₀]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
    rw [this]; exact_mod_cast hD₀
  have hear_int : ∀ r : Fin m, r.val ≠ 0 → r.val ≠ m - 1 → ∀ q ∈ edgeSeg P r,
      ¬ (0 < bA u v w q ∧ 0 < bB u v w q ∧ 0 < bC u v w q) := by
    intro r hr0 hrm q hqr ⟨hqA, hqB, hqC⟩
    have h_avoid := edge_avoid_uv_vw hP (by omega) r hr0 hrm
    have hout : ∀ j : Fin m, j ≠ i0 →
        ¬ (inTri u v w (overReals (P j)) ∧ 0 < bB u v w (overReals (P j))) := by
      intro j hj0 ⟨hjin, hjb⟩
      by_cases hj1 : j.val = 1
      · have : j = i1 := Fin.ext hj1; rw [this] at hjb
        change 0 < bB u v w w at hjb; rw [bB_w hDR] at hjb; linarith
      · by_cases hjm : j.val = m - 1
        · have : j = im := Fin.ext hjm; rw [this] at hjb
          change 0 < bB u v w u at hjb; rw [bB_u hDR] at hjb; linarith
        · exact hSempty j (by have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega)
            (by have := j.isLt; omega) hjin
    have hr_ne0 : r ≠ i0 := fun h => hr0 (congrArg Fin.val h)
    have hnr_ne0 : nextVertex r ≠ i0 := by
      intro h; have := congrArg Fin.val h; simp only [nextVertex, i0] at this
      have hrlt := r.isLt; rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < m)] at this; omega
    exact seg_avoid_subtri hDR (le_refl 0) hqr hqA hqB hqC
      (hout r hr_ne0) (hout (nextVertex r) hnr_ne0) h_avoid.1 h_avoid.2
  refine ⟨hear_int, ?_⟩
  intro r hr0 hrm q hqr hquw
  by_cases hqu : q = u
  · rw [hqu] at hqr
    rcases hP.mem_edge_eq_endpoints im r hqr with h | h
    · exact absurd (congrArg Fin.val h).symm hrm
    · left; refine ⟨hqu, ?_⟩
      have := congrArg Fin.val h; simp only [nextVertex, im] at this
      have hrlt := r.isLt; rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < m)] at this; omega
  · by_cases hqw : q = w
    · rw [hqw] at hqr
      rcases hP.mem_edge_eq_endpoints i1 r hqr with h | h
      · right; exact ⟨hqw, (congrArg Fin.val h).symm⟩
      · exfalso
        have := congrArg Fin.val h; simp only [nextVertex, i1] at this
        have hrlt := r.isLt; rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < m)] at this; omega
    · exfalso
      obtain ⟨hqin, hqB0⟩ := (mem_seg_uw_iff hDR).1 hquw
      have hqA_pos : 0 < bA u v w q := by
        rcases lt_or_eq_of_le hqin.1 with h | h
        · exact h
        · exfalso; apply hqw
          have hqC1 : bC u v w q = 1 := by simp [bB] at hqB0; linarith
          obtain ⟨h1, h2⟩ := bary_reconstruct (p := q) hDR
          ext <;> simp [h1, h2, ← h, hqB0, hqC1]
      have hqC_pos : 0 < bC u v w q := by
        rcases lt_or_eq_of_le hqin.2.2 with h | h
        · exact h
        · exfalso; apply hqu
          have hqA1 : bA u v w q = 1 := by simp [bB] at hqB0; linarith
          obtain ⟨h1, h2⟩ := bary_reconstruct (p := q) hDR
          ext <;> simp [h1, h2, ← h, hqB0, hqA1]
      obtain ⟨t0, ⟨ht00, ht01⟩, hq1, hq2⟩ := (on_segment _ _ q).1 hqr
      set a := overReals (P r)
      set b := overReals (P (nextVertex r))
      have hnot_ep : ∀ j : Fin m, overReals (P j) ≠ q := by
        intro j hj
        by_cases hj0 : j.val = 0
        · have : j = i0 := Fin.ext hj0; rw [this] at hj; change v = q at hj
          rw [← hj, bB_v] at hqB0; norm_num at hqB0
        · by_cases hj1 : j.val = 1
          · exact hqw (by rw [← hj]; congr 2; exact Fin.ext hj1)
          · by_cases hjm : j.val = m - 1
            · exact hqu (by rw [← hj]; congr 2; exact Fin.ext hjm)
            · exact hSempty j (by omega) (by have := j.isLt; omega) (hj.symm ▸ hqin)
      have ht0_pos : 0 < t0 := by
        refine lt_of_le_of_ne ht00 fun h => hnot_ep r ?_
        ext <;> simp [hq1, hq2, ← h, a]
      have ht0_lt : t0 < 1 := by
        refine lt_of_le_of_ne ht01 fun h => hnot_ep (nextVertex r) ?_
        ext <;> simp [hq1, hq2, h, b]
      have hqB_eq : bB u v w q = (1 - t0) * bB u v w a + t0 * bB u v w b := bB_affine hq1 hq2
      have nudge_pos : ∀ x : ℝ × ℝ, x ∈ edgeSeg P r → 0 < bB u v w x → False := by
        intro x hxr hxB
        let δ : ℝ := min (1 / 2)
          (min (bA u v w q / (|bA u v w x - bA u v w q| + 1))
               (bC u v w q / (|bC u v w x - bC u v w q| + 1)))
        have hδ_pos : 0 < δ := by
          refine lt_min (by norm_num) (lt_min ?_ ?_)
          · exact div_pos hqA_pos (by positivity)
          · exact div_pos hqC_pos (by positivity)
        have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        let q' : ℝ × ℝ := (q.1 + δ * (x.1 - q.1), q.2 + δ * (x.2 - q.2))
        have hq'_seg : q' ∈ edgeSeg P r :=
          (convex_segment a b).segment_subset hqr hxr ((on_segment q x q').2 ⟨δ, ⟨hδ_pos.le, hδ_le1⟩, rfl, rfl⟩)
        have hq'B : 0 < bB u v w q' := by
          rw [bB_affine (a := q) (b := x) (t := δ) rfl rfl, hqB0]; nlinarith
        have hq'A : 0 < bA u v w q' := by
          rw [bA_affine (a := q) (b := x) (t := δ) rfl rfl]
          have hδA : δ ≤ bA u v w q / (|bA u v w x - bA u v w q| + 1) :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hden : 0 < |bA u v w x - bA u v w q| + 1 := by positivity
          have hmul : δ * (|bA u v w x - bA u v w q| + 1) ≤ bA u v w q := by
            have := mul_le_mul_of_nonneg_right hδA hden.le
            rwa [div_mul_cancel₀ _ hden.ne'] at this
          have habs : -(bA u v w x - bA u v w q) ≤ |bA u v w x - bA u v w q| := neg_le_abs _
          nlinarith
        have hq'C : 0 < bC u v w q' := by
          rw [bC_affine (a := q) (b := x) (t := δ) rfl rfl]
          have hδC : δ ≤ bC u v w q / (|bC u v w x - bC u v w q| + 1) :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hden : 0 < |bC u v w x - bC u v w q| + 1 := by positivity
          have hmul : δ * (|bC u v w x - bC u v w q| + 1) ≤ bC u v w q := by
            have := mul_le_mul_of_nonneg_right hδC hden.le
            rwa [div_mul_cancel₀ _ hden.ne'] at this
          have habs : -(bC u v w x - bC u v w q) ≤ |bC u v w x - bC u v w q| := neg_le_abs _
          nlinarith
        exact hear_int r hr0 hrm q' hq'_seg ⟨hq'A, hq'B, hq'C⟩
      by_cases haB : 0 < bB u v w a
      · exact nudge_pos a (left_mem_seg a b) haB
      · by_cases hbB : 0 < bB u v w b
        · exact nudge_pos b (right_mem_seg a b) hbB
        · have haB_le : bB u v w a ≤ 0 := le_of_not_gt haB
          have hbB_le : bB u v w b ≤ 0 := le_of_not_gt hbB
          have haB0 : bB u v w a = 0 := by nlinarith
          have hbB0 : bB u v w b = 0 := by nlinarith
          have hout_uw : ∀ j : Fin m, bB u v w (overReals (P j)) = 0 →
              bA u v w (overReals (P j)) ≤ 0 ∨ 1 ≤ bA u v w (overReals (P j)) := by
            intro j hjB
            by_contra! h
            have hjC : 0 ≤ bC u v w (overReals (P j)) := by simp [bB] at hjB; linarith
            have hjin : inTri u v w (overReals (P j)) := ⟨h.1.le, hjB.ge, hjC⟩
            by_cases hj0 : j.val = 0
            · have : j = i0 := Fin.ext hj0; rw [this] at hjB
              change bB u v w v = 0 at hjB; rw [bB_v] at hjB; norm_num at hjB
            · by_cases hj1 : j.val = 1
              · have : j = i1 := Fin.ext hj1; rw [this] at h
                change 0 < bA u v w w ∧ _ at h; rw [bA_w] at h; linarith
              · by_cases hjm : j.val = m - 1
                · have : j = im := Fin.ext hjm; rw [this] at h
                  change _ ∧ bA u v w u < 1 at h; rw [bA_u hDR] at h; linarith
                · exact hSempty j (by omega) (by have := j.isLt; omega) hjin
          have hqA_lt1 : bA u v w q < 1 := by simp [bB] at hqB0; linarith
          have hqA_eq : bA u v w q = (1 - t0) * bA u v w a + t0 * bA u v w b := bA_affine hq1 hq2
          have ha_out := hout_uw r haB0
          have hb_out := hout_uw (nextVertex r) hbB0
          have hboth_in : u ∈ edgeSeg P r ∧ w ∈ edgeSeg P r := by
            have hline : ∀ p : ℝ × ℝ, bB u v w p = 0 →
                (bA u v w a ≤ bA u v w p ∧ bA u v w p ≤ bA u v w b) ∨
                (bA u v w b ≤ bA u v w p ∧ bA u v w p ≤ bA u v w a) →
                bA u v w a ≠ bA u v w b → p ∈ edgeSeg P r := by
              intro p hpB hbet hne
              let s : ℝ := (bA u v w p - bA u v w a) / (bA u v w b - bA u v w a)
              have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := by
                rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hpos : 0 < bA u v w b - bA u v w a :=
                    lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.2 hne.symm))
                  exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
                · have hneg : bA u v w b - bA u v w a < 0 :=
                    lt_of_le_of_ne (by linarith) (sub_ne_zero.2 hne.symm)
                  exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le,
                    (div_le_one_of_neg hneg).2 (by linarith)⟩
              change p ∈ segment ℝ a b
              rw [on_segment]
              refine ⟨s, hs01, ?_, ?_⟩
              · obtain ⟨hp1, _⟩ := bary_reconstruct (p := p) hDR
                obtain ⟨ha1, _⟩ := bary_reconstruct (p := a) hDR
                obtain ⟨hb1, _⟩ := bary_reconstruct (p := b) hDR
                have hC_p : bC u v w p = 1 - bA u v w p := by simp [bB] at hpB; linarith
                have hC_a : bC u v w a = 1 - bA u v w a := by simp [bB] at haB0; linarith
                have hC_b : bC u v w b = 1 - bA u v w b := by simp [bB] at hbB0; linarith
                rw [hpB, hC_p] at hp1; rw [haB0, hC_a] at ha1; rw [hbB0, hC_b] at hb1
                have hden : bA u v w b - bA u v w a ≠ 0 := sub_ne_zero.2 hne.symm
                dsimp only [s]; rw [hp1, ha1, hb1]; field_simp [hden]; ring
              · obtain ⟨_, hp2⟩ := bary_reconstruct (p := p) hDR
                obtain ⟨_, ha2⟩ := bary_reconstruct (p := a) hDR
                obtain ⟨_, hb2⟩ := bary_reconstruct (p := b) hDR
                have hC_p : bC u v w p = 1 - bA u v w p := by simp [bB] at hpB; linarith
                have hC_a : bC u v w a = 1 - bA u v w a := by simp [bB] at haB0; linarith
                have hC_b : bC u v w b = 1 - bA u v w b := by simp [bB] at hbB0; linarith
                rw [hpB, hC_p] at hp2; rw [haB0, hC_a] at ha2; rw [hbB0, hC_b] at hb2
                have hden : bA u v w b - bA u v w a ≠ 0 := sub_ne_zero.2 hne.symm
                dsimp only [s]; rw [hp2, ha2, hb2]; field_simp [hden]; ring
            rcases ha_out with ha0 | ha1 <;> rcases hb_out with hb0 | hb1
            · exfalso; nlinarith
            · exact ⟨hline u (bB_u hDR) (Or.inl ⟨by rw [bA_u hDR]; linarith, by rw [bA_u hDR]; linarith⟩) (by linarith),
                     hline w (bB_w hDR) (Or.inl ⟨by rw [bA_w]; linarith, by rw [bA_w]; linarith⟩) (by linarith)⟩
            · exact ⟨hline u (bB_u hDR) (Or.inr ⟨by rw [bA_u hDR]; linarith, by rw [bA_u hDR]; linarith⟩) (by linarith),
                     hline w (bB_w hDR) (Or.inr ⟨by rw [bA_w]; linarith, by rw [bA_w]; linarith⟩) (by linarith)⟩
            · exfalso; nlinarith
          rcases hP.mem_edge_eq_endpoints im r hboth_in.1 with h1 | h1 <;>
          rcases hP.mem_edge_eq_endpoints i1 r hboth_in.2 with h2 | h2
          · exact hrm (congrArg Fin.val h1).symm
          · exact hrm (congrArg Fin.val h1).symm
          · have h1v := congrArg Fin.val h1
            have h2v := congrArg Fin.val h2
            simp only [nextVertex, im, i1] at h1v h2v
            have hrlt := r.isLt
            rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < m)] at h1v; omega
          · have := h1.trans h2.symm
            have := congrArg Fin.val this; simp [im, i1] at this; omega

private lemma case1_cross_gt {u v w d pa pb : ℝ × ℝ} {lam B : ℝ}
    (hDR : rdet (w - v) (u - v) ≠ 0)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hd_eq : d = (1 - lam) • (u - v) + lam • (w - v))
    (hnd_pos : 0 < d.1 * d.1 + d.2 * d.2)
    (hL_a : 1 ≤ B * (pa.1 - v.1) + (pa.2 - v.2))
    (hL_b : 1 ≤ B * (pb.1 - v.1) + (pb.2 - v.2))
    (hL_d : 1 ≤ B * d.1 + d.2)
    (havoid_int : ∀ q ∈ segment ℝ pa pb, ¬ (0 < bA u v w q ∧ 0 < bB u v w q ∧ 0 < bC u v w q))
    (havoid_uw : ∀ q ∈ segment ℝ pa pb, q ∈ segment ℝ u w → q = u ∨ q = w) :
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p =>
      (d.1 * (p.1 - v.1) + d.2 * (p.2 - v.2), -d.2 * (p.1 - v.1) + d.1 * (p.2 - v.2))
    let a := Φ pa
    let b := Φ pb
    ((a.2 < 0 ∧ 0 < b.2) ∨ (b.2 < 0 ∧ 0 < a.2)) →
    d.1 * d.1 + d.2 * d.2 < a.1 + (0 - a.2) / (b.2 - a.2) * (b.1 - a.1) := by
  intro Φ a b hstraddle
  set nd : ℝ := d.1 * d.1 + d.2 * d.2
  have hba_ne : b.2 - a.2 ≠ 0 := by rcases hstraddle with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  let s : ℝ := (0 - a.2) / (b.2 - a.2)
  have hs0 : 0 < s := by
    dsimp only [s]; rcases hstraddle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hs1 : s < 1 := by
    dsimp only [s]; rcases hstraddle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_one_of_neg (by linarith)]; linarith
  let p : ℝ × ℝ := (pa.1 + s * (pb.1 - pa.1), pa.2 + s * (pb.2 - pa.2))
  have hp_seg : p ∈ segment ℝ pa pb := (on_segment pa pb p).2 ⟨s, ⟨hs0.le, hs1.le⟩, rfl, rfl⟩
  have hΦp : Φ p = (a.1 + s * (b.1 - a.1), 0) := by
    ext
    · simp only [Φ, p, a, b]; ring
    · have h2 : (Φ p).2 = a.2 + s * (b.2 - a.2) := by simp only [Φ, p, a, b]; ring
      rw [h2]; dsimp only [s]; field_simp [hba_ne]; ring
  have hΦp2 : (Φ p).2 = 0 := by rw [hΦp]
  have hp_inv : p.1 = v.1 + ((Φ p).1 / nd) * d.1 ∧ p.2 = v.2 + ((Φ p).1 / nd) * d.2 := by
    dsimp only [Φ] at hΦp2 ⊢
    constructor
    · have hid : (d.1 * (p.1 - v.1) + d.2 * (p.2 - v.2)) * d.1 -
          (-d.2 * (p.1 - v.1) + d.1 * (p.2 - v.2)) * d.2 = nd * (p.1 - v.1) := by
        dsimp only [nd]; ring
      rw [hΦp2, zero_mul, sub_zero] at hid
      field_simp [hnd_pos.ne']; linarith
    · have hid : (d.1 * (p.1 - v.1) + d.2 * (p.2 - v.2)) * d.2 +
          (-d.2 * (p.1 - v.1) + d.1 * (p.2 - v.2)) * d.1 = nd * (p.2 - v.2) := by
        dsimp only [nd]; ring
      rw [hΦp2, zero_mul, add_zero] at hid
      field_simp [hnd_pos.ne']; linarith
  obtain ⟨hp1, hp2⟩ := hp_inv
  set t : ℝ := (Φ p).1 / nd
  have ht_eq : (Φ p).1 = a.1 + s * (b.1 - a.1) := by rw [hΦp]
  suffices ht_gt : 1 < t by
    have : t * nd = a.1 + s * (b.1 - a.1) := by rw [← ht_eq]; exact div_mul_cancel₀ _ hnd_pos.ne'
    nlinarith
  by_contra! ht_le
  rcases lt_or_eq_of_le ht_le with ht_lt | ht_eq1
  · by_cases ht_pos : 0 < t
    · have hM1 : (v + d).1 = u.1 + lam * (w.1 - u.1) := by
        rw [hd_eq]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]; ring
      have hM2 : (v + d).2 = u.2 + lam * (w.2 - u.2) := by
        rw [hd_eq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]; ring
      have hM_A : bA u v w (v + d) = 1 - lam := by rw [bA_affine hM1 hM2, bA_u hDR, bA_w]; ring
      have hM_C : bC u v w (v + d) = lam := by rw [bC_affine hM1 hM2, bC_u, bC_w hDR]; ring
      have hM_B : bB u v w (v + d) = 0 := by simp [bB, hM_A, hM_C]
      have hp1' : p.1 = v.1 + t * ((v + d).1 - v.1) := by simp [hp1]
      have hp2' : p.2 = v.2 + t * ((v + d).2 - v.2) := by simp [hp2]
      have hpA : 0 < bA u v w p := by rw [bA_affine hp1' hp2', bA_v, hM_A]; nlinarith
      have hpC : 0 < bC u v w p := by rw [bC_affine hp1' hp2', bC_v, hM_C]; nlinarith
      have hpB : 0 < bB u v w p := by rw [bB_affine hp1' hp2', bB_v, hM_B]; nlinarith
      exact havoid_int p hp_seg ⟨hpA, hpB, hpC⟩
    · have ht_nonpos : t ≤ 0 := le_of_not_gt ht_pos
      have hLp_le : B * (p.1 - v.1) + (p.2 - v.2) ≤ 0 := by
        rw [hp1, hp2, show B * (v.1 + t * d.1 - v.1) + (v.2 + t * d.2 - v.2) =
          t * (B * d.1 + d.2) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg ht_nonpos (by linarith)
      have hLp_ge : 1 ≤ B * (p.1 - v.1) + (p.2 - v.2) := by
        have hcomb : B * (p.1 - v.1) + (p.2 - v.2) =
            (1 - s) * (B * (pa.1 - v.1) + (pa.2 - v.2)) +
              s * (B * (pb.1 - v.1) + (pb.2 - v.2)) := by
          simp only [p]; ring
        rw [hcomb]
        have h1 := mul_le_mul_of_nonneg_left hL_a (show 0 ≤ 1 - s by linarith)
        have h2 := mul_le_mul_of_nonneg_left hL_b hs0.le
        linarith
      linarith
  · have hp_uw : p ∈ segment ℝ u w := by
      rw [on_segment]
      refine ⟨lam, ⟨hlam0.le, hlam1.le⟩, ?_, ?_⟩
      · rw [hp1, ht_eq1, hd_eq]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]; ring
      · rw [hp2, ht_eq1, hd_eq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]; ring
    rcases havoid_uw p hp_seg hp_uw with hpu | hpw
    · have h0 : (Φ u).2 = 0 := hpu ▸ hΦp2
      have hdu : (Φ u).2 = lam * rdet (w - v) (u - v) := by
        simp only [Φ, hd_eq, rdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hdu] at h0
      exact mul_ne_zero hlam0.ne' hDR h0
    · have h0 : (Φ w).2 = 0 := hpw ▸ hΦp2
      have hdw : (Φ w).2 = -(1 - lam) * rdet (w - v) (u - v) := by
        simp only [Φ, hd_eq, rdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hdw] at h0
      exact mul_ne_zero (by linarith) hDR h0

private lemma case1_orientation_match {m : ℕ} (hm4 : 4 ≤ m) {P : Fin m → ℤ × ℤ} (hP : SimplePoly P)
    (hmin : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → lexLt (P ⟨0, by omega⟩) (P j))
    (hear_int : ∀ r : Fin m, r.val ≠ 0 → r.val ≠ m - 1 → ∀ q ∈ edgeSeg P r,
      ¬ (0 < bA (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
            (overReals (P ⟨1, by omega⟩)) q ∧
         0 < bB (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
            (overReals (P ⟨1, by omega⟩)) q ∧
         0 < bC (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
            (overReals (P ⟨1, by omega⟩)) q))
    (hear_uw : ∀ r : Fin m, r.val ≠ 0 → r.val ≠ m - 1 → ∀ q ∈ edgeSeg P r,
      q ∈ segment ℝ (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨1, by omega⟩)) →
      (q = overReals (P ⟨m - 1, by omega⟩) ∧ r.val = m - 2) ∨
      (q = overReals (P ⟨1, by omega⟩) ∧ r.val = 1))
    {D₀' : ℤ}
    (htri' : HasTriangulation (fun j : Fin (m - 1) => P ⟨j.val + 1, by have := j.isLt; omega⟩) D₀') :
    0 < D₀' * det (P ⟨1, by omega⟩ - P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩ - P ⟨0, by omega⟩) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let D₀ : ℤ := det (P i1 - P i0) (P im - P i0)
  have hD₀ : D₀ ≠ 0 := lexMin_corner_ne_zero hP (by omega) hmin
  let u : ℝ × ℝ := overReals (P im)
  let v : ℝ × ℝ := overReals (P i0)
  let w : ℝ × ℝ := overReals (P i1)
  have hDR : rdet (w - v) (u - v) ≠ 0 := by
    have : rdet (w - v) (u - v) = (D₀ : ℝ) := by
      dsimp only [u, v, w, D₀]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
    rw [this]; exact_mod_cast hD₀
  set m' : ℕ := m - 1 with hm'_def
  let ι' : Fin m' → Fin m := fun j => ⟨j.val + 1, by have := j.isLt; omega⟩
  let P' : Fin m' → ℤ × ℤ := fun j => P (ι' j)
  have hD₀'_ne : D₀' ≠ 0 := by
    rcases htri' with ⟨a', b', c', harea', _⟩
    have h0 := harea' ⟨0, by omega⟩
    intro h; rw [h, zero_mul] at h0; omega
  have hex_lam : ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∀ k : Fin m, k.val ≠ 0 →
        rdet ((1 - lam) • (u - v) + lam • (w - v)) (overReals (P k) - v) ≠ 0 := by
    let bad : Finset ℝ :=
      (Finset.univ.filter fun k : Fin m => k.val ≠ 0).image fun k =>
        rdet (u - v) (overReals (P k) - v) /
          (rdet (u - v) (overReals (P k) - v) - rdet (w - v) (overReals (P k) - v))
    obtain ⟨lam, hlam_ioo, hlam_nbad⟩ := (Set.Ioo_infinite zero_lt_one).exists_notMem_finset bad
    refine ⟨lam, hlam_ioo.1, hlam_ioo.2, fun k hk0 hzero => ?_⟩
    have hlin : rdet ((1 - lam) • (u - v) + lam • (w - v)) (overReals (P k) - v) =
        (1 - lam) * rdet (u - v) (overReals (P k) - v) +
          lam * rdet (w - v) (overReals (P k) - v) := by
      simp only [rdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hlin] at hzero
    set A := rdet (u - v) (overReals (P k) - v)
    set B := rdet (w - v) (overReals (P k) - v)
    have hAB_ne : A - B ≠ 0 := by
      intro hAB
      have hAeq : A = B := sub_eq_zero.1 hAB
      rw [hAeq] at hzero
      have hB0 : B = 0 := by linarith
      have hA0 : A = 0 := by linarith
      have hPk_eq : overReals (P k) = v := by
        have hA_b : bA u v w (overReals (P k)) = 0 := by
          simp only [bA]; rw [show rdet (w - v) (overReals (P k) - v) = B from rfl, hB0, zero_div]
        have hC_b : bC u v w (overReals (P k)) = 0 := by
          simp only [bC]
          rw [rdet_antisymm (overReals (P k) - v) (u - v),
              show rdet (u - v) (overReals (P k) - v) = A from rfl, hA0, neg_zero, zero_div]
        have hB_b : bB u v w (overReals (P k)) = 1 := by simp [bB, hA_b, hC_b]
        obtain ⟨h1, h2⟩ := bary_reconstruct (p := overReals (P k)) hDR
        ext <;> simp [h1, h2, hA_b, hB_b, hC_b]
      exact hk0 (congrArg Fin.val (hP.inj (overReals_inj hPk_eq)))
    have hlam_eq : lam = A / (A - B) := by rw [eq_div_iff hAB_ne]; linarith
    exact hlam_nbad (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩, hlam_eq.symm⟩)
  obtain ⟨lam, hlam0, hlam1, hlam_gen⟩ := hex_lam
  let d : ℝ × ℝ := (1 - lam) • (u - v) + lam • (w - v)
  have hdu : rdet d (u - v) = lam * (D₀ : ℝ) := by
    have hD0R : rdet (w - v) (u - v) = (D₀ : ℝ) := by
      dsimp only [u, v, w, D₀]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
    have : rdet d (u - v) = lam * rdet (w - v) (u - v) := by
      simp only [d, rdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this, hD0R]
  have hdw : rdet d (w - v) = -(1 - lam) * (D₀ : ℝ) := by
    have hD0R : rdet (w - v) (u - v) = (D₀ : ℝ) := by
      dsimp only [u, v, w, D₀]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
    have : rdet d (w - v) = -(1 - lam) * rdet (w - v) (u - v) := by
      simp only [d, rdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this, hD0R]
  let nd : ℝ := d.1 * d.1 + d.2 * d.2
  have hnd_pos : 0 < nd := by
    have hd_ne : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra! h
      have h0 : rdet d (u - v) = 0 := by simp [rdet, h.1, h.2]
      rw [hdu] at h0
      exact absurd h0 (mul_ne_zero hlam0.ne' (by exact_mod_cast hD₀))
    rcases hd_ne with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h) (mul_self_nonneg d.2)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg d.1) (mul_self_pos.2 h)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p =>
    (d.1 * (p.1 - v.1) + d.2 * (p.2 - v.2), -d.2 * (p.1 - v.1) + d.1 * (p.2 - v.2))
  have hΦ_y : ∀ p : ℝ × ℝ, (Φ p).2 = rdet d (p - v) := by
    intro p; simp only [Φ, rdet, Prod.fst_sub, Prod.snd_sub]; ring
  have hΦ_det : ∀ a b c : ℝ × ℝ,
      rdet (Φ b - Φ a) (Φ c - Φ a) = nd * rdet (b - a) (c - a) := by
    intro a b c; simp only [Φ, nd, rdet, Prod.fst_sub, Prod.snd_sub]; ring
  have hex_X0 : ∃ X0 : ℝ, nd < X0 ∧ ∀ j : Fin m', j.val < m' - 1 →
      let a := Φ (overReals (P' j))
      let b := Φ (overReals (P' (nextVertex j)))
      ((a.2 < 0 ∧ 0 < b.2) ∨ (b.2 < 0 ∧ 0 < a.2)) →
      X0 < a.1 + (0 - a.2) / (b.2 - a.2) * (b.1 - a.1) := by
    let B : ℝ := 1 + ∑ k : Fin m, |(overReals (P k)).2 - v.2|
    let L : ℝ × ℝ → ℝ := fun p => B * (p.1 - v.1) + (p.2 - v.2)
    have hL_pos : ∀ k : Fin m, k.val ≠ 0 → 1 ≤ L (overReals (P k)) := by
      intro k hk0
      have hlk := hmin k (fun h => hk0 (congrArg Fin.val h))
      have hB_ge : 1 + |(overReals (P k)).2 - v.2| ≤ B := by
        dsimp only [B]
        have hle : |(overReals (P k)).2 - v.2| ≤ ∑ j : Fin m, |(overReals (P j)).2 - v.2| :=
          Finset.single_le_sum (f := fun j : Fin m => |(overReals (P j)).2 - v.2|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ k)
        linarith
      rcases hlk with hx | ⟨hx, hy⟩
      · have hxR : (1 : ℝ) ≤ (overReals (P k)).1 - v.1 := by
          dsimp only [overReals, v, i0]; exact_mod_cast (by omega : 1 ≤ (P k).1 - (P ⟨0, i0.isLt⟩).1)
        have hB_pos : 0 ≤ B := by linarith [abs_nonneg ((overReals (P k)).2 - v.2)]
        have habs : -((overReals (P k)).2 - v.2) ≤ |(overReals (P k)).2 - v.2| := neg_le_abs _
        dsimp only [L]; nlinarith
      · have hxR : (overReals (P k)).1 - v.1 = 0 := by
          dsimp only [overReals, v, i0]; exact_mod_cast (by omega : (P k).1 - (P ⟨0, i0.isLt⟩).1 = 0)
        have hyR : (1 : ℝ) ≤ (overReals (P k)).2 - v.2 := by
          dsimp only [overReals, v, i0]; exact_mod_cast (by omega : 1 ≤ (P k).2 - (P ⟨0, i0.isLt⟩).2)
        dsimp only [L]; rw [hxR, mul_zero, zero_add]; exact hyR
    have hL_d : 1 ≤ B * d.1 + d.2 := by
      have hLu := hL_pos im (by dsimp only [im]; omega)
      have hLw := hL_pos i1 (by dsimp only [i1]; omega)
      dsimp only [L] at hLu hLw
      have heq : B * d.1 + d.2 = (1 - lam) * (B * (u.1 - v.1) + (u.2 - v.2)) +
          lam * (B * (w.1 - v.1) + (w.2 - v.2)) := by
        simp only [d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_left hLu (show 0 ≤ 1 - lam by linarith)
      have h2 := mul_le_mul_of_nonneg_left hLw hlam0.le
      linarith
    have hcross_gt : ∀ j : Fin m', j.val < m' - 1 →
        let a := Φ (overReals (P' j))
        let b := Φ (overReals (P' (nextVertex j)))
        (a.2 < 0 ∧ 0 < b.2) ∨ (b.2 < 0 ∧ 0 < a.2) →
        nd < a.1 + (0 - a.2) / (b.2 - a.2) * (b.1 - a.1) := by
      intro j hjlt
      have hnj : ι' (nextVertex j) = nextVertex (ι' j) := by
        ext; simp [ι', nextVertex, Nat.mod_eq_of_lt (by omega : j.val + 1 < m'),
          Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < m)]
      have hseg : segment ℝ (overReals (P' j)) (overReals (P' (nextVertex j))) = edgeSeg P (ι' j) := by
        simp only [edgeSeg, P', hnj]
      have hιj0 : (ι' j).val ≠ 0 := by dsimp only [ι']; omega
      have hιjm : (ι' j).val ≠ m - 1 := by dsimp only [ι']; omega
      exact case1_cross_gt hDR hlam0 hlam1 rfl hnd_pos
        (hL_pos (ι' j) hιj0)
        (hL_pos (ι' (nextVertex j)) (by dsimp only [ι']; omega))
        hL_d
        (fun q hq => hear_int (ι' j) hιj0 hιjm q (hseg ▸ hq))
        (fun q hq hquw => by
          rcases hear_uw (ι' j) hιj0 hιjm q (hseg ▸ hq) hquw with ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr h)
    let Xset : Finset ℝ :=
      (Finset.univ.filter fun j : Fin m' => j.val < m' - 1 ∧
        (((Φ (overReals (P' j))).2 < 0 ∧ 0 < (Φ (overReals (P' (nextVertex j)))).2) ∨
         ((Φ (overReals (P' (nextVertex j)))).2 < 0 ∧ 0 < (Φ (overReals (P' j))).2))).image
        fun j =>
          let a := Φ (overReals (P' j))
          let b := Φ (overReals (P' (nextVertex j)))
          a.1 + (0 - a.2) / (b.2 - a.2) * (b.1 - a.1)
    let X0 : ℝ := if hX : Xset.Nonempty then (nd + Xset.min' hX) / 2 else nd + 1
    refine ⟨X0, ?_, ?_⟩
    · dsimp only [X0]; split_ifs with hX
      · obtain ⟨j, hjf, hjeq⟩ := Finset.mem_image.1 (Finset.min'_mem Xset hX)
        obtain ⟨hjlt, hstr⟩ := (Finset.mem_filter.1 hjf).2
        have := hcross_gt j hjlt hstr
        rw [hjeq] at this; linarith
      · linarith
    · intro j hjlt a b hstr
      have hmem : a.1 + (0 - a.2) / (b.2 - a.2) * (b.1 - a.1) ∈ Xset :=
        Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjlt, hstr⟩, rfl⟩
      have hX : Xset.Nonempty := ⟨_, hmem⟩
      have hmin_le : Xset.min' hX ≤ a.1 + (0 - a.2) / (b.2 - a.2) * (b.1 - a.1) :=
        Finset.min'_le Xset _ hmem
      have hnd_lt : nd < Xset.min' hX := by
        obtain ⟨j1, hj1f, hj1eq⟩ := Finset.mem_image.1 (Finset.min'_mem Xset hX)
        obtain ⟨hj1lt, hstr1⟩ := (Finset.mem_filter.1 hj1f).2
        have := hcross_gt j1 hj1lt hstr1
        rwa [hj1eq] at this
      dsimp only [X0]; rw [dif_pos hX]; linarith
  obtain ⟨X0, hX0_gt, hX0_lt⟩ := hex_X0
  let q0 : ℝ × ℝ := (X0, 0)
  have hray_other : ∀ j : Fin m', j.val < m' - 1 →
      rayBack q0 (Φ (overReals (P' j))) (Φ (overReals (P' (nextVertex j)))) = 0 := by
    intro j hjlt
    set a := Φ (overReals (P' j))
    set b := Φ (overReals (P' (nextVertex j)))
    unfold rayBack
    have hneg1 : ¬ (b.2 < q0.2 ∧ q0.2 < a.2 ∧ 0 < rdet (a - q0) (b - q0)) := by
      rintro ⟨hb, ha, hr⟩
      have hlt := hX0_lt j hjlt (Or.inr ⟨hb, ha⟩)
      have hba : b.2 - a.2 < 0 := by linarith
      have hid : (a.2 - b.2) * (X0 - (a.1 + (0 - a.2) / (b.2 - a.2) * (b.1 - a.1))) =
          rdet (a - q0) (b - q0) := by
        dsimp only [rdet, q0, Prod.fst_sub, Prod.snd_sub]
        field_simp [hba.ne]; ring
      nlinarith
    have hneg2 : ¬ (a.2 < q0.2 ∧ q0.2 < b.2 ∧ 0 < rdet (b - q0) (a - q0)) := by
      rintro ⟨ha, hb, hr⟩
      have hlt := hX0_lt j hjlt (Or.inl ⟨ha, hb⟩)
      have hba : 0 < b.2 - a.2 := by linarith
      have hid : (b.2 - a.2) * (X0 - (a.1 + (0 - a.2) / (b.2 - a.2) * (b.1 - a.1))) =
          rdet (b - q0) (a - q0) := by
        dsimp only [rdet, q0, Prod.fst_sub, Prod.snd_sub]
        field_simp [hba.ne]; ring
      nlinarith
    rw [if_neg hneg1, if_neg hneg2]
  have hray_uw : rayBack q0 (Φ u) (Φ w) = if 0 < D₀ then 1 else -1 := by
    have hΦu2 : (Φ u).2 = lam * (D₀ : ℝ) := by rw [hΦ_y, hdu]
    have hΦw2 : (Φ w).2 = -(1 - lam) * (D₀ : ℝ) := by rw [hΦ_y, hdw]
    have hΦM1 : (1 - lam) * (Φ u).1 + lam * (Φ w).1 = nd := by
      simp only [Φ, nd, d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
    have hdet_uw : rdet (Φ u - q0) (Φ w - q0) = (D₀ : ℝ) * (X0 - nd) := by
      have h1 : rdet (Φ u - q0) (Φ w - q0) =
          ((Φ u).1 - X0) * (Φ w).2 - (Φ u).2 * ((Φ w).1 - X0) := by simp [rdet, q0]
      rw [h1, hΦu2, hΦw2]
      calc ((Φ u).1 - X0) * (-(1 - lam) * (D₀ : ℝ)) - lam * (D₀ : ℝ) * ((Φ w).1 - X0)
          = (D₀ : ℝ) * (X0 - ((1 - lam) * (Φ u).1 + lam * (Φ w).1)) := by ring
        _ = (D₀ : ℝ) * (X0 - nd) := by rw [hΦM1]
    unfold rayBack
    by_cases hDpos : 0 < D₀
    · have hDRp : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hDpos
      have h1 : (Φ w).2 < q0.2 ∧ q0.2 < (Φ u).2 ∧ 0 < rdet (Φ u - q0) (Φ w - q0) := by
        refine ⟨?_, ?_, ?_⟩
        · change (Φ w).2 < 0; rw [hΦw2]; nlinarith
        · change 0 < (Φ u).2; rw [hΦu2]; nlinarith
        · rw [hdet_uw]; nlinarith
      rw [if_pos h1, if_pos hDpos]
    · have hDRn : (D₀ : ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne (not_lt.1 hDpos) hD₀)
      have h1 : ¬ ((Φ w).2 < q0.2 ∧ q0.2 < (Φ u).2 ∧ 0 < rdet (Φ u - q0) (Φ w - q0)) := by
        rintro ⟨_, h, _⟩; change 0 < (Φ u).2 at h; rw [hΦu2] at h; nlinarith
      have h2 : (Φ u).2 < q0.2 ∧ q0.2 < (Φ w).2 ∧ 0 < rdet (Φ w - q0) (Φ u - q0) := by
        refine ⟨?_, ?_, ?_⟩
        · change (Φ u).2 < 0; rw [hΦu2]; nlinarith
        · change 0 < (Φ w).2; rw [hΦw2]; nlinarith
        · rw [rdet_antisymm, hdet_uw]; nlinarith
      rw [if_neg h1, if_pos h2, if_neg hDpos]
  rcases htri' with ⟨a', b', c', harea', hsum'⟩
  let wray : Fin m' → Fin m' → ℤ := fun r s =>
    rayBack q0 (Φ (overReals (P' r))) (Φ (overReals (P' s)))
  have hwray_anti : ∀ r s, wray r s = -wray s r := fun r s => rayBack_antisymm _ _ _
  have hbd_sum : ∑ j : Fin m', wray j (nextVertex j) = if 0 < D₀ then 1 else -1 := by
    let jlast : Fin m' := ⟨m' - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jlast)]
    have hrest : ∑ j ∈ Finset.univ.erase jlast, wray j (nextVertex j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ jlast := (Finset.mem_erase.1 hj).1
      have hjlt : j.val < m' - 1 := by
        have := j.isLt; have : j.val ≠ m' - 1 := fun h => hne (Fin.ext h); omega
      exact hray_other j hjlt
    rw [hrest, add_zero]
    have h1 : ι' jlast = im := by ext; dsimp only [ι', jlast, im]; omega
    have h2 : ι' (nextVertex jlast) = i1 := by
      ext; dsimp only [ι', nextVertex, jlast, i1]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m'), Nat.mod_self]
    dsimp only [wray, P']; rw [h1, h2]; exact hray_uw
  have htri_nonneg : (0 : ℝ) ≤ (D₀' : ℝ) * ((∑ j : Fin (m' - 2),
      (wray (a' j) (b' j) + wray (b' j) (c' j) + wray (c' j) (a' j)) : ℤ) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have hj_pos : (0 : ℝ) < (D₀' : ℝ) * (det (P' (b' j) - P' (a' j)) (P' (c' j) - P' (a' j)) : ℝ) := by
      exact_mod_cast harea' j
    have hdet_eq : rdet (Φ (overReals (P' (b' j))) - Φ (overReals (P' (a' j))))
        (Φ (overReals (P' (c' j))) - Φ (overReals (P' (a' j)))) =
        nd * (det (P' (b' j) - P' (a' j)) (P' (c' j) - P' (a' j)) : ℝ) := by
      rw [hΦ_det, ← overReals_sub, ← overReals_sub, rdet_overReals]
    have hq0y : q0.2 = 0 := rfl
    have hray_tri := rayBack_triangle_sign q0
      (Φ (overReals (P' (a' j)))) (Φ (overReals (P' (b' j)))) (Φ (overReals (P' (c' j))))
      (by rw [hq0y, hΦ_y]; exact hlam_gen (ι' (a' j)) (by dsimp only [ι']; omega))
      (by rw [hq0y, hΦ_y]; exact hlam_gen (ι' (b' j)) (by dsimp only [ι']; omega))
      (by rw [hq0y, hΦ_y]; exact hlam_gen (ι' (c' j)) (by dsimp only [ι']; omega))
    rw [hdet_eq] at hray_tri
    have hD'sq : (0 : ℝ) < (D₀' : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hD₀'_ne)
    have hcast : ((wray (a' j) (b' j) + wray (b' j) (c' j) + wray (c' j) (a' j) : ℤ) : ℝ) =
        (rayBack q0 (Φ (overReals (P' (a' j)))) (Φ (overReals (P' (b' j)))) +
         rayBack q0 (Φ (overReals (P' (b' j)))) (Φ (overReals (P' (c' j)))) +
         rayBack q0 (Φ (overReals (P' (c' j)))) (Φ (overReals (P' (a' j)))) : ℝ) := by
      dsimp only [wray]; push_cast; ring
    rw [hcast]
    set detj : ℝ := (det (P' (b' j) - P' (a' j)) (P' (c' j) - P' (a' j)) : ℝ)
    set rj : ℝ := (rayBack q0 (Φ (overReals (P' (a' j)))) (Φ (overReals (P' (b' j)))) +
         rayBack q0 (Φ (overReals (P' (b' j)))) (Φ (overReals (P' (c' j)))) +
         rayBack q0 (Φ (overReals (P' (c' j)))) (Φ (overReals (P' (a' j)))) : ℝ)
    have hnd_rj : 0 ≤ detj * rj := by
      rw [mul_assoc] at hray_tri
      exact nonneg_of_mul_nonneg_right hray_tri hnd_pos
    have hprod : 0 ≤ ((D₀' : ℝ) * detj) * ((D₀' : ℝ) * rj) := by
      have : ((D₀' : ℝ) * detj) * ((D₀' : ℝ) * rj) = (D₀' : ℝ) ^ 2 * (detj * rj) := by ring
      rw [this]; exact mul_nonneg hD'sq.le hnd_rj
    exact nonneg_of_mul_nonneg_right hprod hj_pos
  rw [← hsum' wray hwray_anti, hbd_sum] at htri_nonneg
  by_cases hDpos : 0 < D₀
  · rw [if_pos hDpos] at htri_nonneg
    have hD'p : 0 ≤ D₀' := by exact_mod_cast (by push_cast at htri_nonneg; linarith : (0 : ℝ) ≤ (D₀' : ℝ))
    exact mul_pos (lt_of_le_of_ne hD'p hD₀'_ne.symm) hDpos
  · rw [if_neg hDpos] at htri_nonneg
    have hD'n : D₀' ≤ 0 := by exact_mod_cast (by push_cast at htri_nonneg; linarith : (D₀' : ℝ) ≤ 0)
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hD'n hD₀'_ne) (lt_of_le_of_ne (not_lt.1 hDpos) hD₀)

private lemma case1_ear_clip {m : ℕ} (hm4 : 4 ≤ m) {P : Fin m → ℤ × ℤ} (hP : SimplePoly P)
    (hmin : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → lexLt (P ⟨0, by omega⟩) (P j))
    (ih : ∀ m' < m, ∀ Q : Fin m' → ℤ × ℤ, SimplePoly Q →
      ∀ i₀ : Fin m', (∀ j : Fin m', j ≠ i₀ → lexLt (Q i₀) (Q j)) →
        HasTriangulation Q (det (Q (nextVertex i₀) - Q i₀) (Q (prevVertex i₀) - Q i₀)))
    (hSempty : ∀ k : Fin m, 2 ≤ k.val → k.val ≤ m - 2 →
      ¬ inTri (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
        (overReals (P ⟨1, by omega⟩)) (overReals (P k))) :
    HasTriangulation P
      (det (P ⟨1, by omega⟩ - P ⟨0, by omega⟩) (P ⟨m - 1, by omega⟩ - P ⟨0, by omega⟩)) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let D₀ : ℤ := det (P i1 - P i0) (P im - P i0)
  have hD₀ : D₀ ≠ 0 := lexMin_corner_ne_zero hP (by omega) hmin
  let u : ℝ × ℝ := overReals (P im)
  let v : ℝ × ℝ := overReals (P i0)
  let w : ℝ × ℝ := overReals (P i1)
  have hDR : rdet (w - v) (u - v) ≠ 0 := by
    have : rdet (w - v) (u - v) = (D₀ : ℝ) := by
      dsimp only [u, v, w, D₀]; rw [← overReals_sub, ← overReals_sub, rdet_overReals]
    rw [this]; exact_mod_cast hD₀
  have hnext_im : nextVertex im = i0 := by
    ext; simp [nextVertex, im, i0, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hnext_i0 : nextVertex i0 = i1 := by
    ext; simp [nextVertex, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < m)]
  obtain ⟨hear_int, hear_uw⟩ := case1_ear_clean hm4 hP hmin hSempty
  set m' : ℕ := m - 1
  have hm'_ge : 3 ≤ m' := by omega
  have hm'_lt : m' < m := by omega
  let ι' : Fin m' → Fin m := fun j => ⟨j.val + 1, by have := j.isLt; omega⟩
  have hι'_inj : Function.Injective ι' := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [ι'] at this; omega)
  let P' : Fin m' → ℤ × ℤ := P ∘ ι'
  have hP'_edge : ∀ j : Fin m',
      (j.val < m' - 1 ∧ edgeSeg P' j = edgeSeg P (ι' j) ∧
        ι' (nextVertex j) = nextVertex (ι' j)) ∨
      (j.val = m' - 1 ∧ edgeSeg P' j = segment ℝ u w ∧
        ι' j = im ∧ ι' (nextVertex j) = i1) := by
    intro j
    have hjlt := j.isLt
    by_cases hj : j.val < m' - 1
    · left
      have hnj : ι' (nextVertex j) = nextVertex (ι' j) := by
        ext; simp [ι', nextVertex, Nat.mod_eq_of_lt (by omega : j.val + 1 < m'),
          Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < m)]
      exact ⟨hj, by simp [edgeSeg, P', hnj], hnj⟩
    · right
      have hjl : j.val = m' - 1 := by omega
      have hnj : nextVertex j = ⟨0, by omega⟩ := by
        ext; simp [nextVertex, hjl, Nat.sub_add_cancel (by omega : 1 ≤ m')]
      have hιj : ι' j = im := by ext; simp [ι', im, hjl, m']; omega
      have hιnj : ι' (nextVertex j) = i1 := by rw [hnj]
      exact ⟨hjl, by simp [edgeSeg, P', hιj, hιnj, u, w], hιj, hιnj⟩
  have hP' : SimplePoly P' := {
    hm := hm'_ge
    inj := hP.inj.comp hι'_inj
    disj := by
      intro a b hab hna hnb
      rcases hP'_edge a with ⟨ha, ha_seg, ha_nxt⟩ | ⟨ha, ha_seg, _, _⟩ <;>
      rcases hP'_edge b with ⟨hb, hb_seg, hb_nxt⟩ | ⟨hb, hb_seg, _, _⟩
      · rw [ha_seg, hb_seg]
        refine hP.disj (ι' a) (ι' b) (fun h => hab (hι'_inj h)) ?_ ?_
        · rw [← ha_nxt]; exact fun h => hna (hι'_inj h)
        · rw [← hb_nxt]; exact fun h => hnb (hι'_inj h)
      · rw [ha_seg, hb_seg, Set.disjoint_left]
        intro q hqa hqb
        rcases hear_uw (ι' a) (by simp [ι']) (by simp [ι']; omega) q hqa hqb with ⟨_, h1⟩ | ⟨_, h1⟩
        · simp [ι'] at h1
          exact hna (Fin.ext (by simp [nextVertex, hb, Nat.mod_eq_of_lt (by omega : a.val + 1 < m')]; omega))
        · simp [ι'] at h1
          exact hnb (Fin.ext (by simp [nextVertex, hb, Nat.sub_add_cancel (by omega : 1 ≤ m')]; omega))
      · rw [ha_seg, hb_seg, Set.disjoint_left]
        intro q hqa hqb
        rcases hear_uw (ι' b) (by simp [ι']) (by simp [ι']; omega) q hqb hqa with ⟨_, h1⟩ | ⟨_, h1⟩
        · simp [ι'] at h1
          exact hnb (Fin.ext (by simp [nextVertex, ha, Nat.mod_eq_of_lt (by omega : b.val + 1 < m')]; omega))
        · simp [ι'] at h1
          exact hna (Fin.ext (by simp [nextVertex, ha, Nat.sub_add_cancel (by omega : 1 ≤ m')]; omega))
      · exact absurd (Fin.ext (by omega)) hab
    adj := by
      intro a p hp1 hp2
      rcases hP'_edge a with ⟨ha, ha_seg, ha_nxt⟩ | ⟨ha, ha_seg, _, ha_1⟩
      · rcases hP'_edge (nextVertex a) with ⟨_, hb_seg, _⟩ | ⟨hb, hb_seg, hb_im, _⟩
        · rw [ha_seg] at hp1; rw [hb_seg, ha_nxt] at hp2
          simpa [P', ha_nxt] using hP.adj (ι' a) p hp1 hp2
        · rw [ha_seg] at hp1; rw [hb_seg] at hp2
          rcases hear_uw (ι' a) (by simp [ι']) (by simp [ι']; omega) p hp1 hp2 with ⟨hpu, _⟩ | ⟨_, h1⟩
          · simpa [P', hb_im, u] using hpu
          · simp [ι'] at h1
            have := congrArg Fin.val (show nextVertex a = ⟨m' - 1, by omega⟩ from Fin.ext hb)
            simp [nextVertex, Nat.mod_eq_of_lt (by omega : a.val + 1 < m')] at this; omega
      · have hna0 : nextVertex a = ⟨0, by omega⟩ := by
          ext; simp [nextVertex, ha, Nat.sub_add_cancel (by omega : 1 ≤ m')]
        rcases hP'_edge (nextVertex a) with ⟨_, hb_seg, _⟩ | ⟨hb, _, _, _⟩
        · rw [ha_seg] at hp1; rw [hb_seg, hna0] at hp2
          rcases hear_uw (ι' ⟨0, by omega⟩) (by simp [ι']) (by simp [ι']; omega) p hp2 hp1 with ⟨_, h1⟩ | ⟨hpw, _⟩
          · simp [ι'] at h1; omega
          · simpa [P', ha_1, w] using hpw
        · rw [hna0] at hb; simp at hb; omega
  }
  obtain ⟨i₀', hi₀'min⟩ := exists_lexMin (by omega : 0 < m') P' hP'.inj
  have htri' := ih m' hm'_lt P' hP' i₀' hi₀'min
  set D₀' : ℤ := det (P' (nextVertex i₀') - P' i₀') (P' (prevVertex i₀') - P' i₀')
  have hsign_match : 0 < D₀' * D₀ :=
    case1_orientation_match hm4 hP hmin hear_int hear_uw htri'
  rcases hasTriangulation_scale hsign_match htri' with ⟨a', b', c', harea', hsum'⟩
  let a : Fin (m - 2) → Fin m := fun j => if h : j.val < m' - 2 then ι' (a' ⟨j.val, h⟩) else im
  let b : Fin (m - 2) → Fin m := fun j => if h : j.val < m' - 2 then ι' (b' ⟨j.val, h⟩) else i0
  let c : Fin (m - 2) → Fin m := fun j => if h : j.val < m' - 2 then ι' (c' ⟨j.val, h⟩) else i1
  refine ⟨a, b, c, ?_, ?_⟩
  · intro j
    dsimp only [a, b, c]
    split_ifs with h
    · exact harea' ⟨j.val, h⟩
    · rw [det_ear_eq (P im) (P i0) (P i1)]
      exact mul_self_pos.2 hD₀
  · intro wf hwf
    let wf' : Fin m' → Fin m' → ℤ := fun r s => wf (ι' r) (ι' s)
    have hs' := hsum' wf' (fun r s => hwf _ _)
    have htri_sum :
        ∑ j : Fin (m - 2), (wf (a j) (b j) + wf (b j) (c j) + wf (c j) (a j)) =
        (∑ j : Fin (m' - 2), (wf' (a' j) (b' j) + wf' (b' j) (c' j) + wf' (c' j) (a' j))) +
        (wf im i0 + wf i0 i1 + wf i1 im) := by
      let jlast : Fin (m - 2) := ⟨m' - 2, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jlast), add_comm]
      congr 1
      · symm
        refine Finset.sum_bij (fun j _ => ⟨j.val, by have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_erase.2 ⟨fun h => by
            have := congrArg Fin.val h; simp [jlast] at this; omega, Finset.mem_univ _⟩
        · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          have hne : j ≠ jlast := (Finset.mem_erase.1 hj).1
          have hjlt : j.val < m' - 2 := by
            have := j.isLt; have : j.val ≠ m' - 2 := fun h => hne (Fin.ext h); omega
          exact ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, rfl⟩
        · intro j _; simp [a, b, c, wf', j.isLt]
      · simp [a, b, c, jlast]
    rw [htri_sum, ← hs']
    let jlast' : Fin m' := ⟨m' - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jlast')]
    have hlast_val : wf' jlast' (nextVertex jlast') = wf im i1 := by
      rcases hP'_edge jlast' with ⟨hlt, _, _⟩ | ⟨_, _, h1, h2⟩
      · exfalso; simp [jlast'] at hlt
      · dsimp only [wf']; rw [h1, h2]
    rw [hlast_val]
    have hP_split : ∑ i : Fin m, wf i (nextVertex i) =
        (∑ j ∈ Finset.univ.erase jlast', wf' j (nextVertex j)) + wf im i0 + wf i0 i1 := by
      have him_mem : im ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
      have hi0_mem : i0 ∈ Finset.univ.erase im :=
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [i0, im] at this; omega, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ him_mem, ← Finset.add_sum_erase _ _ hi0_mem]
      rw [hnext_im, hnext_i0]
      have hrest : ∑ j ∈ Finset.univ.erase jlast', wf' j (nextVertex j) =
          ∑ i ∈ (Finset.univ.erase im).erase i0, wf i (nextVertex i) := by
        refine Finset.sum_bij (fun j _ => ι' j) ?_ ?_ ?_ ?_
        · intro j hj
          have hne : j ≠ jlast' := (Finset.mem_erase.1 hj).1
          have hjlt : j.val < m' - 1 := by
            have := j.isLt; have : j.val ≠ m' - 1 := fun h => hne (Fin.ext h); omega
          refine Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [ι', i0] at this,
            Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp [ι', im] at this; omega,
            Finset.mem_univ _⟩⟩
        · intro j1 _ j2 _ h; exact hι'_inj h
        · intro i hi
          have hi0 : i ≠ i0 := (Finset.mem_erase.1 hi).1
          have him : i ≠ im := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          have hiv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hivm : i.val ≠ m - 1 := fun h => him (Fin.ext h)
          have hilt := i.isLt
          refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_erase.2 ⟨fun h => by
            have := congrArg Fin.val h; simp [jlast'] at this; omega, Finset.mem_univ _⟩, ?_⟩
          ext; simp [ι']; omega
        · intro j hj
          have hne : j ≠ jlast' := (Finset.mem_erase.1 hj).1
          have hjlt : j.val < m' - 1 := by
            have := j.isLt; have : j.val ≠ m' - 1 := fun h => hne (Fin.ext h); omega
          rcases hP'_edge j with ⟨_, _, hnxt⟩ | ⟨heq, _, _, _⟩
          · simp [wf', hnxt]
          · omega
      rw [hrest]; ring
    have hcancel : wf im i1 + wf i1 im = 0 := by rw [hwf im i1]; ring
    linarith

-- Section 8: Strong induction and main theorem

private lemma triangulate_simplePoly :
    ∀ m : ℕ, ∀ P : Fin m → ℤ × ℤ, SimplePoly P →
      ∀ i₀ : Fin m, (∀ j : Fin m, j ≠ i₀ → lexLt (P i₀) (P j)) →
        HasTriangulation P (det (P (nextVertex i₀) - P i₀) (P (prevVertex i₀) - P i₀)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P hP i₀ hmin
    have hm := hP.hm
    have hm0 : 0 < m := by omega
    suffices h0 : ∀ Q : Fin m → ℤ × ℤ, SimplePoly Q →
        (∀ j : Fin m, j ≠ ⟨0, hm0⟩ → lexLt (Q ⟨0, hm0⟩) (Q j)) →
        HasTriangulation Q
          (det (Q ⟨1, by omega⟩ - Q ⟨0, hm0⟩) (Q ⟨m - 1, by omega⟩ - Q ⟨0, hm0⟩)) by
      have hQ : SimplePoly (P ∘ rotEquiv i₀) := simplePoly_rot hP i₀
      have hQmin : ∀ j : Fin m, j ≠ ⟨0, hm0⟩ →
          lexLt ((P ∘ rotEquiv i₀) ⟨0, hm0⟩) ((P ∘ rotEquiv i₀) j) := by
        intro j hj
        simp only [Function.comp_apply, rotEquiv_zero hm0]
        exact hmin (rotEquiv i₀ j) fun h =>
          hj ((rotEquiv i₀).injective (h.trans (rotEquiv_zero hm0 i₀).symm))
      have htri := h0 (P ∘ rotEquiv i₀) hQ hQmin
      have h1_eq : rotEquiv i₀ ⟨1, by omega⟩ = nextVertex i₀ := by
        have h1 : (⟨1, by omega⟩ : Fin m) = nextVertex ⟨0, hm0⟩ := by
          ext; simp [nextVertex, Nat.mod_eq_of_lt (by omega : 1 < m)]
        rw [h1, rotEquiv_next, rotEquiv_zero hm0]
      have hm1_eq : rotEquiv i₀ ⟨m - 1, by omega⟩ = prevVertex i₀ := by
        apply nextVertex_injective
        rw [← rotEquiv_next, next_prev]
        have h2 : nextVertex (⟨m - 1, by omega⟩ : Fin m) = ⟨0, hm0⟩ := by
          ext; simp [nextVertex, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [h2, rotEquiv_zero hm0]
      have hD_eq : det ((P ∘ rotEquiv i₀) ⟨1, by omega⟩ - (P ∘ rotEquiv i₀) ⟨0, hm0⟩)
          ((P ∘ rotEquiv i₀) ⟨m - 1, by omega⟩ - (P ∘ rotEquiv i₀) ⟨0, hm0⟩) =
          det (P (nextVertex i₀) - P i₀) (P (prevVertex i₀) - P i₀) := by
        simp only [Function.comp_apply, rotEquiv_zero hm0, h1_eq, hm1_eq]
      rw [hD_eq] at htri
      exact hasTriangulation_rot i₀ htri
    clear P hP i₀ hmin
    intro P hP hmin
    by_cases hm3 : m = 3
    · subst hm3
      have hD₀ : det (P ⟨1, by omega⟩ - P ⟨0, by omega⟩) (P ⟨2, by omega⟩ - P ⟨0, by omega⟩) ≠ 0 :=
        lexMin_corner_ne_zero hP (by omega) hmin
      refine ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩, fun _ => ⟨2, by omega⟩, ?_, ?_⟩
      · intro j; exact mul_self_pos.2 hD₀
      · intro w _; simp [Fin.sum_univ_three, nextVertex]
    · have hm4 : 4 ≤ m := by omega
      let S : Finset (Fin m) :=
        Finset.univ.filter fun k : Fin m =>
          2 ≤ k.val ∧ k.val ≤ m - 2 ∧
            inTri (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
              (overReals (P ⟨1, by omega⟩)) (overReals (P k))
      by_cases hSne : S.Nonempty
      · obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S
          (fun j => bB (overReals (P ⟨m - 1, by omega⟩)) (overReals (P ⟨0, by omega⟩))
            (overReals (P ⟨1, by omega⟩)) (overReals (P j))) hSne
        obtain ⟨hk2, hkm2, hkin⟩ := (Finset.mem_filter.1 hkS).2
        exact case2_diag_split hm4 hP hmin ih k hk2 hkm2 hkin
          (fun j hj1 hj2 hjin => hkmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1, hj2, hjin⟩))
      · exact case1_ear_clip hm4 hP hmin ih fun k hk1 hk2 hkin =>
          hSne ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk1, hk2, hkin⟩⟩

private theorem main_proof : OMA.R_oeis_a288247_R1.H1 := by
  intro n hn x y v hV
  change Valid (point x y) at hV
  have hP := valid_to_simplePoly hn x y hV
  obtain ⟨i₀, hi₀⟩ := exists_lexMin (by omega : 0 < n) (point x y) hP.inj
  obtain ⟨a, b, c, harea, hsum⟩ := triangulate_simplePoly n (point x y) hP i₀ hi₀
  set D₀ := det (point x y (nextVertex i₀) - point x y i₀)
    (point x y (prevVertex i₀) - point x y i₀)
  refine ⟨a, b, c, ?_, hsum⟩
  by_cases hD : 0 < D₀
  · left
    intro j
    exact pos_of_mul_pos_right (harea j) hD.le
  · right
    have hDneg : D₀ < 0 := by
      have h0 := harea ⟨0, by omega⟩
      by_contra h
      have hD0 : D₀ = 0 := by omega
      rw [hD0, zero_mul] at h0
      omega
    intro j
    exact neg_of_mul_pos_right (harea j) hDneg.le

end OMA.Proof_oeis_a288247_R1_H1

theorem OMA.solution : OMA.R_oeis_a288247_R1.H1 :=
  OMA.Proof_oeis_a288247_R1_H1.main_proof
