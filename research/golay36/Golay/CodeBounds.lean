-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.CodeDistance

noncomputable section
namespace Golay
open Matrix Module

private def hit (z : Binary) : ℕ := if z ≠ 0 then 1 else 0

private theorem weight_sum {s : Finset Wire} {x : Bits} (h : sites x ⊆ s) :
    (sites x).card = ∑ i ∈ s, hit (x i) := by
  rw [sites, Finset.card_filter]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hx : x i = 0 := by
    by_contra hn
    exact hi (h (mem_sites.mpr hn))
  simp [hx, hit]

/-- At a coordinate taking the value one, translation by such a word
interchanges the two fibers. -/
private theorem coord_bound {V : Type} [AddCommGroup V] [Module Binary V] [Fintype V]
    (f : V →ₗ[Binary] Bits) (i : Wire) :
    2 * (∑ v, hit (f v i)) ≤ Fintype.card V := by
  by_cases h : ∀ v, f v i = 0
  · simp [h, hit]
  · push Not at h
    obtain ⟨w, hw⟩ := h
    have swap : (∑ v, hit (f (v + w) i)) = ∑ v, hit (f v i) :=
      Equiv.sum_comp (Equiv.addRight w) (fun v => hit (f v i))
    rw [two_mul]
    conv => lhs; arg 2; rw [← swap]
    rw [← Finset.sum_add_distrib]
    have hsum : ∀ v, hit (f v i) + hit (f (v + w) i) = 1 := by
      intro v
      rw [map_add, Pi.add_apply]
      exact (show ∀ a b : Binary, b ≠ 0 → hit a + hit (a + b) = 1 by decide) _ _ hw
    simp only [hsum]
    simp

/-- Binary Plotkin bound for a linear subcode carried by s. -/
theorem plotkin {V : Type} [AddCommGroup V] [Module Binary V] [Finite V]
    (f : V →ₗ[Binary] Bits) (s : Finset Wire) (d : ℕ)
    (support : ∀ v, sites (f v) ⊆ s)
    (distance : ∀ v, v ≠ 0 → d ≤ (sites (f v)).card) :
    (2*d - s.card) * 2 ^ (finrank Binary V) ≤ 2*d := by
  classical
  let := Fintype.ofFinite V
  have top : 2 * (∑ v, (sites (f v)).card) ≤ s.card * Fintype.card V := by
    simp_rw [fun v => weight_sum (support v)]
    rw [Finset.sum_comm, Finset.mul_sum]
    simpa using (Finset.sum_le_sum (s := s) fun i _ => coord_bound f i)
  have bot : Fintype.card V * d ≤ (∑ v, (sites (f v)).card) + d := by
    have each (v : V) : d ≤ (sites (f v)).card + if v = 0 then d else 0 := by
      by_cases hv : v = 0
      · simp [hv]
      · simpa [hv] using distance v hv
    simpa [Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v)
  have hc : Fintype.card V = 2 ^ finrank Binary V := by
    rw [Module.card_eq_pow_finrank (K := Binary), ZMod.card]
  rw [← hc, Nat.sub_mul, Nat.mul_assoc, Nat.mul_comm d (Fintype.card V)]
  omega

/-- Restrict the parity-check matrix to the columns in s. -/
def slice (s : Finset Wire) : Matrix (Fin 12) (↥s) Binary :=
  generator.submatrix id Subtype.val

/-- A word on s, extended by zero on its complement. -/
def pad (s : Finset Wire) : (↥s → Binary) →ₗ[Binary] Bits where
  toFun x i := if h : i ∈ s then x ⟨i,h⟩ else 0
  map_add' x y := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  map_smul' a x := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

@[simp] theorem pad_apply (s : Finset Wire) (x : ↥s → Binary) (i : Wire) :
    pad s x i = if h : i ∈ s then x ⟨i,h⟩ else 0 := rfl

theorem pad_mulVec (s : Finset Wire) (x : ↥s → Binary) :
    generator *ᵥ pad s x = (slice s) *ᵥ x := by
  ext j
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ s) (f := fun i => generator j i * pad s x i)
    (by intro i _ hi; simp [hi])]
  rw [Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl (by intro i _; simp [slice])

def shortC (s : Finset Wire) := LinearMap.ker (slice sᶜ)ᵀ.mulVecLin
def shortD (s : Finset Wire) := LinearMap.ker (slice s).mulVecLin

theorem shortC_sites {s : Finset Wire} {u : Message} (hu : u ∈ shortC s) :
    sites (generatorᵀ.mulVecLin u) ⊆ s := by
  intro i hi
  by_contra hn
  have hz : (slice sᶜ)ᵀ.mulVecLin u = 0 := hu
  exact (mem_sites.mp hi) (congrFun hz ⟨i, Finset.mem_compl.mpr hn⟩)

theorem shortC_bound (s : Finset Wire) :
    (14 - s.card) * 2 ^ (finrank Binary (shortC s)) ≤ 14 := by
  apply plotkin (generatorᵀ.mulVecLin.comp (shortC s).subtype) s 7
  · intro v
    exact shortC_sites v.property
  · intro v hv
    apply distance_C
    exact fun he => hv (Subtype.ext he)

theorem shortD_bound (s : Finset Wire) :
    (16 - s.card) * 2 ^ (finrank Binary (shortD s)) ≤ 16 := by
  apply plotkin ((pad s).comp (shortD s).subtype) s 8
  · intro v i hi
    by_contra hn
    exact (mem_sites.mp hi) (show pad s v.val i = 0 by simp [hn])
  · intro v hv
    apply distance_D
    · intro he
      apply hv
      apply Subtype.ext
      funext i
      have he' : pad s v.val = 0 := he
      simpa using congrFun he' i.val
    · change generator *ᵥ pad s v.val = 0
      rw [pad_mulVec]
      exact v.property

theorem shortC_rank (s : Finset Wire) :
    (slice sᶜ).rank + finrank Binary (shortC s) = 12 := by
  rw [← Matrix.rank_transpose, shortC, Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_fin]

theorem shortD_rank (s : Finset Wire) :
    (slice s).rank + finrank Binary (shortD s) = s.card := by
  rw [shortD, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi, Fintype.card_coe]

end Golay
