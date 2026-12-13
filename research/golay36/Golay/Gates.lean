-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Circuit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Cut decompositions by direct manipulation of amplitudes. A CNOT crossing
the cut shares one control bit. Moving a wire across the cut shares one
output bit. Neither operation requires an assumption about the matrix
entries of the one-qubit gates.
-/

namespace Golay
variable {ψ φ : State} {s t : Finset Wire} {n m : ℕ}

/-- Reindex a product decomposition by a finite type of the right size. -/
private theorem cut_by_index {ι : Type} [Fintype ι] (size : Fintype.card ι = 2 ^ n)
    (f g : ι → Bits → ℂ)
    (eq : ∀ x y, ψ (mix s x y) = ∑ k, f k x * g k y) : HasCut ψ s n := by
  let e : Fin (2 ^ n) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, size])
  refine ⟨fun x k => f (e k) x, fun y k => g (e k) y, ?_⟩
  intro x y
  rw [eq]
  exact (e.sum_comp (fun k => f k x * g k y)).symm

theorem cut_mono (h : HasCut ψ s n) (le : n ≤ m) : HasCut ψ s m := by
  obtain ⟨f,g,eq⟩ := h
  have pow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) le
  have size : Fintype.card (Fin (2 ^ n) ⊕ Fin (2 ^ m - 2 ^ n)) = 2 ^ m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  refine cut_by_index size (Sum.elim (fun k x => f x k) (fun _ _ => 0)) (Sum.elim (fun k y => g y k) (fun _ _ => 0)) ?_
  intro x y
  rw [eq, Fintype.sum_sum_type]
  simp

/-- Share the value of coordinate i between the two factors. The factor
owning i enforces the equality of the shared bit with that coordinate. -/
private theorem cut_bit (h : HasCut ψ s n) (i : Wire)
    (F G : ZMod 2 → Bits → Bits)
    (eq : ∀ x y, φ (mix t x y) =
      ψ (mix s (F (mix t x y i) x) (G (mix t x y i) y))) :
    HasCut φ t (n + 1) := by
  obtain ⟨f,g,repr⟩ := h
  have size : Fintype.card (ZMod 2 × Fin (2 ^ n)) = 2 ^ (n+1) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, pow_succ, mul_comm]
  refine cut_by_index size
    (fun p x => if i ∈ t → x i = p.1 then f (F p.1 x) p.2 else 0)
    (fun p y => if i ∉ t → y i = p.1 then g (G p.1 y) p.2 else 0) ?_
  intro x y
  rw [eq, repr, Fintype.sum_prod_type, Finset.sum_eq_single (mix t x y i)]
  · by_cases hi : i ∈ t <;> simp [mix, hi]
  · intro b _ hne
    by_cases hi : i ∈ t
    · have hx : x i ≠ b := by simpa [mix, hi] using hne.symm
      simp [hi, hx]
    · have hy : y i ≠ b := by simpa [mix, hi] using hne.symm
      simp [hi, hy]
  · simp

theorem cut_input (a : Wire → ZMod 2 → ℂ) (s : Finset Wire) : HasCut (input a) s 0 := by
  refine ⟨fun x _ => ∏ i ∈ Finset.univ with i ∈ s, a i (x i),
          fun y _ => ∏ i ∈ Finset.univ with i ∉ s, a i (y i), ?_⟩
  intro x y
  simp only [input, mix]
  simp_rw [apply_ite (a _)]
  rw [Finset.prod_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_smul]

private lemma update_left {i : Wire} (hi : i ∈ s) (x y : Bits) (b : ZMod 2) :
    Function.update (mix s x y) i b = mix s (Function.update x i b) y := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [mix, hi]
  · simp [mix, Function.update_of_ne hk]

private lemma update_right {i : Wire} (hi : i ∉ s) (x y : Bits) (b : ZMod 2) :
    Function.update (mix s x y) i b = mix s x (Function.update y i b) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [mix, hi]
  · simp [mix, Function.update_of_ne hk]

theorem cut_local (h : HasCut ψ s n) (i : Wire) (u : OneQ) :
    HasCut (localGate u i ψ) s n := by
  obtain ⟨f,g,repr⟩ := h
  by_cases hi : i ∈ s
  · refine ⟨fun x k => localGate u i (fun z => f z k) x, g, ?_⟩
    intro x y
    have hx : mix s x y i = x i := if_pos hi
    simp only [localGate, hx, update_left hi, repr, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · refine ⟨f, fun y k => localGate u i (fun z => g z k) y, ?_⟩
    intro x y
    have hy : mix s x y i = y i := if_neg hi
    simp only [localGate, hy, update_right hi, repr, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]

/-- Distinct wires are part of the circuit model. The decomposition itself
works for the amplitude update even without this restriction. -/
theorem cut_cnot (h : HasCut ψ s n) (i j : Wire) (_ne : i ≠ j) :
    HasCut (cnot i j ψ) s (n + if (i ∈ s ↔ j ∈ s) then 0 else 1) := by
  by_cases same : i ∈ s ↔ j ∈ s
  · rw [if_pos same, Nat.add_zero]
    obtain ⟨f,g,repr⟩ := h
    by_cases hi : i ∈ s
    · have hj := same.mp hi
      refine ⟨fun x => f (Function.update x j (x j + x i)), g, ?_⟩
      intro x y
      have xi : mix s x y i = x i := if_pos hi
      have xj : mix s x y j = x j := if_pos hj
      rw [cnot, xi, xj, update_left hj, repr]
    · have hj : j ∉ s := fun hj => hi (same.mpr hj)
      refine ⟨f, fun y => g (Function.update y j (y j + y i)), ?_⟩
      intro x y
      have yi : mix s x y i = y i := if_neg hi
      have yj : mix s x y j = y j := if_neg hj
      rw [cnot, yi, yj, update_right hj, repr]
  · rw [if_neg same]
    refine cut_bit h i (fun b x => Function.update x j (x j + b))
      (fun b y => Function.update y j (y j + b)) ?_
    intro x y
    unfold cnot
    congr 1
    funext k
    by_cases hk : k = j
    · subst k
      by_cases hj : j ∈ s <;> simp [mix, hj]
    · simp [mix, Function.update_of_ne hk]

theorem cut_move (h : HasCut ψ s n) (t : Finset Wire) (i : Wire)
    (same : ∀ k, k ≠ i → (k ∈ s ↔ k ∈ t)) :
    HasCut ψ t (n + if (i ∈ s ↔ i ∈ t) then 0 else 1) := by
  by_cases hi : i ∈ s ↔ i ∈ t
  · have st : s = t := by
      ext k
      by_cases hk : k = i
      · exact hk.symm ▸ hi
      · exact same k hk
    rw [if_pos hi, Nat.add_zero, ← st]
    exact h
  · rw [if_neg hi]
    refine cut_bit h i (fun b x => Function.update x i b) (fun b y => Function.update y i b) ?_
    intro x y
    congr 1
    funext k
    by_cases hk : k = i
    · subst k
      simp [mix]
    · simp [mix, Function.update_of_ne hk, same k hk]

end Golay
