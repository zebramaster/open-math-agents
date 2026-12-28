-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Attach
import Golay.Gates

/-! A cut through the enlarged graph gives a cut through the amplitude
matrix after one CNOT. Only the two affected wires change sides. -/

namespace Golay.TN

variable {ψ : State} {i j : Wire} {t : Finset Wire} {p q : Bool} {n : ℕ}

private lemma unpicked {R : Graph} {c : Color} (run : Run R c t n)
    (absent : freq R i = 0) : i ∉ t := by
  induction R generalizing t n with
  | nil =>
    obtain ⟨rfl,_⟩ := (show t = ∅ ∧ n = 0 from run)
    simp
  | cons e R ih =>
    rw [Run] at run
    obtain ⟨r,u,k,rfl,_,hr⟩ := run
    rw [freq_cons] at absent
    have he : i ∉ e.lab := by
      intro hi
      rw [if_pos hi] at absent
      omega
    have hu := ih hr (by omega)
    cases r <;> simp [pick,he,hu]

/-- The part of the cut on the remaining wires is fixed throughout. -/
private def side (i j : Wire) (t : Finset Wire) (p q : Bool) :=
  pick p {i} ∪ (pick q {j} ∪ t)

private lemma side_i (ne : i ≠ j) (hi : i ∉ t) (p q : Bool) :
    i ∈ side i j t p q ↔ p := by
  cases p <;> cases q <;> simp [side, pick, ne, hi]

private lemma side_j (ne : i ≠ j) (hj : j ∉ t) (p q : Bool) :
    j ∈ side i j t p q ↔ q := by
  cases p <;> cases q <;> simp [side, pick, ne.symm, hj]

private lemma bit_cost {A B : Prop} [Decidable A] [Decidable B]
    (ha : A ↔ p) (hb : B ↔ q) : (if (A ↔ B) then 0 else 1 : ℕ) = bit p q := by
  cases p <;> cases q <;> simp [ha, hb, bit]

private lemma move_both (ne : i ≠ j) (hi : i ∉ t) (hj : j ∉ t)
    (h : HasCut ψ (side i j t p q) n) (r s : Bool) :
    HasCut ψ (side i j t r s) (n + bit p r + bit q s) := by
  have left := cut_move h (side i j t r q) i (by
    intro k hk
    cases p <;> cases r <;> simp [side, pick, hk])
  rw [bit_cost (side_i ne hi p q) (side_i ne hi r q)] at left
  have right := cut_move left (side i j t r s) j (by
    intro k hk
    cases q <;> cases s <;> simp [side, pick, hk])
  rw [bit_cost (side_j ne hj r q) (side_j ne hj r s)] at right
  exact right

/-- On an empty cord the old input has a free choice of side. -/
private def previous (a : List ℕ) (u r : Bool) := if a = [] then u else r

private lemma cord_cost (c : Color) (x : ℕ) (a : List ℕ) (r : Bool) :
    pay c (previous a (c x) r) a + bit (previous a (c x) r) (c x) =
      pay c r (cord x a) := by
  have comm : bit r (c x) = bit (c x) r := by simp [bit, eq_comm]
  by_cases h : a = []
  · simp [h, previous, pay, bit, cord]
  · simp [h, previous, pay, cord, comm, add_comm]

private lemma shared_cost (p q r : Bool) : bit p q ≤ bit p r + bit q r := by
  cases p <;> cases q <;> cases r <;> decide


private lemma pay_one (c : Color) (x : ℕ) (p : Bool) :
    pay c p [x] = bit (c x) p := by simp [pay]

private lemma pay_two (c : Color) (x y : ℕ) (p : Bool) :
    pay c p [x,y] = bit (c x) p + bit (c y) p := by simp [pay]

private lemma pick_empty (p : Bool) : pick p ∅ = ∅ := by cases p <;> simp [pick]

theorem attach_sound {ψ : State} {V : Finset ℕ} {i j : Wire} {a b : List ℕ} {R : Graph}
    (old : Valid ψ V (before i j a b R)) (ne : i ≠ j) (x y : ℕ) :
    ∀ c s n, Run (after i j a b x y R) c s n → HasCut (cnot i j ψ) s n := by
  intro c s n run
  simp only [after, Run, pick_empty, Finset.empty_union] at run
  obtain ⟨p,_,_,rfl,rfl,q,t,_,rfl,rfl,r,_,_,rfl,rfl,
      u,_,_,rfl,rfl,v,_,k,rfl,rfl,tail⟩ := run
  have hi : i ∉ t := by
    apply unpicked tail
    have hc := old.cover i
    simp [before, ne] at hc
    omega
  have hj : j ∉ t := by
    apply unpicked tail
    have hc := old.cover j
    simp [before, ne.symm] at hc
    omega
  let l := previous a (c x) u
  let m := previous b (c y) v
  have base : HasCut ψ (side i j t l m) (pay c l a + (pay c m b + k)) :=
    old.sound c _ _ ⟨l,_,_,rfl,rfl,m,t,k,rfl,rfl,tail⟩
  have front := move_both ne hi hj base (c x) (c y)
  have gate := cut_cnot front i j ne
  rw [bit_cost (side_i ne hi (c x) (c y)) (side_j ne hj (c x) (c y))] at gate
  have back := move_both ne hi hj gate p q
  apply cut_mono back
  rw [pay_one, pay_one, pay_two]
  have hl : pay c l a + bit l (c x) = pay c u (cord x a) := cord_cost c x a u
  have hm : pay c m b + bit m (c y) = pay c v (cord y b) := cord_cost c y b v
  have hb := shared_cost (c x) (c y) r
  omega

end Golay.TN
