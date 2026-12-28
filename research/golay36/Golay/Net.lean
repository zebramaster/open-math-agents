-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Core
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

namespace Golay
namespace TN

structure Edge where
  pins : List ℕ
  lab : Finset Wire
deriving DecidableEq

abbrev Graph := List Edge
abbrev Color := ℕ → Bool

def bit (p q : Bool) : ℕ := if p = q then 0 else 1
def pay (c : Color) (p : Bool) (l : List ℕ) : ℕ := (l.map fun v => bit (c v) p).sum
def pick (p : Bool) (s : Finset Wire) := if p then s else ∅
def Run : Graph → Color → Finset Wire → ℕ → Prop
  | [], _, s, n => s = ∅ ∧ n = 0
  | e :: r, c, s, n => ∃ p t k, s = pick p e.lab ∪ t ∧ n = pay c p e.pins + k ∧ Run r c t k

def pins (L : Graph) := L.flatMap Edge.pins
def deg (L : Graph) (v : ℕ) := (pins L).count v
def mass (L : Graph) := (L.map fun e => e.pins.length * e.lab.card).sum
def freq (L : Graph) (i : Wire) := ((L.map fun e => if i ∈ e.lab then 1 else 0) : List ℕ).sum
def fee (V : Finset ℕ) (L : Graph) := (∑ v ∈ V, (deg L v - 2)) + mass L

structure Valid (ψ : State) (V : Finset ℕ) (L : Graph) : Prop where
  ends : ∀ v ∈ pins L, v ∈ V
  arity : ∀ e ∈ L, e.pins.length ≤ 2
  labels : ∀ e ∈ L, e.lab.card ≤ 2
  stub : ∀ e ∈ L, e.pins.length < 2 → e.lab.card ≤ 1
  deg3 : ∀ v, deg L v ≤ 3
  cover : ∀ i, freq L i = 1
  sound : ∀ c s n, Run L c s n → HasCut ψ s n

@[simp] theorem pins_cons (e : Edge) (L : Graph) : pins (e :: L) = e.pins ++ pins L := by
  simp [pins]
@[simp] theorem pins_nil : pins [] = [] := rfl
@[simp] theorem pins_add (L R : Graph) : pins (L ++ R) = pins L ++ pins R := by
  simp [pins]
@[simp] theorem deg_cons (e : Edge) (L : Graph) (v : ℕ) :
    deg (e :: L) v = e.pins.count v + deg L v := by simp [deg]
@[simp] theorem deg_nil (v : ℕ) : deg [] v = 0 := by simp [deg]
@[simp] theorem deg_add (L R : Graph) (v : ℕ) : deg (L ++ R) v = deg L v + deg R v := by
  simp [deg]
@[simp] theorem mass_cons (e : Edge) (L : Graph) :
    mass (e :: L) = e.pins.length * e.lab.card + mass L := by simp [mass]
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_add (L R : Graph) : mass (L ++ R) = mass L + mass R := by simp [mass]
@[simp] theorem freq_cons (e : Edge) (L : Graph) (i : Wire) :
    freq (e :: L) i = (if i ∈ e.lab then 1 else 0) + freq L i := by simp [freq]
@[simp] theorem freq_nil (i : Wire) : freq [] i = 0 := rfl
@[simp] theorem freq_add (L R : Graph) (i : Wire) :
    freq (L ++ R) i = freq L i + freq R i := by simp [freq]

lemma run_perm {L R : Graph} (h : L.Perm R) (c : Color) (s : Finset Wire) (n : ℕ) :
    Run L c s n → Run R c s n := by
  induction h generalizing s n with
  | nil => exact id
  | cons e hp ih =>
    simp only [Run]
    rintro ⟨p,t,k,hs,hn,ht⟩
    exact ⟨p,t,k,hs,hn,ih _ _ ht⟩
  | swap e f r =>
    simp only [Run]
    rintro ⟨p,_,_,rfl,rfl,q,t,k,rfl,rfl,hr⟩
    exact ⟨q,_,_,Finset.union_left_comm .., Nat.add_left_comm ..,p,t,k,rfl,rfl,hr⟩
  | trans _ _ ih ij => exact fun h => ij _ _ (ih _ _ h)

theorem deg_perm {L R : Graph} (h : L.Perm R) (v : ℕ) : deg L v = deg R v := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [deg_cons,ih]
  | swap => simp only [deg_cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem fee_perm {L R : Graph} (h : L.Perm R) (V : Finset ℕ) : fee V L = fee V R := by
  unfold fee mass
  simp only [deg_perm h, (h.map (fun e => e.pins.length * e.lab.card)).sum_eq]

theorem Valid.perm {ψ V L R} (h : Valid ψ V L) (p : List.Perm L R) : Valid ψ V R where
  ends v hv := h.ends v (by simp only [pins, List.mem_flatMap] at hv ⊢; simpa only [p.mem_iff] using hv)
  arity e he := h.arity e (p.mem_iff.mpr he)
  labels e he := h.labels e (p.mem_iff.mpr he)
  stub e he := h.stub e (p.mem_iff.mpr he)
  deg3 v := deg_perm p v ▸ h.deg3 v
  cover i := by
    unfold freq
    rw [← (p.map (fun (e : Edge) => if i ∈ e.lab then 1 else (0:ℕ))).sum_eq]
    exact h.cover i
  sound c s n r := h.sound c s n (run_perm p.symm _ _ _ r)

end TN
end Golay
