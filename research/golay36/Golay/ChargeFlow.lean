-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Directed transfers on the cubic core. An extra unit on a tight zero edge goes
from the endpoint with an extension. This lets us use the same local inequality
at every vertex, including both endpoints of a pair.
-/

noncomputable section
namespace Golay.Core.Charge

open scoped Classical
variable {G : Core} {v e f g : ℕ}

/-- A complete ordering of the three ports, with a chosen first port. -/
structure Ports (G : Core) (v e f g : ℕ) : Prop where
  ve : e ∈ G.star v
  vf : f ∈ G.star v
  vg : g ∈ G.star v
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  all : G.star v = {e, f, g}

lemma ports (hv : v ∈ G.vs) (he : e ∈ G.star v) : ∃ f g, Ports G v e f g := by
  obtain ⟨f,g,hfg,H⟩ := Finset.card_eq_two.mp
    (show ((G.star v).erase e).card = 2 by rw [Finset.card_erase_of_mem he, G.deg v hv])
  have hf : f ∈ (G.star v).erase e := by simp [H]
  have hg : g ∈ (G.star v).erase e := by simp [H]
  obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
  obtain ⟨hne',hg⟩ := Finset.mem_erase.mp hg
  exact ⟨f, g, he, hf, hg, hne.symm, hne'.symm, hfg,
    by rw [← Finset.insert_erase he, H]⟩

lemma some_ports (hv : v ∈ G.vs) : ∃ e f g, Ports G v e f g := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (G.star v).card by rw [G.deg v hv]; decide)
  exact ⟨e, ports hv he⟩

lemma Ports.sum {M : Type} [AddCommMonoid M] (P : Ports G v e f g) (a : ℕ → M) :
    (∑ i ∈ G.star v, a i) = a e + (a f + a g) := by
  simp [P.all, P.ef, P.eg, P.fg]

lemma Ports.load (P : Ports G v e f g) : G.s v = G.w e + (G.w f + G.w g) :=
  P.sum G.w

lemma remote (hv : v ∈ G.vs) (he : e ∈ G.star v) :
    G.s (G.other v e) = G.w e + G.x v e := by
  have hw : G.w e ≤ G.s (G.other v e) :=
    Finset.single_le_sum (f := G.w) (fun _ _ => Nat.zero_le _) (G.flip v hv e he)
  unfold x
  omega

def tight (G : Core) (u : ℕ) := ∃ i ∈ G.star u, G.x u i = 2
def beyond (G : Core) (u e : ℕ) := ∃ i ∈ G.star u, i ≠ e ∧ G.x u i = 2
def twice (G : Core) (u e : ℕ) :=
  ∃ i ∈ G.star u, i ≠ e ∧ G.x u i = 2 ∧
    ∃ j ∈ G.star u, j ≠ e ∧ G.x u j = 2 ∧ i ≠ j
def claim (G : Core) (u e : ℕ) := ∃ i j, G.Ext e u i j

/-- The payment to a light neighbor on a zero edge. -/
def fee (G : Core) (u e : ℕ) : ℤ :=
  if G.s u = 1 then
    if twice G u e then 7 else if beyond G u e then 11 else 13
  else 13

lemma fee_bounds (G : Core) (u e : ℕ) : 7 ≤ fee G u e ∧ fee G u e ≤ 13 := by
  unfold fee
  split_ifs <;> omega

lemma fee_one (hs : G.s v = 1) (hb : beyond G v e) : fee G v e ≤ 11 := by
  unfold fee
  simp only [hs, hb, if_true]
  split <;> omega

lemma fee_two (hs : G.s v = 1) (ht : twice G v e) : fee G v e = 7 := by
  simp [fee, hs, ht]

/-- Both active endpoints may pay two on the same edge. These payments cancel. -/
def pay (G : Core) (v e : ℕ) : ℤ :=
  let u := G.other v e
  if G.s v = 3 then 20 - 10 * (G.w e : ℤ)
  else if G.s v = 2 then
    if G.w e = 0 then
      if G.s u ≤ 1 then fee G u e else if G.s u = 2 ∧ claim G v e then 1 else 0
    else if G.w e = 1 ∧ G.s u ≤ 2 ∧ tight G v then 2 else 0
  else 0

def net (G : Core) (v e : ℕ) : ℤ := pay G v e - pay G (G.other v e) e

/-- Reversing every port permutes the terms in the total payment. -/
lemma balanced (G : Core) : (∑ v ∈ G.vs, ∑ e ∈ G.star v, net G v e) = 0 := by
  let P := G.vs.sigma (α := fun _ => ℕ) G.star
  let rev : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨G.other p.1 p.2, p.2⟩
  have closed : ∀ p ∈ P, rev p ∈ P := by
    rintro ⟨v,e⟩ hp
    obtain ⟨hv,he⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_sigma.mpr ⟨G.adj v hv e he, G.flip v hv e he⟩
  have inv : ∀ p ∈ P, rev (rev p) = p := by
    rintro ⟨v,e⟩ hp
    obtain ⟨hv,he⟩ := Finset.mem_sigma.mp hp
    simp only [rev, G.rev v hv e he]
  have eq : (∑ p ∈ P, pay G p.1 p.2) = ∑ p ∈ P, pay G (G.other p.1 p.2) p.2 := by
    apply Finset.sum_nbij' rev rev closed closed inv inv
    intro p hp
    exact congrArg (fun q => pay G q.1 q.2) (inv p hp).symm
  unfold P at eq
  rw [Finset.sum_sigma, Finset.sum_sigma] at eq
  simp only [net, Finset.sum_sub_distrib, eq, sub_self]

end Golay.Core.Charge
