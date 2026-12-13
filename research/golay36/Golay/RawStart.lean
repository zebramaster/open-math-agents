-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Raw

namespace Golay.TN

/-- Initially each input is an independent unpinned output. -/
private def inputGraph : Graph := List.ofFn (fun i : Wire => ⟨[], {i}⟩)

private theorem no_pins {e : Edge} (he : e ∈ inputGraph) :
    e.pins = [] ∧ e.lab.card = 1 := by
  rw [inputGraph, List.mem_ofFn] at he
  obtain ⟨i, rfl⟩ := he
  simp

private theorem cost_zero {L : Graph} {c : Color} {s : Finset Wire} {n : ℕ}
    (hp : ∀ e ∈ L, e.pins = []) (hr : Run L c s n) : n = 0 := by
  induction L generalizing s n with
  | nil => exact (show s = ∅ ∧ n = 0 from hr).2
  | cons e r ih =>
    rw [Run] at hr
    obtain ⟨p,t,k,_,rfl,h⟩ := hr
    have hk := ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)) h
    simp [pay, hp e (List.mem_cons_self ..), hk]

theorem raw_input (a : Wire → ZMod 2 → ℂ) (cut : ∀ s, HasCut (input a) s 0) :
    Fits (input a) 0 := by
  refine ⟨∅, inputGraph, ?_, ?_, ?_⟩
  · constructor
    · intro v hv
      obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hv
      simp [(no_pins he).1] at h
    · intro e he
      simp [(no_pins he).1]
    · intro e he
      simp [(no_pins he).2]
    · intro e he _
      exact (no_pins he).2.le
    · intro v
      have h : pins inputGraph = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro w hw
        obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hw
        simp [(no_pins he).1] at h
      simp [deg, h]
    · decide +kernel
    · intro c s n hr
      rw [cost_zero (fun _ he => (no_pins he).1) hr]
      exact cut s
  · intro e he _
    simp [(no_pins he).1]
  · decide +kernel

theorem raw_local {ψ n} (i : Wire) (u : OneQ) (h : Fits ψ n)
    (cut : ∀ s b, HasCut ψ s b → HasCut (localGate u i ψ) s b) :
    Fits (localGate u i ψ) n := by
  obtain ⟨V, L, good, raw, cost⟩ := h
  exact ⟨V, L, {good with sound := fun c s b r => cut s b (good.sound c s b r)}, raw, cost⟩

private theorem exists_label {L : Graph} {i : Wire} (h : freq L i = 1) :
    ∃ e ∈ L, i ∈ e.lab := by
  induction L with
  | nil => simp at h
  | cons e r ih =>
    by_cases hi : i ∈ e.lab
    · exact ⟨e, List.mem_cons_self .., hi⟩
    · simp only [freq_cons, if_neg hi, zero_add] at h
      obtain ⟨f, hf, hi'⟩ := ih h
      exact ⟨f, List.mem_cons_of_mem _ hf, hi'⟩

private theorem exists_stub {ψ : State} {V L} (ok : Valid ψ V L) (raw : Raw L) (i : Wire) :
    ∃ a : List ℕ, a.length ≤ 1 ∧ (⟨a, {i}⟩ : Edge) ∈ L := by
  obtain ⟨⟨a, lab⟩, he, hi⟩ := exists_label (ok.cover i)
  have ha : a.length ≤ 1 := raw _ he ⟨i, hi⟩
  have hs : lab.card ≤ 1 := ok.stub _ he (Nat.lt_succ_of_le ha)
  have eq : {i} = lab := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hi) (by simpa using hs)
  exact ⟨a, ha, by rw [eq]; exact he⟩

/-- Put two distinct output stubs first, leaving the remainder as a list. -/
theorem extract_two {ψ : State} {V L} (ok : Valid ψ V L) (raw : Raw L)
    (i j : Wire) (ne : i ≠ j) :
    ∃ (a b : List ℕ) (R : Graph), a.length ≤ 1 ∧ b.length ≤ 1 ∧
      L.Perm (⟨a, {i}⟩ :: ⟨b, {j}⟩ :: R) := by
  obtain ⟨a, ha, hi⟩ := exists_stub ok raw i
  obtain ⟨b, hb, hj⟩ := exists_stub ok raw j
  obtain ⟨l, r, hL⟩ := List.append_of_mem hi
  have hp : L.Perm (⟨a, {i}⟩ :: (l ++ r)) := by rw [hL]; exact List.perm_middle
  have hj' : (⟨b, {j}⟩ : Edge) ∈ l ++ r := by
    rcases List.mem_cons.mp (hp.mem_iff.mp hj) with eq | h
    · have e := congrArg Edge.lab eq
      simp [ne.symm] at e
    · exact h
  obtain ⟨m, n, hmn⟩ := List.append_of_mem hj'
  refine ⟨a, b, m ++ n, ha, hb, hp.trans (List.Perm.cons _ ?_)⟩
  rw [hmn]
  exact List.perm_middle

end Golay.TN
