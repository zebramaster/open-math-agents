-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Fuse

namespace Golay.TN

def proper (e : Edge) := ∃ x y : ℕ, x ≠ y ∧ e.pins = [x,y]

theorem proper_of_count (e : Edge) (v : ℕ) (hc : e.pins.count v = 1) (hl : e.pins.length = 2) :
    proper e := by
  obtain ⟨l,S⟩ := e
  simp only at hc hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z,r⟩⟩⟩
  · simp at hl
  · simp at hl
  · refine ⟨x,y,?_,rfl⟩
    rintro rfl
    by_cases h : x = v <;> simp [h] at hc
  · simp at hl

theorem inc_stats {v : ℕ} {A : Graph}
    (inc : ∀ e ∈ A, v ∈ e.pins) (ar : ∀ e ∈ A, e.pins.length ≤ 2)
    (lab : ∀ e ∈ A, e.lab.card ≤ 2)
    (st : ∀ e ∈ A, e.pins.length < 2 → e.lab.card ≤ 1) :
    (pins A).length ≤ 2 * deg A v ∧
    ((pins A).length = 2 * deg A v → ∀ e ∈ A, proper e) ∧
    (labs A).card ≤ 2 * deg A v ∧ (labs A).card ≤ mass A ∧
    2 * (labs A).card + (pins A).length ≤ mass A + 2 * deg A v := by
  induction A with
  | nil => simp [labs]
  | cons e r ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih (fun f hf => inc _ (by simp [hf]))
      (fun f hf => ar _ (by simp [hf])) (fun f hf => lab _ (by simp [hf]))
      (fun f hf => st _ (by simp [hf]))
    have ha := ar e (by simp)
    have hl := lab e (by simp)
    have hs := st e (by simp)
    have hm := List.count_pos_iff.mpr (inc e (by simp))
    have hu := Finset.card_union_le e.lab (labs r)
    have hme : e.lab.card ≤ e.pins.length * e.lab.card ∧
        2 * e.lab.card + e.pins.length ≤ e.pins.length * e.lab.card + 2 * e.pins.count v := by
      have hh := List.count_le_length (a:=v) (l:=e.pins)
      rcases show e.pins.length = 1 ∨ e.pins.length = 2 by omega with h|h <;> rw [h] <;> omega
    simp only [pins_cons,List.length_append,deg_cons,labs,mass_cons]
    refine ⟨by omega,?_,by omega,by omega,by omega⟩
    intro he f hf
    rcases List.mem_cons.mp hf with rfl | h
    · exact proper_of_count f v (by omega) (by omega)
    exact h2 (by omega) f h

variable {ψ : State} {V : Finset ℕ} {A R : Graph} {v : ℕ}

lemma merge_away (A : Graph) (R : Graph) (v u : ℕ) (h : u ≠ v) :
    deg (merge v A :: R) u = deg (A++R) u := by
  simp only [deg_cons,deg_add,merge,dropPin]
  rw [List.count_filter (by simp [h])]
  rfl

lemma merge_cost (A : Graph) (R : Graph) (v : ℕ) (hv : v ∈ V)
    (hs : (merge v A).pins.length ≤ 2)
    (h : Valid ψ V (A++R)) (inc : ∀ e ∈ A, v ∈ e.pins) :
    fee (V.erase v) (merge v A :: R) ≤ fee V (A++R) := by
  have eq : (∑ u ∈ V.erase v, (deg (merge v A :: R) u - 2)) =
      ∑ u ∈ V.erase v, (deg (A++R) u - 2) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [merge_away _ _ _ _ (Finset.mem_erase.mp hu).1]
  have ha := inc_stats inc (fun e he => h.arity e (by simp [he]))
    (fun e he => h.labels e (by simp [he])) (fun e he => h.stub e (by simp [he]))
  have hc : (merge v A).pins.length + deg A v = (pins A).length :=
    length_dropPin v (pins A)
  have hm : (merge v A).pins.length * (labs A).card ≤ mass A + (deg A v - 2) := by
    rcases show (merge v A).pins.length = 0 ∨ (merge v A).pins.length = 1 ∨
      (merge v A).pins.length = 2 by omega with h0|h0|h0 <;> rw [h0] <;> omega
  unfold fee
  rw [eq,← Finset.sum_erase_add _ _ hv, mass_cons, mass_add, deg_add]
  change _ + ((merge v A).pins.length * (labs A).card + _) ≤ _
  omega

theorem merge_valid (strong : Strong ψ)
    (h : Valid ψ V (A++R)) (inc : ∀ e ∈ A, v ∈ e.pins)
    (hout : v ∉ pins R) (hs : (merge v A).pins.length ≤ 2) :
    Valid ψ (V.erase v) (merge v A :: R) := by
  have hm := merge_sound hout h.sound
  have hr : deg R v = 0 := List.count_eq_zero.mpr hout
  have hd := h.deg3 v
  rw [deg_add,hr] at hd
  have ha := inc_stats inc (fun e he => h.arity e (by simp [he]))
    (fun e he => h.labels e (by simp [he])) (fun e he => h.stub e (by simp [he]))
  have hsmall := small_lab strong hm (show (labs A).card ≤ 6 by omega) hs
  refine ⟨?_,?_,?_,?_,?_,?_,hm⟩
  · intro u hu
    simp only [pins_cons,merge,dropPin,List.mem_append,List.mem_filter,bne_iff_ne] at hu
    refine Finset.mem_erase.mpr ⟨?_, h.ends u ?_⟩
    · rintro rfl; rcases hu with h|h <;> simp_all
    · rw [pins_add,List.mem_append]; exact hu.imp_left And.left
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hs
    exact h.arity _ (by simp [he])
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · omega
    exact h.labels _ (by simp [he])
  · intro e he he'
    rcases List.mem_cons.mp he with rfl | he
    · omega
    exact h.stub _ (by simp [he]) he'
  · intro u
    by_cases hu : u = v
    · subst u
      rw [deg_cons, List.count_eq_zero.mpr (by simp [merge,dropPin]),hr]
      decide
    rw [merge_away _ _ _ _ hu]
    exact h.deg3 u
  · intro i
    have hcov := h.cover i
    rw [freq_add] at hcov
    simp only [freq_cons,merge,labs_freq]
    split <;> omega

end Golay.TN
