-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Suppress

namespace Golay.TN

theorem remove_empty {ψ V L} {e : Edge} (strong : Strong ψ) (h : Valid ψ V (e::L))
    (hp : e.pins = []) : Valid ψ V L ∧ fee V L = fee V (e::L) := by
  have hs := small_lab strong h.sound (by have := h.labels e (by simp); omega) (by simp [hp])
  rw [hp, List.length_nil] at hs
  have he : e.lab = ∅ := Finset.card_eq_zero.mp (by omega)
  constructor
  · refine ⟨fun v hv => h.ends v (by simp [hv]),fun a ha => h.arity a (by simp [ha]),
        fun a ha => h.labels a (by simp [ha]),fun a ha => h.stub a (by simp [ha]),?_,?_,?_⟩
    · intro v; simpa [hp] using h.deg3 v
    · intro i; simpa [he] using h.cover i
    · intro c s n r
      exact h.sound c _ _ ⟨false,s,n,by simp [pick], by simp [hp,pay],r⟩
  · simp [fee,hp]

theorem normalize {ψ : State} (strong : Strong ψ) (V : Finset ℕ) (L : Graph)
    (h : Valid ψ V L) :
    ∃ (W : Finset ℕ) (R : Graph), Regular ψ W R ∧ fee W R ≤ fee V L := by
  suffices step : ∀ k : ℕ, ∀ (U : Finset ℕ) (P : Graph), Valid ψ U P →
      2 * U.card + P.length = k →
      ∃ (W : Finset ℕ) (R : Graph), Regular ψ W R ∧ fee W R ≤ fee U P from
    step _ V L h rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U P valid size
    by_cases bad : ∃ e ∈ P, e.pins = []
    · obtain ⟨e,he,hempty⟩ := bad
      obtain ⟨s,t,eq⟩ := List.append_of_mem he
      have p : P.Perm (e::(s++t)) := eq.symm ▸ List.perm_middle
      obtain ⟨hR,hcost⟩ := remove_empty strong (valid.perm p) hempty
      obtain ⟨W,R,rw,b⟩ := ih _ (show 2*U.card+(s++t).length < k by have := p.length_eq; simp only [List.length_cons] at this; omega) U _ hR rfl
      exact ⟨W,R,rw,b.trans (by rw [hcost,fee_perm p])⟩
    by_cases good : ∀ v ∈ U, deg P v = 3 ∧ ∀ e ∈ P, v ∈ e.pins → proper e
    · refine ⟨U,P,⟨valid,fun v hv => (good v hv).1,?_⟩,le_rfl⟩
      intro e he
      have nonempty : e.pins ≠ [] := fun ht => bad ⟨e,he,ht⟩
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
      have hu := valid.ends v (by simp only [pins,List.mem_flatMap]; exact ⟨e,he,hv⟩)
      exact (good v hu).2 e he hv
    push Not at good
    obtain ⟨v,hv,hbad⟩ := good
    let f := fun e : Edge => decide (v ∈ e.pins)
    let A := P.filter f
    let R := P.filter fun e => !f e
    have hp : P.Perm (A ++ R) := (List.filter_append_perm f P).symm
    have hA : ∀ e ∈ A, v ∈ e.pins := by
      intro e he
      simpa [f] using (List.mem_filter.mp he).2
    have hR : v ∉ pins R := by
      intro hn
      obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hn
      have he' := (List.mem_filter.mp he).2
      simp [f,hm] at he'
    have hv' := valid.perm hp
    have hd : deg P v = deg A v := by
      have hh : deg R v = 0 := List.count_eq_zero.mpr hR
      rw [deg_perm hp,deg_add,hh,Nat.add_zero]
    have stats := inc_stats hA (fun e he => hv'.arity _ (by simp [he]))
      (fun e he => hv'.labels _ (by simp [he])) (fun e he => hv'.stub _ (by simp [he]))
    have hs : (merge v A).pins.length ≤ 2 := by
      have hc : (merge v A).pins.length + deg A v = (pins A).length :=
        length_dropPin v (pins A)
      by_contra hc'
      have := valid.deg3 v
      obtain ⟨e,he,hev,hb⟩ := hbad (by omega)
      exact hb (stats.2.1 (by omega) _ (List.mem_filter.mpr ⟨he,by simp [f,hev]⟩))
    have hv2 := merge_valid strong hv' hA hR hs
    have ht : 2*(U.erase v).card + (merge v A :: R).length < k := by
      have := hp.length_eq
      have ht := Finset.card_erase_add_one hv
      rw [List.length_append] at this
      rw [List.length_cons]
      omega
    obtain ⟨W,B,hr,hb⟩ := ih _ ht _ _ hv2 rfl
    exact ⟨W,B,hr,hb.trans ((merge_cost A R v hv hs hv' hA).trans (fee_perm hp U).symm.le)⟩

end Golay.TN
