-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Normal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Index the edges of a regular network by list position, preserving parallel
edges. Choosing the color of each edge to include all its incident marks
gives the required cuts of the resulting cubic graph.
-/

namespace Golay.TN
open Finset

variable {ψ : State} {V : Finset ℕ} {L : Graph}

private def slot (L : Graph) (i : ℕ) : Edge := L[i]?.getD ⟨[], ∅⟩

private lemma slot_mem {i : ℕ} (hi : i ∈ range L.length) : slot L i ∈ L := by
  have hl := mem_range.mp hi
  simpa only [slot, List.getElem?_eq_getElem hl, Option.getD_some] using List.getElem_mem hl

private lemma slot_of_mem {e : Edge} (he : e ∈ L) : ∃ i ∈ range L.length, slot L i = e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨i, mem_range.mpr hi, by simp [slot, hi]⟩

private lemma slots_sum (L : Graph) (f : Edge → ℕ) :
    ∑ i ∈ range L.length, f (slot L i) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [slot, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.add_comm]

private def incident (L : Graph) (v : ℕ) : Finset ℕ :=
  (range L.length).filter (fun i => v ∈ (slot L i).pins)

private def mate (e : Edge) (v : ℕ) : ℕ :=
  match e.pins with
  | x :: y :: _ => if v = x then y else x
  | _ => 0

private lemma mate_spec (h : Regular ψ V L) {i v : ℕ} (hi : i ∈ incident L v) :
    let u := mate (slot L i) v
    u ∈ V ∧ u ≠ v ∧ i ∈ incident L u ∧ mate (slot L i) u = v ∧
    ∀ w, i ∈ incident L w → w = v ∨ w = u := by
  obtain ⟨ht, hv⟩ := mem_filter.mp hi
  have he := slot_mem ht
  have hend : ∀ w ∈ (slot L i).pins, w ∈ V :=
    fun w hw => h.ends w (List.mem_flatMap.mpr ⟨_, he, hw⟩)
  obtain ⟨x, y, hxy, hp⟩ := h.simple _ he
  simp only [hp, List.mem_cons, List.not_mem_nil, or_false] at hv hend
  have hx := hend x (.inl rfl)
  have hy := hend y (.inr rfl)
  rcases hv with rfl | rfl <;> simp [incident, ht, hp, mate, hxy, hxy.symm, hx, hy, or_comm]

private lemma deg_map (L : Graph) (v : ℕ) :
    deg L v = (L.map fun e => e.pins.count v).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp [ih]

private lemma incident_card (h : Regular ψ V L) (v : ℕ) :
    (incident L v).card = deg L v := by
  unfold incident
  rw [card_filter, deg_map, ← slots_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨x, y, hxy, hp⟩ := h.simple _ (slot_mem hi)
  by_cases hx : v = x
  · subst v
    simp [hp, hxy.symm]
  by_cases hy : v = y
  · subst v
    simp [hp, hxy]
  simp [hp, hx, hy, Ne.symm hx, Ne.symm hy]

/-- No two positions carry the same output wire, even in a multigraph. -/
private lemma unique_labels (h : Regular ψ V L) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (slot L i).lab (slot L j).lab := by
  apply disjoint_left.mpr
  intro w hwi hwj
  have hr : ∀ k, w ∈ (slot L k).lab → k ∈ range L.length := by
    intro k hw
    by_contra hbad
    have hge := Nat.le_of_not_gt (mt mem_range.mpr hbad)
    simp [slot, List.getElem?_eq_none hge] at hw
  let f : Edge → ℕ := fun e => if w ∈ e.lab then 1 else 0
  have hsub : ({i, j} : Finset ℕ) ⊆ range L.length :=
    insert_subset (hr i hwi) (singleton_subset_iff.mpr (hr j hwj))
  have hle := sum_le_sum_of_subset (f := fun k => f (slot L k)) hsub
  rw [sum_pair hij, slots_sum] at hle
  have hsum : (L.map f).sum = 1 := h.cover w
  simp [hsum, show f (slot L i) = 1 by simp [f, hwi],
    show f (slot L j) = 1 by simp [f, hwj]] at hle

private lemma label_card (h : Regular ψ V L) (i : ℕ) : (slot L i).lab.card ≤ 2 := by
  by_cases hi : i ∈ range L.length
  · exact h.labels _ (slot_mem hi)
  have hge := Nat.le_of_not_gt (mt mem_range.mpr hi)
  simp [slot, List.getElem?_eq_none hge]

private lemma touched_sum {e : Edge} {x y : ℕ} (hxy : x ≠ y) (hp : e.pins = [x, y])
    (U : Finset ℕ) (k : ℕ) :
    (∑ v ∈ U, if v ∈ e.pins then k else 0) =
      (if x ∈ U then k else 0) + (if y ∈ U then k else 0) := by
  have hpoint : ∀ v : ℕ, (if v ∈ e.pins then k else 0) =
      (if v = x then k else 0) + (if v = y then k else 0) := by
    intro v
    by_cases h : v = x
    · simp [hp, h, hxy]
    simp [hp, h]
  simp only [hpoint, sum_add_distrib, sum_ite_eq']

private lemma slot_mass (h : Regular ψ V L) :
    (∑ i ∈ range L.length, (slot L i).lab.card) = 23 := by
  have hc : (∑ w : Wire, freq L w) = 23 := by simp [h.cover, Wire]
  unfold freq at hc
  simp only [← slots_sum] at hc
  rw [sum_comm] at hc
  refine Eq.trans ?_ hc
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  simp

private lemma total_mass (h : Regular ψ V L) : mass L = 46 := by
  unfold mass
  rw [← slots_sum]
  calc
    _ = ∑ i ∈ range L.length, 2 * (slot L i).lab.card := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨x, y, _, hp⟩ := h.simple _ (slot_mem hi)
      simp [hp]
    _ = 46 := by rw [← mul_sum, slot_mass h]; rfl

private lemma total_incident (h : Regular ψ V L) :
    (∑ v ∈ V, ∑ i ∈ incident L v, (slot L i).lab.card) = 46 := by
  unfold incident
  simp only [sum_filter]
  rw [sum_comm, ← total_mass h]
  unfold mass
  rw [← slots_sum]
  apply sum_congr rfl
  intro i hi
  have he := slot_mem hi
  obtain ⟨x, y, hxy, hp⟩ := h.simple _ he
  have hx := h.ends x (List.mem_flatMap.mpr ⟨_, he, by simp [hp]⟩)
  have hy := h.ends y (List.mem_flatMap.mpr ⟨_, he, by simp [hp]⟩)
  rw [touched_sum hxy hp, if_pos hx, if_pos hy, hp]
  simp [two_mul]

private def indexedCore (h : Regular ψ V L) : Core where
  vs := V
  star := incident L
  other := fun v i => mate (slot L i) v
  label := fun i => (slot L i).lab
  deg v hv := (incident_card h v).trans (h.full v hv)
  adj _ _ _ hi := (mate_spec h hi).1
  ne _ _ _ hi := (mate_spec h hi).2.1
  flip _ _ _ hi := (mate_spec h hi).2.2.1
  rev _ _ _ hi := (mate_spec h hi).2.2.2.1
  ends _ _ _ hi w _ hw := (mate_spec h hi).2.2.2.2 w hw
  two := label_card h
  disj _ _ hij := unique_labels h hij
  total := total_incident h

private def active (U : Finset ℕ) (e : Edge) : Bool :=
  e.pins.any (fun v => decide (v ∈ U))

private def colorAt (U : Finset ℕ) : Color := fun v => decide (v ∈ U)

private lemma active_iff {U : Finset ℕ} {e : Edge} :
    active U e = true ↔ ∃ v ∈ U, v ∈ e.pins := by
  simp [active, and_comm]

private lemma edge_set (h : Regular ψ V L) (U : Finset ℕ) :
    (indexedCore h).edges U =
      (range L.length).filter (fun i => active U (slot L i) = true) := by
  ext i
  change i ∈ U.biUnion (incident L) ↔ _
  simp only [mem_biUnion, incident, mem_filter, active_iff]
  exact ⟨fun ⟨v, hv, hi, hp⟩ => ⟨hi, v, hv, hp⟩,
    fun ⟨hi, v, hv, hp⟩ => ⟨v, hv, hi, hp⟩⟩

private lemma mark_set (h : Regular ψ V L) (U : Finset ℕ) :
    (indexedCore h).marks U = L.toFinset.biUnion (fun e => pick (active U e) e.lab) := by
  unfold Core.marks
  rw [edge_set]
  ext w
  simp only [mem_biUnion, mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨i, ⟨hi, ha⟩, hw⟩
    exact ⟨_, slot_mem hi, by rw [ha]; exact hw⟩
  · rintro ⟨e, he, hw⟩
    obtain ⟨i, hi, rfl⟩ := slot_of_mem he
    cases ha : active U (slot L i) with
    | false => simp [pick, ha] at hw
    | true =>
      rw [ha] at hw
      exact ⟨i, ⟨hi, ha⟩, hw⟩

private lemma run_choice (L : Graph) (c : Color) (p : Edge → Bool) :
    Run L c (L.toFinset.biUnion (fun e => pick (p e) e.lab))
      (L.map (fun e => pay c (p e) e.pins)).sum := by
  induction L with
  | nil => simp [Run]
  | cons e L ih =>
    rw [List.toFinset_cons, biUnion_insert, List.map_cons, List.sum_cons, Run]
    exact ⟨p e, _, _, rfl, rfl, ih⟩

/-- Coloring each incident edge true charges its ends outside the set.
The ends inside contribute exactly the complementary incidence count. -/
private lemma pay_incident {e : Edge} {x y : ℕ} (hxy : x ≠ y) (hp : e.pins = [x, y])
    (U : Finset ℕ) :
    pay (colorAt U) (active U e) e.pins + (∑ v ∈ U, if v ∈ e.pins then 1 else 0) =
      2 * (if active U e then 1 else 0) := by
  rw [touched_sum hxy hp]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
    simp [active, colorAt, pay, bit, hp, hx, hy]

private lemma pins_inside (h : Regular ψ V L) {U : Finset ℕ} (hu : U ⊆ V) :
    (∑ i ∈ range L.length, ∑ v ∈ U, if v ∈ (slot L i).pins then 1 else 0) =
      3 * U.card := by
  rw [sum_comm, Nat.mul_comm]
  apply sum_const_nat
  intro v hv
  rw [← card_filter]
  exact (incident_card h v).trans (h.full v (hu hv))

private lemma pay_eq (h : Regular ψ V L) {U : Finset ℕ} (hu : U ⊆ V) :
    (L.map (fun e => pay (colorAt U) (active U e) e.pins)).sum =
      (indexedCore h).cost U := by
  unfold Core.cost
  rw [edge_set, card_filter, ← slots_sum, ← pins_inside h hu, mul_sum]
  have hsum :
      (∑ i ∈ range L.length, pay (colorAt U) (active U (slot L i)) (slot L i).pins) +
        (∑ i ∈ range L.length, ∑ v ∈ U, if v ∈ (slot L i).pins then 1 else 0) =
      ∑ i ∈ range L.length, 2 * (if active U (slot L i) then 1 else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨x, y, hxy, hp⟩ := h.simple _ (slot_mem hi)
    exact pay_incident hxy hp U
  rw [← hsum, Nat.add_sub_cancel]

theorem toCore {ψ : State} {V : Finset ℕ} {L : Graph} (s : Strong ψ) (h : Regular ψ V L) :
    ∃ G : Core, G.vs = V ∧ G.Cuts ψ ∧ V.card + 46 = fee V L := by
  refine ⟨indexedCore h, rfl, ⟨s, ?_⟩, ?_⟩
  · intro U hu
    have hr := run_choice L (colorAt U) (active U)
    rw [pay_eq h hu, ← mark_set h] at hr
    exact h.sound _ _ _ hr
  · unfold fee
    rw [total_mass h, sum_const_nat (m := 1) (fun v hv => by rw [h.full v hv]), Nat.mul_one]

end Golay.TN
