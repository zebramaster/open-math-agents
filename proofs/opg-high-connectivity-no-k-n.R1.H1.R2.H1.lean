import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H1_R2
import Mathlib

-- Proof of opg-high-connectivity-no-k-n.R1.H1.R2.H1
-- Credit: @zebramaster

/-!
# Every 4-Vertex-Connected Finite Simple Graph Contains a `K_4` Minor

We prove `OMA.R_opg_high_connectivity_no_k_n_R1_H1_R2.H1`: every 4-vertex-connected finite simple
graph `G` on `V` admits a `K_4` minor.

Proof outline:
1. Pick any vertex `v₀ ∈ V`. By 4-connectivity, every vertex `u ≠ v₀` has at least 3 neighbors
   in `V \ {v₀}`.
2. Taking a maximum-length simple path `p` in `V \ {v₀}`, all neighbors of `p[0]` in `V \ {v₀}`
   lie on `p`; hence `p[0]` has a neighbor `p[k]` with `k >= 2`, yielding a cycle `C = p.take (k + 1)`
   of length `L >= 3` avoiding `v₀`.
3. Let `H` be the connected component of `v₀` in `G - C`, and let `S ⊆ C` be the set of vertices
   on `C` adjacent to `H`. If `|S| < 3`, then `|S| < 4`, so `G - S` is connected while `C \ S` is
   nonempty; any path in `G - S` from `v₀` to `C \ S` must first enter `C` via a vertex of `S`,
   contradiction. Thus `|S| >= 3`.
4. Choosing three vertices of `S` at cycle indices `i₀ < i₁ < i₂ < L` and splitting `C` into
   three disjoint nonempty arcs `[i₀, i₁)`, `[i₁, i₂)`, `[i₂, L) ∪ [0, i₀)`, the four branch
   sets `(H, A₁, A₂, A₃)` witness a `K_4` minor of `G`.
-/

namespace OMA.P_opg_high_connectivity_no_k_n_R1_H1_R2_H1

open SimpleGraph OMA.S_opg_high_connectivity_no_k_n
open scoped Classical

/- Section 1: Minimum degree in G - {v₀} and existence of a cycle avoiding v₀ -/

private lemma exists_three_neighbors_ne {V : Type} [Fintype V] {G : SimpleGraph V}
    (h4 : IsKVertexConnected G 4) (v₀ u : V) (huv : u ≠ v₀) :
    3 ≤ (Finset.univ.filter (fun w : V => w ≠ v₀ ∧ G.Adj u w)).card := by
  set N : Finset V := Finset.univ.filter (fun w : V => w ≠ v₀ ∧ G.Adj u w)
  by_contra hlt
  push Not at hlt
  let X : Finset V := insert v₀ N
  have hX_card : X.card < 4 := by
    have := Finset.card_insert_le v₀ N
    dsimp only [X]
    omega
  have huX : u ∉ X := by
    simp only [X, Finset.mem_insert, N, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (rfl | ⟨_, hadj⟩)
    · exact huv rfl
    · exact G.loopless.irrefl u hadj
  have hEx_z : ∃ z : V, z ≠ u ∧ z ∉ X := by
    have hcard : (insert u X).card < Fintype.card V := by
      have := Finset.card_insert_le u X
      have := h4.1
      omega
    have hne_univ : insert u X ≠ Finset.univ := by
      intro hEq
      rw [hEq, Finset.card_univ] at hcard
      omega
    obtain ⟨z, hz⟩ : ∃ z : V, z ∉ insert u X := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    simp only [Finset.mem_insert, not_or] at hz
    exact ⟨z, hz.1, hz.2⟩
  obtain ⟨z, hzu, hzX⟩ := hEx_z
  have hconn := h4.2 X hX_card
  obtain ⟨walk⟩ := hconn.preconnected ⟨u, huX⟩ ⟨z, hzX⟩
  cases walk with
  | nil => exact hzu rfl
  | @cons _ b _ hadj _ =>
    have hb_notX : b.1 ∉ X := b.2
    have hbu_adj : G.Adj u b.1 := hadj
    have hbv₀ : b.1 ≠ v₀ := fun hEq => hb_notX (by simp [X, hEq])
    have hbN : b.1 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv₀, hbu_adj⟩
    exact hb_notX (Finset.mem_insert_of_mem hbN)

private def IsSimplePathAvoid {V : Type} (G : SimpleGraph V) (v₀ : V) (p : List V) : Prop :=
  p.Nodup ∧ (∀ x ∈ p, x ≠ v₀) ∧
    ∀ (i : ℕ) (h : i + 1 < p.length), G.Adj (p[i]'(by omega)) (p[i + 1]'h)

private lemma exists_cycle_avoiding {V : Type} [Fintype V] {G : SimpleGraph V}
    (h4 : IsKVertexConnected G 4) (v₀ : V) :
    ∃ C : List V, 3 ≤ C.length ∧ C.Nodup ∧ (∀ x ∈ C, x ≠ v₀) ∧
      ∀ (i : ℕ) (hi : i < C.length),
        G.Adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  -- Pick some u₀ ≠ v₀ to witness a length-1 path
  have hex_u0 : ∃ u₀ : V, u₀ ≠ v₀ := by
    have h1 : ({v₀} : Finset V).card < Fintype.card V := by
      have := h4.1; simp; omega
    have hne : ({v₀} : Finset V) ≠ Finset.univ := fun h => by
      rw [h, Finset.card_univ] at h1; omega
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr (fun x => by simp [hall x]))
  obtain ⟨u₀, hu₀⟩ := hex_u0
  -- Lengths of simple paths avoiding v₀ are bounded by Fintype.card V
  let Slen : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ p : List V, IsSimplePathAvoid G v₀ p ∧ p.length = k)
  have h1_mem : 1 ∈ Slen := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := h4.1; omega),
      [u₀], ⟨by simp, fun x hx => by simp at hx; rwa [hx], fun i h => by simp at h⟩, rfl⟩
  obtain ⟨Lmax, hLmax_mem, hLmax_max⟩ := Finset.exists_max_image Slen id ⟨1, h1_mem⟩
  obtain ⟨p, hp_valid, hp_len⟩ := (Finset.mem_filter.mp hLmax_mem).2
  have hp_pos : 0 < p.length := by
    have : 1 ≤ Lmax := hLmax_max 1 h1_mem
    omega
  let u : V := p[0]'hp_pos
  have hu_mem : u ∈ p := List.getElem_mem hp_pos
  have hu_ne : u ≠ v₀ := hp_valid.2.1 u hu_mem
  -- Every neighbor of u other than v₀ must already lie on p
  have hnbr_in_p : ∀ w : V, w ≠ v₀ → G.Adj u w → w ∈ p := by
    intro w hwv hadj
    by_contra hnot
    let p' : List V := w :: p
    have hp'_valid : IsSimplePathAvoid G v₀ p' := by
      refine ⟨List.nodup_cons.mpr ⟨hnot, hp_valid.1⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxp
        · exact hwv
        · exact hp_valid.2.1 x hxp
      · intro i hi
        cases i with
        | zero =>
          simpa [p', u] using hadj.symm
        | succ i' =>
          have hi' : i' + 1 < p.length := by simp [p'] at hi; omega
          simpa [p'] using hp_valid.2.2 i' hi'
    have hp'_len_le : p'.length ≤ Fintype.card V := by
      have hcard : p'.toFinset.card = p'.length := List.toFinset_card_of_nodup hp'_valid.1
      have hle : p'.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    have hmem_Slen : p'.length ∈ Slen :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p', hp'_valid, rfl⟩
    have hle_max : p'.length ≤ Lmax := hLmax_max p'.length hmem_Slen
    simp [p'] at hle_max
    omega
  -- Since u has at least 3 neighbors in V \ {v₀}, one has index >= 2 in p
  let N : Finset V := Finset.univ.filter (fun w : V => w ≠ v₀ ∧ G.Adj u w)
  have hN3 : 3 ≤ N.card := exists_three_neighbors_ne h4 v₀ u hu_ne
  have hp_ge2 : 2 ≤ p.length := by
    have hsub : N ⊆ p.toFinset := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwv, hadj⟩
      exact List.mem_toFinset.mpr (hnbr_in_p w hwv hadj)
    have hle1 : N.card ≤ p.toFinset.card := Finset.card_le_card hsub
    have hle2 : p.toFinset.card ≤ p.length := List.toFinset_card_le p
    omega
  let excl : Finset V := {p[0]'hp_pos, p[1]'(by omega)}
  have hrem_pos : 0 < (N \ excl).card := by
    have h1 : excl.card ≤ 2 := Finset.card_le_two
    have h2 : N.card - excl.card ≤ (N \ excl).card := Finset.le_card_sdiff excl N
    omega
  obtain ⟨w, hw_sdiff⟩ := Finset.card_pos.mp hrem_pos
  have hwN : w ∈ N := (Finset.mem_sdiff.mp hw_sdiff).1
  have hw_not_excl : w ∉ excl := (Finset.mem_sdiff.mp hw_sdiff).2
  rcases (Finset.mem_filter.mp hwN).2 with ⟨hwv, huw⟩
  have hwp : w ∈ p := hnbr_in_p w hwv huw
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hwp
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact hw_not_excl (by simp [excl, hk_eq])
    · exact hw_not_excl (by simp [excl, hk_eq])
  let C : List V := p.take (k + 1)
  have hC_len : C.length = k + 1 := by
    dsimp only [C]
    rw [List.length_take]
    omega
  refine ⟨C, by omega, hp_valid.1.sublist (List.take_sublist _ _),
    fun x hx => hp_valid.2.1 x (List.mem_of_mem_take hx), ?_⟩
  intro i hi
  have hi_k : i < k + 1 := by omega
  have hCi : C[i]'hi = p[i]'(by omega) := List.getElem_take
  rw [hCi]
  by_cases hik : i = k
  · subst hik
    have hmod : (i + 1) % C.length = 0 := by rw [hC_len]; exact Nat.mod_self _
    have hC0 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = p[0]'hp_pos := by
      simp only [hmod]
      exact List.getElem_take
    rw [hC0, hk_eq]
    exact huw.symm
  · have hilt : i + 1 < k + 1 := by omega
    have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hC1 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = p[i + 1]'(by omega) := by
      simp only [hmod]
      exact List.getElem_take
    rw [hC1]
    exact hp_valid.2.2 i (by omega)

/- Section 2: Component H of v₀ in G - C and 3 distinct neighbors on C -/

private lemma walk_lift_to_component {V : Type} {G : SimpleGraph V} {Cset : Set V}
    {v₀ : V} (hv₀ : v₀ ∉ Cset) :
    let H : Set V := {x : V | ∃ hx : x ∉ Cset, (G.induce Csetᶜ).Reachable ⟨v₀, hv₀⟩ ⟨x, hx⟩}
    ∀ {a b : (Csetᶜ : Set V)} (w : (G.induce Csetᶜ).Walk a b) (ha : a.1 ∈ H),
      (G.induce H).Reachable ⟨a.1, ha⟩ ⟨b.1, ⟨b.2, ha.2.trans w.reachable⟩⟩ := by
  intro H a b w
  induction w with
  | nil =>
    intro ha
    exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    intro ha
    have hyH : y.1 ∈ H := ⟨y.2, ha.2.trans (SimpleGraph.Adj.reachable hxy)⟩
    have hstep : (G.induce H).Adj ⟨x.1, ha⟩ ⟨y.1, hyH⟩ := hxy
    exact hstep.reachable.trans (ih hyH)

private lemma component_connected {V : Type} {G : SimpleGraph V} {Cset : Set V}
    {v₀ : V} (hv₀ : v₀ ∉ Cset) :
    let H : Set V := {x : V | ∃ hx : x ∉ Cset, (G.induce Csetᶜ).Reachable ⟨v₀, hv₀⟩ ⟨x, hx⟩}
    (G.induce H).Connected := by
  intro H
  have hv₀H : v₀ ∈ H := ⟨hv₀, SimpleGraph.Reachable.refl _⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨v₀, hv₀H⟩⟩⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩
  have hrx : (G.induce H).Reachable ⟨v₀, hv₀H⟩ ⟨x, hx⟩ := by
    obtain ⟨w⟩ := hx.2
    exact walk_lift_to_component hv₀ w hv₀H
  have hry : (G.induce H).Reachable ⟨v₀, hv₀H⟩ ⟨y, hy⟩ := by
    obtain ⟨w⟩ := hy.2
    exact walk_lift_to_component hv₀ w hv₀H
  exact hrx.symm.trans hry

private lemma walk_enters_C_at_neighbor {V : Type} {G : SimpleGraph V} {Cset : Set V}
    {v₀ : V} (hv₀ : v₀ ∉ Cset) {S : Finset V}
    (hS : ∀ w ∈ Cset, ∀ u, (∃ hu : u ∉ Cset, (G.induce Csetᶜ).Reachable ⟨v₀, hv₀⟩ ⟨u, hu⟩) →
      G.Adj u w → w ∈ S) :
    ∀ {a b : ((S : Set V)ᶜ : Set V)}, (G.induce (S : Set V)ᶜ).Walk a b →
      (∃ ha : a.1 ∉ Cset, (G.induce Csetᶜ).Reachable ⟨v₀, hv₀⟩ ⟨a.1, ha⟩) →
      b.1 ∈ Cset → False := by
  intro a b w
  induction w with
  | nil =>
    intro ha hb
    exact ha.1 hb
  | @cons x y z hxy rest ih =>
    intro hxH hzC
    by_cases hyC : y.1 ∈ Cset
    · exact y.2 (hS y.1 hyC x.1 hxH hxy)
    · have hyH : ∃ hy : y.1 ∉ Cset, (G.induce Csetᶜ).Reachable ⟨v₀, hv₀⟩ ⟨y.1, hy⟩ :=
        ⟨hyC, hxH.2.trans (SimpleGraph.Adj.reachable (show (G.induce Csetᶜ).Adj ⟨x.1, hxH.1⟩ ⟨y.1, hyC⟩ from hxy))⟩
      exact ih hyH hzC

private lemma three_neighbors_on_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    (h4 : IsKVertexConnected G 4) {v₀ : V} {C : List V}
    (hC3 : 3 ≤ C.length) (hCnodup : C.Nodup) (hCv₀ : ∀ x ∈ C, x ≠ v₀) :
    let Cset : Set V := {x | x ∈ C}
    have hv₀ : v₀ ∉ Cset := fun h => hCv₀ v₀ h rfl
    let H : Set V := {x : V | ∃ hx : x ∉ Cset, (G.induce Csetᶜ).Reachable ⟨v₀, hv₀⟩ ⟨x, hx⟩}
    let S : Finset V := C.toFinset.filter (fun w => ∃ u ∈ H, G.Adj u w)
    3 ≤ S.card := by
  intro Cset hv₀ H S
  by_contra hlt
  push Not at hlt
  have hS_lt4 : S.card < 4 := by omega
  have hCcard : C.toFinset.card = C.length := List.toFinset_card_of_nodup hCnodup
  have hEx_c0 : ∃ c₀ ∈ C.toFinset, c₀ ∉ S := by
    by_contra hall
    push Not at hall
    have hsub : C.toFinset ⊆ S := hall
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨c₀, hc₀C, hc₀S⟩ := hEx_c0
  have hv₀S : v₀ ∉ S := by
    intro h
    have hvC : v₀ ∈ C := List.mem_toFinset.mp (Finset.mem_filter.mp h).1
    exact hCv₀ v₀ hvC rfl
  have hconn := h4.2 S hS_lt4
  obtain ⟨walk⟩ := hconn.preconnected ⟨v₀, hv₀S⟩ ⟨c₀, hc₀S⟩
  have hS_prop : ∀ w ∈ Cset, ∀ u,
      (∃ hu : u ∉ Cset, (G.induce Csetᶜ).Reachable ⟨v₀, hv₀⟩ ⟨u, hu⟩) →
      G.Adj u w → w ∈ S := by
    intro w hw u huH hadj
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw, u, huH, hadj⟩
  exact walk_enters_C_at_neighbor hv₀ hS_prop walk ⟨hv₀, SimpleGraph.Reachable.refl _⟩
    (List.mem_toFinset.mp hc₀C)

/- Section 3: Splitting the cycle into three connected arcs -/

private lemma exists_three_sorted_indices {L : ℕ} {I : Finset (Fin L)} (hI : 3 ≤ I.card) :
    ∃ (a b c : Fin L), a.val < b.val ∧ b.val < c.val ∧ a ∈ I ∧ b ∈ I ∧ c ∈ I := by
  let e : Fin I.card ↪o Fin L := I.orderEmbOfFin rfl
  let a : Fin L := e ⟨0, by omega⟩
  let b : Fin L := e ⟨1, by omega⟩
  let c : Fin L := e ⟨2, by omega⟩
  have hab : a.val < b.val := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hbc : b.val < c.val := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have ha : a ∈ I := Finset.orderEmbOfFin_mem I rfl _
  have hb : b ∈ I := Finset.orderEmbOfFin_mem I rfl _
  have hc : c ∈ I := Finset.orderEmbOfFin_mem I rfl _
  exact ⟨a, b, c, hab, hbc, ha, hb, hc⟩

private lemma cycle_interval_reachable {V : Type} {G : SimpleGraph V} {C : List V}
    (hC_pos : 0 < C.length)
    (hC_adj : ∀ (i : ℕ) (hi : i < C.length),
      G.Adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ hC_pos)))
    {A : Set V} {lo hi : ℕ} (hhi : hi < C.length)
    (hA : ∀ (t : ℕ) (_ : lo ≤ t) (_ : t ≤ hi), (C[t]'(by omega)) ∈ A) :
    ∀ (t : ℕ) (ht_lo : lo ≤ t) (ht_hi : t ≤ hi),
      (G.induce A).Reachable ⟨C[lo]'(by omega), hA lo le_rfl (by omega)⟩
        ⟨C[t]'(by omega), hA t ht_lo ht_hi⟩ := by
  have hstep : ∀ d : ℕ, ∀ (t : ℕ) (ht_lo : lo ≤ t) (ht_hi : t ≤ hi), t = lo + d →
      (G.induce A).Reachable ⟨C[lo]'(by omega), hA lo le_rfl (by omega)⟩
        ⟨C[t]'(by omega), hA t ht_lo ht_hi⟩ := by
    intro d
    induction d with
    | zero =>
      intro t ht_lo ht_hi hEq
      have ht : t = lo := by omega
      subst ht
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro t ht_lo ht_hi hEq
      have hprev_lo : lo ≤ lo + d := by omega
      have hprev_hi : lo + d ≤ hi := by omega
      have h1 := ih (lo + d) hprev_lo hprev_hi rfl
      have hmod : (lo + d + 1) % C.length = t := by
        have hsum : lo + d + 1 = t := by omega
        rw [hsum]
        exact Nat.mod_eq_of_lt (by omega)
      have hadj : G.Adj (C[lo + d]'(by omega)) (C[t]'(by omega)) := by
        have h := hC_adj (lo + d) (by omega)
        simpa only [hmod] using h
      exact h1.trans (SimpleGraph.Adj.reachable (show (G.induce A).Adj _ _ from hadj))
  intro t ht_lo ht_hi
  exact hstep (t - lo) t ht_lo ht_hi (by omega)

/- Section 4: Main theorem -/

private theorem k4_minor_of_four_connected (V : Type) [Fintype V] (G : SimpleGraph V)
    (h4 : IsKVertexConnected G 4) :
    IsMinor (⊤ : SimpleGraph (Fin 4)) G := by
  have hVpos : 0 < Fintype.card V := by have := h4.1; omega
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hVpos
  obtain ⟨C, hC3, hCnodup, hCv₀, hCadj⟩ := exists_cycle_avoiding h4 v₀
  have hCpos : 0 < C.length := by omega
  let Cset : Set V := {x | x ∈ C}
  have hv₀ : v₀ ∉ Cset := fun h => hCv₀ v₀ h rfl
  let H : Set V := {x : V | ∃ hx : x ∉ Cset, (G.induce Csetᶜ).Reachable ⟨v₀, hv₀⟩ ⟨x, hx⟩}
  let S : Finset V := C.toFinset.filter (fun w => ∃ u ∈ H, G.Adj u w)
  have hS3 : 3 ≤ S.card := three_neighbors_on_cycle h4 hC3 hCnodup hCv₀
  -- Transfer S to indices in Fin C.length
  let I : Finset (Fin C.length) := Finset.univ.filter (fun idx => C[idx.val] ∈ S)
  have hI_card : I.card = S.card := by
    refine Finset.card_bij (fun idx _ => C[idx.val]) ?_ ?_ ?_
    · intro idx hidx
      exact (Finset.mem_filter.mp hidx).2
    · intro idx₁ _ idx₂ _ hEq
      exact List.nodup_iff_injective_getElem.mp hCnodup hEq
    · intro w hwS
      have hwC : w ∈ C := List.mem_toFinset.mp (Finset.mem_filter.mp hwS).1
      obtain ⟨k, hklt, hkeq⟩ := List.getElem_of_mem hwC
      refine ⟨⟨k, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hkeq] using hwS⟩, hkeq⟩
  obtain ⟨a₀, a₁, a₂, hi₀₁, hi₁₂, hi₀I, hi₁I, hi₂I⟩ :=
    exists_three_sorted_indices (hI_card.symm ▸ hS3)
  let i₀ : ℕ := a₀.val
  let i₁ : ℕ := a₁.val
  let i₂ : ℕ := a₂.val
  have hi₂L : i₂ < C.length := a₂.isLt
  have hi₀S : C[i₀]'(by omega) ∈ S := (Finset.mem_filter.mp hi₀I).2
  have hi₁S : C[i₁]'(by omega) ∈ S := (Finset.mem_filter.mp hi₁I).2
  have hi₂S : C[i₂]'(by omega) ∈ S := (Finset.mem_filter.mp hi₂I).2
  -- Define the three arcs A₁, A₂, A₃ on C
  let A₁ : Set V := {x | ∃ (t : ℕ) (ht : t < C.length), i₀ ≤ t ∧ t < i₁ ∧ C[t]'ht = x}
  let A₂ : Set V := {x | ∃ (t : ℕ) (ht : t < C.length), i₁ ≤ t ∧ t < i₂ ∧ C[t]'ht = x}
  let A₃ : Set V := {x | ∃ (t : ℕ) (ht : t < C.length), (i₂ ≤ t ∨ t < i₀) ∧ C[t]'ht = x}
  let B : Fin 4 → Set V := fun w =>
    match w with
    | ⟨0, _⟩ => H
    | ⟨1, _⟩ => A₁
    | ⟨2, _⟩ => A₂
    | ⟨3, _⟩ => A₃
  have hidx_inj : ∀ {t₁ t₂ : ℕ} (h₁ : t₁ < C.length) (h₂ : t₂ < C.length),
      C[t₁]'h₁ = C[t₂]'h₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hEq
    have hfin : (⟨t₁, h₁⟩ : Fin C.length) = ⟨t₂, h₂⟩ :=
      List.nodup_iff_injective_getElem.mp hCnodup hEq
    exact congrArg Fin.val hfin
  have hA₁_sub : A₁ ⊆ Cset := by rintro x ⟨t, ht, _, _, rfl⟩; exact List.getElem_mem ht
  have hA₂_sub : A₂ ⊆ Cset := by rintro x ⟨t, ht, _, _, rfl⟩; exact List.getElem_mem ht
  have hA₃_sub : A₃ ⊆ Cset := by rintro x ⟨t, ht, _, rfl⟩; exact List.getElem_mem ht
  have hH_disj : ∀ A : Set V, A ⊆ Cset → Disjoint H A := by
    intro A hA
    rw [Set.disjoint_left]
    intro x hxH hxA
    exact hxH.1 (hA hxA)
  -- Connectedness of A₁, A₂, A₃
  have hA₁_conn : (G.induce A₁).Connected := by
    have hmem0 : C[i₀]'(by omega) ∈ A₁ := ⟨i₀, by omega, le_rfl, hi₀₁, rfl⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨C[i₀]'(by omega), hmem0⟩⟩⟩
    have hreach : ∀ x : A₁, (G.induce A₁).Reachable ⟨C[i₀]'(by omega), hmem0⟩ x := by
      rintro ⟨x, t, ht, htlo, hthi, rfl⟩
      exact cycle_interval_reachable hCpos hCadj (A := A₁) (lo := i₀) (hi := i₁ - 1) (by omega)
        (fun s hs1 hs2 => ⟨s, by omega, hs1, by omega, rfl⟩) t htlo (by omega)
    intro x y
    exact (hreach x).symm.trans (hreach y)
  have hA₂_conn : (G.induce A₂).Connected := by
    have hmem1 : C[i₁]'(by omega) ∈ A₂ := ⟨i₁, by omega, le_rfl, hi₁₂, rfl⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨C[i₁]'(by omega), hmem1⟩⟩⟩
    have hreach : ∀ x : A₂, (G.induce A₂).Reachable ⟨C[i₁]'(by omega), hmem1⟩ x := by
      rintro ⟨x, t, ht, htlo, hthi, rfl⟩
      exact cycle_interval_reachable hCpos hCadj (A := A₂) (lo := i₁) (hi := i₂ - 1) (by omega)
        (fun s hs1 hs2 => ⟨s, by omega, hs1, by omega, rfl⟩) t htlo (by omega)
    intro x y
    exact (hreach x).symm.trans (hreach y)
  have hA₃_conn : (G.induce A₃).Connected := by
    have hmem2 : C[i₂]'(by omega) ∈ A₃ := ⟨i₂, by omega, Or.inl le_rfl, rfl⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨C[i₂]'(by omega), hmem2⟩⟩⟩
    have hreach_hi : ∀ (t : ℕ) (ht : t < C.length) (hge : i₂ ≤ t),
        (G.induce A₃).Reachable ⟨C[i₂]'(by omega), hmem2⟩ ⟨C[t]'ht, ⟨t, ht, Or.inl hge, rfl⟩⟩ := by
      intro t ht hge
      exact cycle_interval_reachable hCpos hCadj (A := A₃) (lo := i₂) (hi := C.length - 1) (by omega)
        (fun s hs1 _ => ⟨s, by omega, Or.inl hs1, rfl⟩) t hge (by omega)
    have hreach : ∀ x : A₃, (G.induce A₃).Reachable ⟨C[i₂]'(by omega), hmem2⟩ x := by
      rintro ⟨x, t, ht, hge | hlt, rfl⟩
      · exact hreach_hi t ht hge
      · have h2_last : (G.induce A₃).Reachable ⟨C[i₂]'(by omega), hmem2⟩
            ⟨C[C.length - 1]'(by omega), ⟨C.length - 1, by omega, Or.inl (by omega), rfl⟩⟩ :=
          hreach_hi (C.length - 1) (by omega) (by omega)
        have hmem_zero : C[0]'hCpos ∈ A₃ := ⟨0, hCpos, Or.inr (by omega), rfl⟩
        have hwrap : G.Adj (C[C.length - 1]'(by omega)) (C[0]'hCpos) := by
          have h := hCadj (C.length - 1) (by omega)
          have hmod : (C.length - 1 + 1) % C.length = 0 := by
            have : C.length - 1 + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          simpa only [hmod] using h
        have hlast_0 : (G.induce A₃).Reachable
            ⟨C[C.length - 1]'(by omega), ⟨C.length - 1, by omega, Or.inl (by omega), rfl⟩⟩
            ⟨C[0]'hCpos, hmem_zero⟩ :=
          SimpleGraph.Adj.reachable (show (G.induce A₃).Adj _ _ from hwrap)
        have h0_t : (G.induce A₃).Reachable ⟨C[0]'hCpos, hmem_zero⟩
            ⟨C[t]'ht, ⟨t, ht, Or.inr hlt, rfl⟩⟩ :=
          cycle_interval_reachable hCpos hCadj (A := A₃) (lo := 0) (hi := i₀ - 1) (by omega)
            (fun s _ hs2 => ⟨s, by omega, Or.inr (by omega), rfl⟩) t (Nat.zero_le t) (by omega)
        exact (h2_last.trans hlast_0).trans h0_t
    intro x y
    exact (hreach x).symm.trans (hreach y)
  -- Helper for edges between branch sets
  have hAdj01 : ∃ x ∈ H, ∃ y ∈ A₁, G.Adj x y := by
    obtain ⟨u, huH, hadj⟩ := (Finset.mem_filter.mp hi₀S).2
    exact ⟨u, huH, C[i₀]'(by omega), ⟨i₀, by omega, le_rfl, hi₀₁, rfl⟩, hadj⟩
  have hAdj02 : ∃ x ∈ H, ∃ y ∈ A₂, G.Adj x y := by
    obtain ⟨u, huH, hadj⟩ := (Finset.mem_filter.mp hi₁S).2
    exact ⟨u, huH, C[i₁]'(by omega), ⟨i₁, by omega, le_rfl, hi₁₂, rfl⟩, hadj⟩
  have hAdj03 : ∃ x ∈ H, ∃ y ∈ A₃, G.Adj x y := by
    obtain ⟨u, huH, hadj⟩ := (Finset.mem_filter.mp hi₂S).2
    exact ⟨u, huH, C[i₂]'(by omega), ⟨i₂, by omega, Or.inl le_rfl, rfl⟩, hadj⟩
  have hAdj12 : ∃ x ∈ A₁, ∃ y ∈ A₂, G.Adj x y := by
    have h := hCadj (i₁ - 1) (by omega)
    have hmod : (i₁ - 1 + 1) % C.length = i₁ := by
      have : i₁ - 1 + 1 = i₁ := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hadj : G.Adj (C[i₁ - 1]'(by omega)) (C[i₁]'(by omega)) := by simpa only [hmod] using h
    exact ⟨C[i₁ - 1]'(by omega), ⟨i₁ - 1, by omega, by omega, by omega, rfl⟩,
      C[i₁]'(by omega), ⟨i₁, by omega, le_rfl, hi₁₂, rfl⟩, hadj⟩
  have hAdj23 : ∃ x ∈ A₂, ∃ y ∈ A₃, G.Adj x y := by
    have h := hCadj (i₂ - 1) (by omega)
    have hmod : (i₂ - 1 + 1) % C.length = i₂ := by
      have : i₂ - 1 + 1 = i₂ := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hadj : G.Adj (C[i₂ - 1]'(by omega)) (C[i₂]'(by omega)) := by simpa only [hmod] using h
    exact ⟨C[i₂ - 1]'(by omega), ⟨i₂ - 1, by omega, by omega, by omega, rfl⟩,
      C[i₂]'(by omega), ⟨i₂, by omega, Or.inl le_rfl, rfl⟩, hadj⟩
  have hAdj31 : ∃ x ∈ A₃, ∃ y ∈ A₁, G.Adj x y := by
    by_cases hi₀0 : i₀ = 0
    · have h := hCadj (C.length - 1) (by omega)
      have hmod : (C.length - 1 + 1) % C.length = i₀ := by
        rw [hi₀0]
        have : C.length - 1 + 1 = C.length := by omega
        rw [this, Nat.mod_self]
      have hadj : G.Adj (C[C.length - 1]'(by omega)) (C[i₀]'(by omega)) := by
        simpa only [hmod] using h
      exact ⟨C[C.length - 1]'(by omega), ⟨C.length - 1, by omega, Or.inl (by omega), rfl⟩,
        C[i₀]'(by omega), ⟨i₀, by omega, le_rfl, hi₀₁, rfl⟩, hadj⟩
    · have h := hCadj (i₀ - 1) (by omega)
      have hmod : (i₀ - 1 + 1) % C.length = i₀ := by
        have : i₀ - 1 + 1 = i₀ := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hadj : G.Adj (C[i₀ - 1]'(by omega)) (C[i₀]'(by omega)) := by simpa only [hmod] using h
      exact ⟨C[i₀ - 1]'(by omega), ⟨i₀ - 1, by omega, Or.inr (by omega), rfl⟩,
        C[i₀]'(by omega), ⟨i₀, by omega, le_rfl, hi₀₁, rfl⟩, hadj⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro w
    fin_cases w
    · exact ⟨v₀, hv₀, SimpleGraph.Reachable.refl _⟩
    · exact ⟨C[i₀]'(by omega), i₀, by omega, le_rfl, hi₀₁, rfl⟩
    · exact ⟨C[i₁]'(by omega), i₁, by omega, le_rfl, hi₁₂, rfl⟩
    · exact ⟨C[i₂]'(by omega), i₂, by omega, Or.inl le_rfl, rfl⟩
  · intro w w' hne
    fin_cases w <;> fin_cases w'
    · exact absurd rfl hne
    · exact hH_disj A₁ hA₁_sub
    · exact hH_disj A₂ hA₂_sub
    · exact hH_disj A₃ hA₃_sub
    · exact (hH_disj A₁ hA₁_sub).symm
    · exact absurd rfl hne
    · rw [Set.disjoint_left]
      rintro x ⟨t₁, ht₁, _, hlt₁, rfl⟩ ⟨t₂, ht₂, hge₂, _, hEq⟩
      have := hidx_inj ht₁ ht₂ hEq.symm; omega
    · rw [Set.disjoint_left]
      rintro x ⟨t₁, ht₁, hge₁, hlt₁, rfl⟩ ⟨t₂, ht₂, h2, hEq⟩
      have := hidx_inj ht₁ ht₂ hEq.symm; omega
    · exact (hH_disj A₂ hA₂_sub).symm
    · rw [Set.disjoint_left]
      rintro x ⟨t₁, ht₁, hge₁, _, rfl⟩ ⟨t₂, ht₂, _, hlt₂, hEq⟩
      have := hidx_inj ht₁ ht₂ hEq.symm; omega
    · exact absurd rfl hne
    · rw [Set.disjoint_left]
      rintro x ⟨t₁, ht₁, hge₁, hlt₁, rfl⟩ ⟨t₂, ht₂, h2, hEq⟩
      have := hidx_inj ht₁ ht₂ hEq.symm; omega
    · exact (hH_disj A₃ hA₃_sub).symm
    · rw [Set.disjoint_left]
      rintro x ⟨t₁, ht₁, h1, rfl⟩ ⟨t₂, ht₂, hge₂, hlt₂, hEq⟩
      have := hidx_inj ht₁ ht₂ hEq.symm; omega
    · rw [Set.disjoint_left]
      rintro x ⟨t₁, ht₁, h1, rfl⟩ ⟨t₂, ht₂, hge₂, hlt₂, hEq⟩
      have := hidx_inj ht₁ ht₂ hEq.symm; omega
    · exact absurd rfl hne
  · intro w
    fin_cases w
    · exact component_connected hv₀
    · exact hA₁_conn
    · exact hA₂_conn
    · exact hA₃_conn
  · intro w w' hadj
    have hne : w ≠ w' := hadj
    fin_cases w <;> fin_cases w'
    · exact absurd rfl hne
    · exact hAdj01
    · exact hAdj02
    · exact hAdj03
    · rcases hAdj01 with ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, h.symm⟩
    · exact absurd rfl hne
    · exact hAdj12
    · rcases hAdj31 with ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, h.symm⟩
    · rcases hAdj02 with ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, h.symm⟩
    · rcases hAdj12 with ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, h.symm⟩
    · exact absurd rfl hne
    · exact hAdj23
    · rcases hAdj03 with ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, h.symm⟩
    · exact hAdj31
    · rcases hAdj23 with ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, h.symm⟩
    · exact absurd rfl hne

end OMA.P_opg_high_connectivity_no_k_n_R1_H1_R2_H1

theorem OMA.solution : OMA.R_opg_high_connectivity_no_k_n_R1_H1_R2.H1 :=
  OMA.P_opg_high_connectivity_no_k_n_R1_H1_R2_H1.k4_minor_of_four_connected
