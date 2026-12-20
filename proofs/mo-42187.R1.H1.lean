import OMAReductions.R_mo_42187_R1
import Mathlib

/-!
# A competitor for every nonplanar edge-minimal prism-free 3-connected graph

We prove step H1 of reduction R1 of MathOverflow 42187.

* A unit-capacity flow on split vertices gives three disjoint paths between
  two disjoint cycles. Contracting their connecting paths and the intervening
  arcs gives a prism minor. Hence there are no two disjoint cycles.
* Enlarge connected minor branch sets until they cover the graph. For a
  clique of order five, each pair has a unique joining edge, since the three
  unused branches contain a cycle. Splitting any branch then gives two
  disjoint triangles. The singleton case contradicts edge-minimality.
* In a K₃,₃ model, the complementary square gives the same uniqueness.
  A split separating the three joining edges in a 1+2 pattern contradicts
  either 3-connectivity or the exclusion of disjoint cycles. The nine edges
  therefore form a K₃,₃ subgraph. A maximal complete bipartite extension
  spans the graph, and minimality leaves exactly K₃,ₖ with k = n − 3.
* An explicit tree encoding gives at least k² · 3^(k−1) spanning trees.
  Rooted parent functions bound the count for a triangular prism at n = 6
  and wheels at all larger orders. Excluding a few short directed cycles
  suffices for the small cases. The respective upper bounds at n = 6, 7, 8
  are 77, 377 and 1944. For n ≥ 9 the full 3^(n−1) bound suffices.
-/

namespace OMA.P_mo_42187_R1_H1

open OMA.S_mo_42187 OMA.R_mo_42187_R1 SimpleGraph Finset

section BasicHelpers

variable {n : ℕ}

/-- Convert a simple `G`-walk into a nodup list of vertices with adjacent consecutive entries. -/
private lemma exists_simple_list_path {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    (hconn : (G.induce S).Connected) {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ L : List (Fin n), L.Nodup ∧ L ≠ [] ∧ L.head? = some a ∧ L.getLast? = some b ∧
      (∀ x ∈ L, x ∈ S) ∧ L.IsChain G.Adj := by
  classical
  obtain ⟨w⟩ := hconn ⟨a, ha⟩ ⟨b, hb⟩
  let p := w.toPath
  refine ⟨p.1.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact p.2.support_nodup.map Subtype.val_injective
  · intro h; exact p.1.support_ne_nil (List.map_eq_nil_iff.mp h)
  · rw [List.head?_map, List.head?_eq_some_head p.1.support_ne_nil]
    simp [SimpleGraph.Walk.head_support]
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast p.1.support_ne_nil]
    simp [SimpleGraph.Walk.getLast_support]
  · intro x hx
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.2
  · exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) p.1.isChain_adj_support

/-- A simple cycle of length at least `3` in `G`. -/
private structure SimpleCycle (G : SimpleGraph (Fin n)) where
  len : ℕ
  hlen : 3 ≤ len
  verts : Fin len → Fin n
  inj : Function.Injective verts
  adj : ∀ i : Fin len, G.Adj (verts i) (verts ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩)

private def SimpleCycle.vset {G : SimpleGraph (Fin n)} (C : SimpleCycle G) : Finset (Fin n) :=
  Finset.univ.image C.verts

private lemma SimpleCycle.card_vset {G : SimpleGraph (Fin n)} (C : SimpleCycle G) :
    C.vset.card = C.len := by
  classical
  rw [SimpleCycle.vset, Finset.card_image_of_injective _ C.inj, Finset.card_univ, Fintype.card_fin]

/-- Build a `SimpleCycle G` from a nodup list of length `≥ 3` whose consecutive elements
(wrapping around from last to head) are adjacent in `G`. -/
private lemma simpleCycle_of_list {G : SimpleGraph (Fin n)} (L : List (Fin n))
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) (hch : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (by intro h; simp [h] at hlen)) (L.head (by intro h; simp [h] at hlen))) :
    ∃ C : SimpleCycle G, ∀ x, x ∈ C.vset ↔ x ∈ L := by
  classical
  have hne : L ≠ [] := by intro h; simp [h] at hlen
  refine ⟨⟨L.length, hlen, fun i => L[i.val], ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i
    by_cases hlast : i.val + 1 < L.length
    · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      exact List.isChain_iff_getElem.mp hch i.val hlast
    · have hi : i.val = L.length - 1 := by omega
      have hmod : (i.val + 1) % L.length = 0 := by
        rw [hi, Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod]
      have h1 : L[i.val] = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        congr 1
      have h2 : L[0]'(by omega) = L.head hne := (List.head_eq_getElem_zero hne).symm
      rw [h1, h2]
      exact hwrap
  · intro x
    simp only [SimpleCycle.vset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem i.isLt
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, hi⟩, rfl⟩

/-- Concatenate two simple lists `L₁, L₂` when the last of `L₁` is adjacent to the head of `L₂`. -/
private lemma isChain_append_of_adj {G : SimpleGraph (Fin n)} {L₁ L₂ : List (Fin n)}
    (h₁ : L₁.IsChain G.Adj) (h₂ : L₂.IsChain G.Adj)
    (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ [])
    (hadj : G.Adj (L₁.getLast hne₁) (L₂.head hne₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨h₁, h₂, ?_⟩
  intro x hx y hy
  have hx' : L₁.getLast? = some x := Option.mem_def.mp hx
  have hy' : L₂.head? = some y := Option.mem_def.mp hy
  rw [List.getLast?_eq_some_getLast hne₁, Option.some.injEq] at hx'
  rw [List.head?_eq_some_head hne₂, Option.some.injEq] at hy'
  subst hx' hy'
  exact hadj

/-- Three pairwise disjoint connected sets with cyclic edges between them contain a `SimpleCycle`. -/
private lemma cycle_of_three_sets {G : SimpleGraph (Fin n)} {X Y Z : Set (Fin n)}
    (hXY : Disjoint X Y) (hYZ : Disjoint Y Z) (hZX : Disjoint Z X)
    (hcX : (G.induce X).Connected) (hcY : (G.induce Y).Connected) (hcZ : (G.induce Z).Connected)
    {x₁ x₂ y₁ y₂ z₁ z₂ : Fin n}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z)
    (eXY : G.Adj x₁ y₁) (eYZ : G.Adj y₂ z₁) (eZX : G.Adj z₂ x₂) :
    ∃ C : SimpleCycle G, (C.vset : Set (Fin n)) ⊆ X ∪ Y ∪ Z := by
  obtain ⟨LX, hndX, hneX, hhX, hlX, hmX, hchX⟩ := exists_simple_list_path hcX hx₂ hx₁
  obtain ⟨LY, hndY, hneY, hhY, hlY, hmY, hchY⟩ := exists_simple_list_path hcY hy₁ hy₂
  obtain ⟨LZ, hndZ, hneZ, hhZ, hlZ, hmZ, hchZ⟩ := exists_simple_list_path hcZ hz₁ hz₂
  have hdXY : List.Disjoint LX LY := fun u hu₁ hu₂ =>
    Set.disjoint_left.mp hXY (hmX u hu₁) (hmY u hu₂)
  have hdYZ : List.Disjoint LY LZ := fun u hu₁ hu₂ =>
    Set.disjoint_left.mp hYZ (hmY u hu₁) (hmZ u hu₂)
  have hdXZ : List.Disjoint LX LZ := fun u hu₁ hu₂ =>
    Set.disjoint_right.mp hZX (hmX u hu₁) (hmZ u hu₂)
  have hndXY : (LX ++ LY).Nodup :=
    List.nodup_append.mpr ⟨hndX, hndY, fun u hu₁ v hv₂ h => hdXY hu₁ (h ▸ hv₂)⟩
  have hnd : ((LX ++ LY) ++ LZ).Nodup :=
    List.nodup_append.mpr ⟨hndXY, hndZ, fun u hu₁ v hv₂ h => by
      rcases List.mem_append.mp hu₁ with h1 | h2
      · exact hdXZ h1 (h ▸ hv₂)
      · exact hdYZ h2 (h ▸ hv₂)⟩
  have hlen : 3 ≤ ((LX ++ LY) ++ LZ).length := by
    have h1 : 1 ≤ LX.length := List.length_pos_iff.mpr hneX
    have h2 : 1 ≤ LY.length := List.length_pos_iff.mpr hneY
    have h3 : 1 ≤ LZ.length := List.length_pos_iff.mpr hneZ
    simp only [List.length_append]
    omega
  have hlX' : LX.getLast hneX = x₁ := by
    rw [List.getLast?_eq_some_getLast hneX] at hlX; exact Option.some.inj hlX
  have hhY' : LY.head hneY = y₁ := by
    rw [List.head?_eq_some_head hneY] at hhY; exact Option.some.inj hhY
  have hlY' : LY.getLast hneY = y₂ := by
    rw [List.getLast?_eq_some_getLast hneY] at hlY; exact Option.some.inj hlY
  have hhZ' : LZ.head hneZ = z₁ := by
    rw [List.head?_eq_some_head hneZ] at hhZ; exact Option.some.inj hhZ
  have hlZ' : LZ.getLast hneZ = z₂ := by
    rw [List.getLast?_eq_some_getLast hneZ] at hlZ; exact Option.some.inj hlZ
  have hhX' : LX.head hneX = x₂ := by
    rw [List.head?_eq_some_head hneX] at hhX; exact Option.some.inj hhX
  have hchXY : (LX ++ LY).IsChain G.Adj :=
    isChain_append_of_adj hchX hchY hneX hneY (by rw [hlX', hhY']; exact eXY)
  have hneXY : LX ++ LY ≠ [] := List.append_ne_nil_of_left_ne_nil hneX _
  have hch : ((LX ++ LY) ++ LZ).IsChain G.Adj := by
    refine isChain_append_of_adj hchXY hchZ hneXY hneZ ?_
    rw [List.getLast_append_of_ne_nil _ hneY, hlY', hhZ']
    exact eYZ
  have hwrap : G.Adj (((LX ++ LY) ++ LZ).getLast (by intro h; simp [h] at hlen))
      (((LX ++ LY) ++ LZ).head (by intro h; simp [h] at hlen)) := by
    rw [List.getLast_append_of_ne_nil _ hneZ, List.head_append_of_ne_nil hneXY,
      List.head_append_of_ne_nil hneX, hlZ', hhX']
    exact eZX
  obtain ⟨C, hC⟩ := simpleCycle_of_list ((LX ++ LY) ++ LZ) hnd hlen hch hwrap
  refine ⟨C, fun u hu => ?_⟩
  rw [Finset.mem_coe, hC] at hu
  rcases List.mem_append.mp hu with h | h
  · rcases List.mem_append.mp h with h1 | h2
    · exact Or.inl (Or.inl (hmX u h1))
    · exact Or.inl (Or.inr (hmY u h2))
  · exact Or.inr (hmZ u h)

/-- Four pairwise disjoint connected sets with cyclic edges between them contain a `SimpleCycle`. -/
private lemma cycle_of_four_sets {G : SimpleGraph (Fin n)} {W X Y Z : Set (Fin n)}
    (_hWX : Disjoint W X) (hWY : Disjoint W Y) (hWZ : Disjoint W Z)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hcW : (G.induce W).Connected) (hcX : (G.induce X).Connected)
    (hcY : (G.induce Y).Connected) (hcZ : (G.induce Z).Connected)
    {w₁ w₂ x₁ x₂ y₁ y₂ z₁ z₂ : Fin n}
    (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z)
    (eWX : G.Adj w₁ x₁) (eXY : G.Adj x₂ y₁) (eYZ : G.Adj y₂ z₁) (eZW : G.Adj z₂ w₂) :
    ∃ C : SimpleCycle G, (C.vset : Set (Fin n)) ⊆ W ∪ X ∪ Y ∪ Z := by
  have hcWX : (G.induce (W ∪ X)).Connected := by
    have : Nonempty ↥(W ∪ X) := ⟨⟨w₁, Or.inl hw₁⟩⟩
    let incW : G.induce W →g G.induce (W ∪ X) := ⟨fun u => ⟨u.1, Or.inl u.2⟩, fun h => h⟩
    let incX : G.induce X →g G.induce (W ∪ X) := ⟨fun u => ⟨u.1, Or.inr u.2⟩, fun h => h⟩
    refine ⟨fun a b => ?_⟩
    have reach_to : ∀ u : ↥(W ∪ X), (G.induce (W ∪ X)).Reachable u ⟨w₁, Or.inl hw₁⟩ := by
      intro u
      rcases u.2 with hu | hu
      · obtain ⟨p⟩ := hcW ⟨u.1, hu⟩ ⟨w₁, hw₁⟩
        exact ⟨p.map incW⟩
      · obtain ⟨p⟩ := hcX ⟨u.1, hu⟩ ⟨x₁, hx₁⟩
        have h1 : (G.induce (W ∪ X)).Reachable u ⟨x₁, Or.inr hx₁⟩ := ⟨p.map incX⟩
        have h2 : (G.induce (W ∪ X)).Adj ⟨x₁, Or.inr hx₁⟩ ⟨w₁, Or.inl hw₁⟩ := eWX.symm
        exact h1.trans h2.reachable
    exact (reach_to a).trans (reach_to b).symm
  obtain ⟨C, hC⟩ := cycle_of_three_sets
    (Disjoint.union_left hWY hXY) hYZ (Disjoint.union_right hWZ.symm hXZ.symm)
    hcWX hcY hcZ (Or.inr hx₂) (Or.inl hw₂) hy₁ hy₂ hz₁ hz₂ eXY eYZ eZW
  exact ⟨C, hC⟩

/-- Two disjoint connected sets joined by two distinct edges contain a `SimpleCycle`. -/
private lemma cycle_of_two_edges_between_sets {G : SimpleGraph (Fin n)} {X Y : Set (Fin n)}
    (hXY : Disjoint X Y) (hcX : (G.induce X).Connected) (hcY : (G.induce Y).Connected)
    {x₁ x₂ y₁ y₂ : Fin n} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (e₁ : G.Adj x₁ y₁) (e₂ : G.Adj x₂ y₂) (hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂) :
    ∃ C : SimpleCycle G, (C.vset : Set (Fin n)) ⊆ X ∪ Y := by
  obtain ⟨LX, hndX, hneX, hhX, hlX, hmX, hchX⟩ := exists_simple_list_path hcX hx₂ hx₁
  obtain ⟨LY, hndY, hneY, hhY, hlY, hmY, hchY⟩ := exists_simple_list_path hcY hy₁ hy₂
  have hdXY : List.Disjoint LX LY := fun u hu₁ hu₂ =>
    Set.disjoint_left.mp hXY (hmX u hu₁) (hmY u hu₂)
  have hnd : (LX ++ LY).Nodup :=
    List.nodup_append.mpr ⟨hndX, hndY, fun u hu₁ v hv₂ h => hdXY hu₁ (h ▸ hv₂)⟩
  have hlX' : LX.getLast hneX = x₁ := by
    rw [List.getLast?_eq_some_getLast hneX] at hlX; exact Option.some.inj hlX
  have hhX' : LX.head hneX = x₂ := by
    rw [List.head?_eq_some_head hneX] at hhX; exact Option.some.inj hhX
  have hlY' : LY.getLast hneY = y₂ := by
    rw [List.getLast?_eq_some_getLast hneY] at hlY; exact Option.some.inj hlY
  have hhY' : LY.head hneY = y₁ := by
    rw [List.head?_eq_some_head hneY] at hhY; exact Option.some.inj hhY
  have hlen : 3 ≤ (LX ++ LY).length := by
    have h1 : 1 ≤ LX.length := List.length_pos_iff.mpr hneX
    have h2 : 1 ≤ LY.length := List.length_pos_iff.mpr hneY
    rw [List.length_append]
    rcases hne with hneX' | hneY'
    · have : 2 ≤ LX.length := by
        by_contra! hlt
        have hlen1 : LX.length = 1 := by omega
        rcases List.length_eq_one_iff.mp hlen1 with ⟨v, rfl⟩
        simp at hhX' hlX'
        exact hneX' (hlX'.symm.trans hhX')
      omega
    · have : 2 ≤ LY.length := by
        by_contra! hlt
        have hlen1 : LY.length = 1 := by omega
        rcases List.length_eq_one_iff.mp hlen1 with ⟨v, rfl⟩
        simp at hhY' hlY'
        exact hneY' (hhY'.symm.trans hlY')
      omega
  have hch : (LX ++ LY).IsChain G.Adj :=
    isChain_append_of_adj hchX hchY hneX hneY (by rw [hlX', hhY']; exact e₁)
  have hwrap : G.Adj ((LX ++ LY).getLast (by intro h; simp [h] at hlen))
      ((LX ++ LY).head (by intro h; simp [h] at hlen)) := by
    rw [List.getLast_append_of_ne_nil _ hneY, List.head_append_of_ne_nil hneX, hlY', hhX']
    exact e₂.symm
  obtain ⟨C, hC⟩ := simpleCycle_of_list (LX ++ LY) hnd hlen hch hwrap
  refine ⟨C, fun u hu => ?_⟩
  rw [Finset.mem_coe, hC] at hu
  rcases List.mem_append.mp hu with h | h
  · exact Or.inl (hmX u h)
  · exact Or.inr (hmY u h)

end BasicHelpers

section MengerThree

variable {n : ℕ}

/-- Split-graph vertex: `(v, false)` is `v_in`, `(v, true)` is `v_out`. -/
private abbrev SplitV (n : ℕ) := Fin n × Bool

/-- Directed edge relation of the split graph for `G`. -/
private def splitEdge (G : SimpleGraph (Fin n)) (x y : SplitV n) : Prop :=
  (x.1 = y.1 ∧ x.2 = false ∧ y.2 = true) ∨ (x.2 = true ∧ y.2 = false ∧ G.Adj x.1 y.1)

/-- A valid 0/1-flow of value `m` from `S × {false}` to `T × {true}` in the split graph. -/
private structure SplitFlow (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) where
  f : SplitV n → SplitV n → Prop
  sub : ∀ x y, f x y → splitEdge G x y
  out_le : ∀ x y₁ y₂, f x y₁ → f x y₂ → y₁ = y₂
  in_le : ∀ x₁ x₂ y, f x₁ y → f x₂ y → x₁ = x₂
  bal : ∀ x, x.1 ∉ S ∨ x.2 = true → x.1 ∉ T ∨ x.2 = false →
    ((∃ y, f x y) ↔ (∃ y, f y x))
  src_in : ∀ s ∈ S, ¬ ∃ y, f y (s, false)
  snk_out : ∀ t ∈ T, ¬ ∃ y, f (t, true) y

private noncomputable def SplitFlow.val {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (fl : SplitFlow G S T) : ℕ := by
  classical
  exact (S.filter fun s => ∃ y, fl.f (s, false) y).card

/-- Zero flow has value 0. -/
private def zeroSplitFlow (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) : SplitFlow G S T where
  f := fun _ _ => False
  sub := fun _ _ h => h.elim
  out_le := fun _ _ _ h => h.elim
  in_le := fun _ _ _ h => h.elim
  bal := fun _ _ _ => ⟨fun ⟨_, h⟩ => h.elim, fun ⟨_, h⟩ => h.elim⟩
  src_in := fun _ _ ⟨_, h⟩ => h
  snk_out := fun _ _ ⟨_, h⟩ => h

private lemma zeroSplitFlow_val (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (zeroSplitFlow G S T).val = 0 := by
  classical
  simp [SplitFlow.val, zeroSplitFlow]

/-- Residual digraph of a split flow `fl`. -/
private def resEdge {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (fl : SplitFlow G S T) (x y : SplitV n) : Prop :=
  (splitEdge G x y ∧ ¬ fl.f x y) ∨ fl.f y x

private lemma not_splitEdge_symm {G : SimpleGraph (Fin n)} {x y : SplitV n}
    (h1 : splitEdge G x y) (h2 : splitEdge G y x) : False := by
  rcases h1 with ⟨heq, hx, hy⟩ | ⟨hx, hy, hadj⟩
  · rcases h2 with ⟨_, hy', _⟩ | ⟨hy', hx', hadj⟩
    · simp [hy] at hy'
    · exact hadj.ne heq.symm
  · rcases h2 with ⟨heq, _, _⟩ | ⟨hy', _, _⟩
    · exact hadj.ne heq.symm
    · simp [hy] at hy'

open Classical in
/-- Flow conservation over any finset `A` of split vertices: out-boundary minus in-boundary equals
saturated sources in `A` minus saturated sinks in `A`. -/
private lemma flow_cut_balance {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (fl : SplitFlow G S T) (A : Finset (SplitV n)) :
    ((Finset.univ.filter fun p : SplitV n × SplitV n => p.1 ∈ A ∧ p.2 ∉ A ∧ fl.f p.1 p.2).card : ℤ) -
    ((Finset.univ.filter fun p : SplitV n × SplitV n => p.1 ∉ A ∧ p.2 ∈ A ∧ fl.f p.1 p.2).card : ℤ) =
    ((S.filter fun s => (s, false) ∈ A ∧ ∃ y, fl.f (s, false) y).card : ℤ) -
    ((T.filter fun t => (t, true) ∈ A ∧ ∃ y, fl.f y (t, true)).card : ℤ) := by
  let ind (P : Prop) : ℤ := if P then 1 else 0
  have hsum_out : ∑ x ∈ A, ∑ y : SplitV n, ind (fl.f x y) =
      ∑ x ∈ A, ind (∃ y, fl.f x y) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : ∃ y, fl.f x y
    · obtain ⟨y₀, hy₀⟩ := h
      rw [show ind (∃ y, fl.f x y) = 1 from if_pos ⟨y₀, hy₀⟩]
      rw [Finset.sum_eq_single y₀]
      · exact if_pos hy₀
      · intro y _ hyne
        have : ¬ fl.f x y := fun h' => hyne (fl.out_le x y y₀ h' hy₀)
        exact if_neg this
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · rw [show ind (∃ y, fl.f x y) = 0 from if_neg h]
      apply Finset.sum_eq_zero
      intro y _
      have : ¬ fl.f x y := fun hy => h ⟨y, hy⟩
      exact if_neg this
  have hsum_in : ∑ y ∈ A, ∑ x : SplitV n, ind (fl.f x y) =
      ∑ y ∈ A, ind (∃ x, fl.f x y) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : ∃ x, fl.f x y
    · obtain ⟨x₀, hx₀⟩ := h
      rw [show ind (∃ x, fl.f x y) = 1 from if_pos ⟨x₀, hx₀⟩]
      rw [Finset.sum_eq_single x₀]
      · exact if_pos hx₀
      · intro x _ hxne
        have : ¬ fl.f x y := fun h' => hxne (fl.in_le x x₀ y h' hx₀)
        exact if_neg this
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · rw [show ind (∃ x, fl.f x y) = 0 from if_neg h]
      apply Finset.sum_eq_zero
      intro x _
      have : ¬ fl.f x y := fun hx => h ⟨x, hx⟩
      exact if_neg this
  have hsplit_out : ∑ x ∈ A, ∑ y : SplitV n, ind (fl.f x y) =
      ((Finset.univ.filter fun p : SplitV n × SplitV n => p.1 ∈ A ∧ p.2 ∈ A ∧ fl.f p.1 p.2).card : ℤ) +
      ((Finset.univ.filter fun p : SplitV n × SplitV n => p.1 ∈ A ∧ p.2 ∉ A ∧ fl.f p.1 p.2).card : ℤ) := by
    have h1 : ∑ x ∈ A, ∑ y : SplitV n, ind (fl.f x y) =
        ∑ p : SplitV n × SplitV n, if p.1 ∈ A ∧ fl.f p.1 p.2 then (1 : ℤ) else 0 := by
      rw [Fintype.sum_prod_type]
      have hf : (Finset.univ : Finset (SplitV n)).filter (fun x => x ∈ A) = A := by ext x; simp
      rw [← hf, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ A
      · simp only [if_pos hx]
        apply Finset.sum_congr rfl; intro y _; simp [ind, hx]
      · simp only [if_neg hx]
        symm; apply Finset.sum_eq_zero; intro y _; simp [hx]
    rw [h1]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> by_cases h3 : fl.f p.1 p.2 <;> simp [h1, h2, h3]
  have hsplit_in : ∑ y ∈ A, ∑ x : SplitV n, ind (fl.f x y) =
      ((Finset.univ.filter fun p : SplitV n × SplitV n => p.1 ∈ A ∧ p.2 ∈ A ∧ fl.f p.1 p.2).card : ℤ) +
      ((Finset.univ.filter fun p : SplitV n × SplitV n => p.1 ∉ A ∧ p.2 ∈ A ∧ fl.f p.1 p.2).card : ℤ) := by
    have h1 : ∑ y ∈ A, ∑ x : SplitV n, ind (fl.f x y) =
        ∑ p : SplitV n × SplitV n, if p.2 ∈ A ∧ fl.f p.1 p.2 then (1 : ℤ) else 0 := by
      rw [Fintype.sum_prod_type_right]
      have hf : (Finset.univ : Finset (SplitV n)).filter (fun y => y ∈ A) = A := by ext y; simp
      rw [← hf, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ A
      · simp only [if_pos hy]
        apply Finset.sum_congr rfl; intro x _; simp [ind, hy]
      · simp only [if_neg hy]
        symm; apply Finset.sum_eq_zero; intro x _; simp [hy]
    rw [h1]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> by_cases h3 : fl.f p.1 p.2 <;> simp [h1, h2, h3]
  have hdiff : ∑ x ∈ A, (ind (∃ y, fl.f x y) - ind (∃ y, fl.f y x)) =
      ((S.filter fun s => (s, false) ∈ A ∧ ∃ y, fl.f (s, false) y).card : ℤ) -
      ((T.filter fun t => (t, true) ∈ A ∧ ∃ y, fl.f y (t, true)).card : ℤ) := by
    have hfA : (Finset.univ : Finset (SplitV n)).filter (fun x => x ∈ A) = A := by ext x; simp
    have hS : ((S.filter fun s => (s, false) ∈ A ∧ ∃ y, fl.f (s, false) y).card : ℤ) =
        ∑ x ∈ A, ind (x.2 = false ∧ x.1 ∈ S ∧ ∃ y, fl.f x y) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hfS : (Finset.univ : Finset (Fin n)).filter (fun v => v ∈ S) = S := by ext v; simp
      trans (∑ x : SplitV n, ind (x ∈ A ∧ x.2 = false ∧ x.1 ∈ S ∧ ∃ y, fl.f x y))
      · rw [Fintype.sum_prod_type]
        calc ∑ s ∈ S, (if (s, false) ∈ A ∧ ∃ y, fl.f (s, false) y then (1 : ℤ) else 0)
            = ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ S),
                (if (v, false) ∈ A ∧ ∃ y, fl.f (v, false) y then (1 : ℤ) else 0) := by
              congr 1; exact hfS.symm
          _ = ∑ v : Fin n, if v ∈ S then
                (if (v, false) ∈ A ∧ ∃ y, fl.f (v, false) y then (1 : ℤ) else 0) else 0 := by
              rw [Finset.sum_filter]
          _ = ∑ v : Fin n, ∑ b : Bool, ind ((v, b) ∈ A ∧ b = false ∧ v ∈ S ∧ ∃ y, fl.f (v, b) y) := by
              apply Finset.sum_congr rfl
              intro v _
              simp only [Fintype.sum_bool, ind]
              by_cases h1 : v ∈ S <;> by_cases h2 : (v, false) ∈ A <;>
                by_cases h3 : ∃ y, fl.f (v, false) y <;> simp [h1, h2, h3]
      · rw [← hfA, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ A <;> simp [ind, hx]
    have hT : ((T.filter fun t => (t, true) ∈ A ∧ ∃ y, fl.f y (t, true)).card : ℤ) =
        ∑ x ∈ A, ind (x.2 = true ∧ x.1 ∈ T ∧ ∃ y, fl.f y x) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hfT : (Finset.univ : Finset (Fin n)).filter (fun v => v ∈ T) = T := by ext v; simp
      trans (∑ x : SplitV n, ind (x ∈ A ∧ x.2 = true ∧ x.1 ∈ T ∧ ∃ y, fl.f y x))
      · rw [Fintype.sum_prod_type]
        calc ∑ t ∈ T, (if (t, true) ∈ A ∧ ∃ y, fl.f y (t, true) then (1 : ℤ) else 0)
            = ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ T),
                (if (v, true) ∈ A ∧ ∃ y, fl.f y (v, true) then (1 : ℤ) else 0) := by
              congr 1; exact hfT.symm
          _ = ∑ v : Fin n, if v ∈ T then
                (if (v, true) ∈ A ∧ ∃ y, fl.f y (v, true) then (1 : ℤ) else 0) else 0 := by
              rw [Finset.sum_filter]
          _ = ∑ v : Fin n, ∑ b : Bool, ind ((v, b) ∈ A ∧ b = true ∧ v ∈ T ∧ ∃ y, fl.f y (v, b)) := by
              apply Finset.sum_congr rfl
              intro v _
              simp only [Fintype.sum_bool, ind]
              by_cases h1 : v ∈ T <;> by_cases h2 : (v, true) ∈ A <;>
                by_cases h3 : ∃ y, fl.f y (v, true) <;> simp [h1, h2, h3]
      · rw [← hfA, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ A <;> simp [ind, hx]
    rw [hS, hT, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases x with ⟨v, b⟩
    cases b
    · by_cases hvS : v ∈ S
      · have hno : ¬ ∃ y, fl.f y (v, false) := fl.src_in v hvS
        by_cases hout : ∃ y, fl.f (v, false) y <;> simp [ind, hvS, hno, hout]
      · have hb := fl.bal (v, false) (Or.inl hvS) (Or.inr rfl)
        by_cases hout : ∃ y, fl.f (v, false) y
        · have hin : ∃ y, fl.f y (v, false) := hb.mp hout
          simp [ind, hvS, hout, hin]
        · have hin : ¬ ∃ y, fl.f y (v, false) := fun h => hout (hb.mpr h)
          simp [ind, hvS, hout, hin]
    · by_cases hvT : v ∈ T
      · have hno : ¬ ∃ y, fl.f (v, true) y := fl.snk_out v hvT
        by_cases hin : ∃ y, fl.f y (v, true) <;> simp [ind, hvT, hno, hin]
      · have hb := fl.bal (v, true) (Or.inr rfl) (Or.inl hvT)
        by_cases hout : ∃ y, fl.f (v, true) y
        · have hin : ∃ y, fl.f y (v, true) := hb.mp hout
          simp [ind, hvT, hout, hin]
        · have hin : ¬ ∃ y, fl.f y (v, true) := fun h => hout (hb.mpr h)
          simp [ind, hvT, hout, hin]
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

set_option maxHeartbeats 800000 in
/-- One augmenting step: either increase flow value by 1, or produce a vertex separator `X` of
cardinality `≤ fl.val` separating `S` from `T` in `G`. -/
private lemma splitFlow_augment_or_cut {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (fl : SplitFlow G S T) :
    (∃ fl' : SplitFlow G S T, fl'.val = fl.val + 1) ∨
    (∃ X : Finset (Fin n), X.card ≤ fl.val ∧
      ∀ L : List (Fin n), L ≠ [] → L.IsChain G.Adj →
        (∀ h, L.head h ∈ S) → (∀ h, L.getLast h ∈ T) → ∃ x ∈ L, x ∈ X) := by
  classical
  let unsatS : Set (SplitV n) := {x | ∃ s ∈ S, x = (s, false) ∧ ¬ ∃ y, fl.f (s, false) y}
  let unsatT : Set (SplitV n) := {x | ∃ t ∈ T, x = (t, true) ∧ ¬ ∃ y, fl.f y (t, true)}
  let R : Finset (SplitV n) :=
    Finset.univ.filter fun x => ∃ u ∈ unsatS, Relation.ReflTransGen (resEdge fl) u x
  by_cases hreach : ∃ w ∈ R, w ∈ unsatT
  · -- Augment along a shortest residual path from unsatS to unsatT
    left
    have hex_path : ∃ L : List (SplitV n), L ≠ [] ∧ L.Nodup ∧ L.IsChain (resEdge fl) ∧
        (∃ h, L.head h ∈ unsatS) ∧ (∃ h, L.getLast h ∈ unsatT) := by
      obtain ⟨w, hwR, hwT⟩ := hreach
      obtain ⟨u, huS, hrt⟩ := (Finset.mem_filter.mp hwR).2
      have hwalk : ∀ {a b : SplitV n}, Relation.ReflTransGen (resEdge fl) a b →
          ∃ L : List (SplitV n), L ≠ [] ∧ L.Nodup ∧ L.IsChain (resEdge fl) ∧
            L.head? = some a ∧ L.getLast? = some b := by
        intro a b h
        induction h with
        | refl => exact ⟨[a], by simp, by simp, by simp, by simp, by simp⟩
        | @tail b c _ hbc ih =>
          obtain ⟨L, hne, hnd, hch, hh, hl⟩ := ih
          by_cases hcL : c ∈ L
          · -- take prefix up to c
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcL
            let P := L.take (i + 1)
            have hneP : P ≠ [] := by
              simp [P]
              exact hne
            refine ⟨P, hneP, hnd.sublist (List.take_sublist _ _),
              hch.take (i + 1), ?_, ?_⟩
            · rw [List.head?_take]; simp [hh]
            · rw [List.getLast?_eq_some_getLast hneP, List.getLast_eq_getElem]
              have hlenP : P.length = i + 1 := List.length_take_of_le (by omega)
              simp [P, hlenP]
          · refine ⟨L ++ [c], by simp, List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy hxy => by
                simp at hy; subst hy hxy; exact hcL hx⟩,
              ?_, ?_, ?_⟩
            · rw [List.isChain_append]
              refine ⟨hch, by simp, ?_⟩
              intro x hx y hy
              have hx' : L.getLast? = some x := Option.mem_def.mp hx
              have hy' : [c].head? = some y := Option.mem_def.mp hy
              rw [hl, Option.some.injEq] at hx'
              simp at hy'
              subst hx' hy'
              exact hbc
            · rw [List.head?_append_of_ne_nil _ hne]; exact hh
            · simp
      obtain ⟨L, hne, hnd, hch, hh, hl⟩ := hwalk hrt
      refine ⟨L, hne, hnd, hch, ⟨hne, ?_⟩, ⟨hne, ?_⟩⟩
      · rw [List.head?_eq_some_head hne] at hh; exact (Option.some.inj hh).symm ▸ huS
      · rw [List.getLast?_eq_some_getLast hne] at hl; exact (Option.some.inj hl).symm ▸ hwT
    -- Pick a shortest such nodup path from unsatS to unsatT so no internal vertex is in unsatS or unsatT
    obtain ⟨L₀, hne₀, hnd₀, hch₀, ⟨_, hhS₀⟩, ⟨_, hlT₀⟩⟩ := hex_path
    -- Take a minimal-length such path by strong induction on L₀.length
    have hmin_path : ∃ L : List (SplitV n), L ≠ [] ∧ L.Nodup ∧ L.IsChain (resEdge fl) ∧
        (∃ h, L.head h ∈ unsatS) ∧ (∃ h, L.getLast h ∈ unsatT) ∧
        (∀ x ∈ L, x ∈ unsatS → ∀ h, x = L.head h) ∧
        (∀ x ∈ L, x ∈ unsatT → ∀ h, x = L.getLast h) := by
      let P (m : ℕ) : Prop := ∃ L : List (SplitV n), L.length = m ∧ L ≠ [] ∧ L.Nodup ∧
        L.IsChain (resEdge fl) ∧ (∃ h, L.head h ∈ unsatS) ∧ (∃ h, L.getLast h ∈ unsatT)
      have hexP : ∃ m, P m := ⟨L₀.length, L₀, rfl, hne₀, hnd₀, hch₀, ⟨hne₀, hhS₀⟩, ⟨hne₀, hlT₀⟩⟩
      set m := Nat.find hexP
      obtain ⟨L, hlenm, hne, hnd, hch, ⟨_, hhS⟩, ⟨_, hlT⟩⟩ := Nat.find_spec hexP
      refine ⟨L, hne, hnd, hch, ⟨hne, hhS⟩, ⟨hne, hlT⟩, ?_, ?_⟩
      · intro x hx hxS _
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        by_cases hi0 : i = 0
        · subst hi0; exact (List.head_eq_getElem_zero hne).symm
        · exfalso
          let L' := L.drop i
          have hne' : L' ≠ [] := by simp [L']; omega
          have hlen' : L'.length < m := by simp [L', hlenm]; omega
          have hP' : P L'.length := by
            refine ⟨L', rfl, hne', hnd.sublist (List.drop_sublist _ _), hch.drop i, ?_, ?_⟩
            · refine ⟨hne', ?_⟩
              have hhd : L'.head hne' = L[i] := by
                rw [List.head_eq_getElem_zero]; simp [L']
              rw [hhd]; exact hxS
            · refine ⟨hne', ?_⟩
              have hgl : L'.getLast hne' = L.getLast hne := by
                rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
                simp only [L', List.getElem_drop, List.length_drop]
                congr 1; omega
              rw [hgl]; exact hlT
          exact Nat.find_min hexP hlen' hP'
      · intro x hx hxT _
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        by_cases hil : i = L.length - 1
        · subst hil; exact (List.getLast_eq_getElem hne).symm
        · exfalso
          let L' := L.take (i + 1)
          have hne' : L' ≠ [] := by simp [L']; exact hne
          have hlen' : L'.length < m := by
            rw [List.length_take_of_le (by omega)]; omega
          have hP' : P L'.length := by
            refine ⟨L', rfl, hne', hnd.sublist (List.take_sublist _ _), hch.take (i + 1), ?_, ?_⟩
            · refine ⟨hne', ?_⟩
              have hhd : L'.head hne' = L.head hne := by
                rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [L']
              rw [hhd]; exact hhS
            · refine ⟨hne', ?_⟩
              have hgl : L'.getLast hne' = L[i] := by
                rw [List.getLast_eq_getElem]
                have hlt : L'.length = i + 1 := List.length_take_of_le (by omega)
                simp [L', hlt]
              rw [hgl]; exact hxT
          exact Nat.find_min hexP hlen' hP'
    obtain ⟨L, hne, hnd, hch, ⟨_, hhS⟩, ⟨_, hlT⟩, honlyS, honlyT⟩ := hmin_path
    let onL (x y : SplitV n) : Prop :=
      ∃ i : ℕ, ∃ h : i + 1 < L.length, L[i] = x ∧ L[i + 1] = y
    have onL_res : ∀ x y, onL x y → resEdge fl x y := by
      rintro x y ⟨i, hi, rfl, rfl⟩
      exact List.isChain_iff_getElem.mp hch i hi
    have onL_mem_left : ∀ x y, onL x y → x ∈ L := by
      rintro x y ⟨i, hi, rfl, _⟩; exact List.getElem_mem (by omega)
    have onL_mem_right : ∀ x y, onL x y → y ∈ L := by
      rintro x y ⟨i, hi, _, rfl⟩; exact List.getElem_mem hi
    have onL_out_uniq : ∀ x y₁ y₂, onL x y₁ → onL x y₂ → y₁ = y₂ := by
      rintro x y₁ y₂ ⟨i, hi, hix, rfl⟩ ⟨j, hj, hjx, rfl⟩
      have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp (hix.trans hjx.symm)
      subst hij; rfl
    have onL_in_uniq : ∀ x₁ x₂ y, onL x₁ y → onL x₂ y → x₁ = x₂ := by
      rintro x₁ x₂ y ⟨i, hi, rfl, hiy⟩ ⟨j, hj, rfl, hjy⟩
      have hij : i + 1 = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hiy.trans hjy.symm)
      have hij' : i = j := by omega
      subst hij'; rfl
    have hhead_ne_last : L.head hne ≠ L.getLast hne := by
      rcases hhS with ⟨s, _, hs, _⟩
      rcases hlT with ⟨t, _, ht, _⟩
      rw [hs, ht]; simp
    have onL_head_in : ∀ y, ¬ onL y (L.head hne) := by
      rintro y ⟨i, hi, _, hiy⟩
      have h0 : L[0]'(List.length_pos_iff.mpr hne) = L.head hne := (List.head_eq_getElem_zero hne).symm
      have : i + 1 = 0 := (List.Nodup.getElem_inj_iff hnd).mp (hiy.trans h0.symm)
      omega
    have onL_last_out : ∀ y, ¬ onL (L.getLast hne) y := by
      rintro y ⟨i, hi, hix, _⟩
      have hl : L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) (by omega)) = L.getLast hne :=
        (List.getLast_eq_getElem hne).symm
      have : i = L.length - 1 := (List.Nodup.getElem_inj_iff hnd).mp (hix.trans hl.symm)
      omega
    have onL_head_out : ∃ y, onL (L.head hne) y := by
      have hlen2 : 2 ≤ L.length := by
        by_contra! hlt
        have hlen1 : L.length = 1 := by have := List.length_pos_iff.mpr hne; omega
        rcases List.length_eq_one_iff.mp hlen1 with ⟨v, rfl⟩
        exact hhead_ne_last rfl
      refine ⟨L[1]'(by omega), 0, by omega, (List.head_eq_getElem_zero hne).symm, rfl⟩
    have onL_last_in : ∃ y, onL y (L.getLast hne) := by
      have hlen2 : 2 ≤ L.length := by
        by_contra! hlt
        have hlen1 : L.length = 1 := by have := List.length_pos_iff.mpr hne; omega
        rcases List.length_eq_one_iff.mp hlen1 with ⟨v, rfl⟩
        exact hhead_ne_last rfl
      refine ⟨L[L.length - 2]'(by omega), L.length - 2, by omega, rfl, ?_⟩
      have hidx : L.length - 2 + 1 = L.length - 1 := by omega
      simp [hidx, List.getLast_eq_getElem hne]
    have onL_mid : ∀ x, x ≠ L.head hne → x ≠ L.getLast hne →
        ((∃ y, onL x y) ↔ (∃ y, onL y x)) := by
      intro x hx1 hx2
      constructor
      · rintro ⟨y, i, hi, rfl, _⟩
        have hi0 : 0 < i := by
          by_contra! h0
          have hi' : i = 0 := by omega
          subst hi'
          exact hx1 (List.head_eq_getElem_zero hne).symm
        exact ⟨L[i - 1]'(by omega), i - 1, by omega, rfl, by congr 1; omega⟩
      · rintro ⟨y, i, hi, _, rfl⟩
        have hil : i + 2 < L.length := by
          by_contra! hlt
          have : i + 1 = L.length - 1 := by omega
          exact hx2 (by rw [List.getLast_eq_getElem hne]; congr 1)
        exact ⟨L[i + 2]'hil, i + 1, hil, rfl, rfl⟩
    -- Key structural facts: no (s, false) with s ∈ S is entered by L; no (t, true) with t ∈ T is left by L!
    have no_enter_S : ∀ s ∈ S, ∀ y, ¬ onL y (s, false) := by
      intro s hs y ho
      have hne_last : (s, false) ≠ L.getLast hne := by
        rcases hlT with ⟨t, _, ht, _⟩; rw [ht]; simp
      have hne_head : (s, false) ≠ L.head hne := fun heq => onL_head_in y (heq ▸ ho)
      by_cases hsat : ∃ z, fl.f (s, false) z
      · obtain ⟨w, hw⟩ := (onL_mid (s, false) hne_head hne_last).mpr ⟨y, ho⟩
        rcases onL_res _ _ hw with ⟨hesw, hnfsw⟩ | hfws
        · obtain ⟨z, hz⟩ := hsat
          have hz_eq : z = (s, true) := by
            rcases fl.sub _ _ hz with ⟨heq, _, hz2⟩ | ⟨hs2, _, _⟩
            · exact Prod.ext heq.symm hz2
            · simp at hs2
          have hw_eq : w = (s, true) := by
            rcases hesw with ⟨heq, _, hw2⟩ | ⟨hs2, _, _⟩
            · exact Prod.ext heq.symm hw2
            · simp at hs2
          rw [hw_eq] at hnfsw; rw [hz_eq] at hz
          exact hnfsw hz
        · exact fl.src_in s hs ⟨w, hfws⟩
      · exact hne_head (honlyS (s, false) (onL_mem_right _ _ ho) ⟨s, hs, rfl, hsat⟩ hne)
    have no_leave_T : ∀ t ∈ T, ∀ y, ¬ onL (t, true) y := by
      intro t ht y ho
      have hne_head : (t, true) ≠ L.head hne := by
        rcases hhS with ⟨s, _, hs, _⟩; rw [hs]; simp
      have hne_last : (t, true) ≠ L.getLast hne := fun heq => onL_last_out y (heq ▸ ho)
      by_cases hsat : ∃ z, fl.f z (t, true)
      · obtain ⟨w, hw⟩ := (onL_mid (t, true) hne_head hne_last).mp ⟨y, ho⟩
        rcases onL_res _ _ hw with ⟨hewt, hnfwt⟩ | hftw
        · obtain ⟨z, hz⟩ := hsat
          have hz_eq : z = (t, false) := by
            rcases fl.sub _ _ hz with ⟨heq, hz2, _⟩ | ⟨_, ht2, _⟩
            · exact Prod.ext heq hz2
            · simp at ht2
          have hw_eq : w = (t, false) := by
            rcases hewt with ⟨heq, hw2, _⟩ | ⟨_, ht2, _⟩
            · exact Prod.ext heq hw2
            · simp at ht2
          rw [hw_eq] at hnfwt; rw [hz_eq] at hz
          exact hnfwt hz
        · exact fl.snk_out t ht ⟨w, hftw⟩
      · exact hne_last (honlyT (t, true) (onL_mem_left _ _ ho) ⟨t, ht, rfl, hsat⟩ hne)
    let f' (x y : SplitV n) : Prop := (fl.f x y ∧ ¬ onL y x) ∨ (onL x y ∧ ¬ fl.f y x)
    have hf'_sub : ∀ x y, f' x y → splitEdge G x y := by
      rintro x y (⟨hf, _⟩ | ⟨ho, hnf⟩)
      · exact fl.sub x y hf
      · rcases onL_res x y ho with ⟨he, _⟩ | hf
        · exact he
        · exact (hnf hf).elim
    have hf'_out : ∀ x y₁ y₂, f' x y₁ → f' x y₂ → y₁ = y₂ := by
      intro x y₁ y₂ h1 h2
      rcases h1 with ⟨hf1, hno1⟩ | ⟨ho1, hnf1⟩
      · rcases h2 with ⟨hf2, _⟩ | ⟨ho2, hnf2⟩
        · exact fl.out_le x y₁ y₂ hf1 hf2
        · have hx_ne_head : x ≠ L.head hne := by
            intro hx; subst hx
            rcases hhS with ⟨s, _, hs, hno⟩
            rw [hs] at hf1; exact hno ⟨y₁, hf1⟩
          have hx_ne_last : x ≠ L.getLast hne := fun hx => onL_last_out y₂ (hx ▸ ho2)
          obtain ⟨z, hz⟩ := (onL_mid x hx_ne_head hx_ne_last).mp ⟨y₂, ho2⟩
          rcases onL_res z x hz with ⟨hezx, hnfzx⟩ | hfzx
          · rcases x with ⟨vx, bx⟩
            cases bx
            · have hy1 : y₁ = (vx, true) := by
                rcases fl.sub _ _ hf1 with ⟨heq, _, hy⟩ | ⟨hx, _, _⟩
                · exact Prod.ext heq.symm hy
                · simp at hx
              have hy2 : y₂ = (vx, true) := by
                rcases hf'_sub _ _ (Or.inr ⟨ho2, hnf2⟩) with ⟨heq, _, hy⟩ | ⟨hx, _, _⟩
                · exact Prod.ext heq.symm hy
                · simp at hx
              exact hy1.trans hy2.symm
            · have hz_eq : z = (vx, false) := by
                rcases hezx with ⟨heq, hz2, _⟩ | ⟨_, hx2, _⟩
                · exact Prod.ext heq hz2
                · simp at hx2
              have hvT : vx ∉ T := fun hT => fl.snk_out vx hT ⟨y₁, hf1⟩
              obtain ⟨u, hu⟩ := (fl.bal (vx, true) (Or.inr rfl) (Or.inl hvT)).mp ⟨y₁, hf1⟩
              have hu_eq : u = (vx, false) := by
                rcases fl.sub _ _ hu with ⟨heq, hu2, _⟩ | ⟨_, hx2, _⟩
                · exact Prod.ext heq hu2
                · simp at hx2
              rw [hz_eq] at hnfzx; rw [hu_eq] at hu
              exact (hnfzx hu).elim
          · exact (hno1 ((fl.out_le x z y₁ hfzx hf1) ▸ hz)).elim
      · rcases h2 with ⟨hf2, hno2⟩ | ⟨ho2, _⟩
        · have hx_ne_head : x ≠ L.head hne := by
            intro hx; subst hx
            rcases hhS with ⟨s, _, hs, hno⟩
            rw [hs] at hf2; exact hno ⟨y₂, hf2⟩
          have hx_ne_last : x ≠ L.getLast hne := fun hx => onL_last_out y₁ (hx ▸ ho1)
          obtain ⟨z, hz⟩ := (onL_mid x hx_ne_head hx_ne_last).mp ⟨y₁, ho1⟩
          rcases onL_res z x hz with ⟨hezx, hnfzx⟩ | hfzx
          · rcases x with ⟨vx, bx⟩
            cases bx
            · have hy1 : y₁ = (vx, true) := by
                rcases hf'_sub _ _ (Or.inr ⟨ho1, hnf1⟩) with ⟨heq, _, hy⟩ | ⟨hx, _, _⟩
                · exact Prod.ext heq.symm hy
                · simp at hx
              have hy2 : y₂ = (vx, true) := by
                rcases fl.sub _ _ hf2 with ⟨heq, _, hy⟩ | ⟨hx, _, _⟩
                · exact Prod.ext heq.symm hy
                · simp at hx
              exact hy1.trans hy2.symm
            · have hz_eq : z = (vx, false) := by
                rcases hezx with ⟨heq, hz2, _⟩ | ⟨_, hx2, _⟩
                · exact Prod.ext heq hz2
                · simp at hx2
              have hvT : vx ∉ T := fun hT => fl.snk_out vx hT ⟨y₂, hf2⟩
              obtain ⟨u, hu⟩ := (fl.bal (vx, true) (Or.inr rfl) (Or.inl hvT)).mp ⟨y₂, hf2⟩
              have hu_eq : u = (vx, false) := by
                rcases fl.sub _ _ hu with ⟨heq, hu2, _⟩ | ⟨_, hx2, _⟩
                · exact Prod.ext heq hu2
                · simp at hx2
              rw [hz_eq] at hnfzx; rw [hu_eq] at hu
              exact (hnfzx hu).elim
          · exact (hno2 ((fl.out_le x z y₂ hfzx hf2) ▸ hz)).elim
        · exact onL_out_uniq x y₁ y₂ ho1 ho2
    have hf'_in : ∀ x₁ x₂ y, f' x₁ y → f' x₂ y → x₁ = x₂ := by
      intro x₁ x₂ y h1 h2
      rcases h1 with ⟨hf1, hno1⟩ | ⟨ho1, hnf1⟩
      · rcases h2 with ⟨hf2, _⟩ | ⟨ho2, hnf2⟩
        · exact fl.in_le x₁ x₂ y hf1 hf2
        · have hy_ne_last : y ≠ L.getLast hne := by
            intro hy; subst hy
            rcases hlT with ⟨t, _, ht, hno⟩
            rw [ht] at hf1; exact hno ⟨x₁, hf1⟩
          have hy_ne_head : y ≠ L.head hne := fun hy => onL_head_in x₂ (hy ▸ ho2)
          obtain ⟨z, hz⟩ := (onL_mid y hy_ne_head hy_ne_last).mpr ⟨x₂, ho2⟩
          rcases onL_res y z hz with ⟨heyz, hnfyz⟩ | hfyz
          · rcases y with ⟨vy, by_⟩
            cases by_
            · have hz_eq : z = (vy, true) := by
                rcases heyz with ⟨heq, _, hz2⟩ | ⟨hy2, _, _⟩
                · exact Prod.ext heq.symm hz2
                · simp at hy2
              have hvS : vy ∉ S := fun hS => fl.src_in vy hS ⟨x₁, hf1⟩
              obtain ⟨u, hu⟩ := (fl.bal (vy, false) (Or.inl hvS) (Or.inr rfl)).mpr ⟨x₁, hf1⟩
              have hu_eq : u = (vy, true) := by
                rcases fl.sub _ _ hu with ⟨heq, _, hu2⟩ | ⟨hy2, _, _⟩
                · exact Prod.ext heq.symm hu2
                · simp at hy2
              rw [hz_eq] at hnfyz; rw [hu_eq] at hu
              exact (hnfyz hu).elim
            · have hx1 : x₁ = (vy, false) := by
                rcases fl.sub _ _ hf1 with ⟨heq, hx2, _⟩ | ⟨_, hy2, _⟩
                · exact Prod.ext heq hx2
                · simp at hy2
              have hx2 : x₂ = (vy, false) := by
                rcases hf'_sub _ _ (Or.inr ⟨ho2, hnf2⟩) with ⟨heq, hx2, _⟩ | ⟨_, hy2, _⟩
                · exact Prod.ext heq hx2
                · simp at hy2
              exact hx1.trans hx2.symm
          · exact (hno1 ((fl.in_le z x₁ y hfyz hf1) ▸ hz)).elim
      · rcases h2 with ⟨hf2, hno2⟩ | ⟨ho2, _⟩
        · have hy_ne_last : y ≠ L.getLast hne := by
            intro hy; subst hy
            rcases hlT with ⟨t, _, ht, hno⟩
            rw [ht] at hf2; exact hno ⟨x₂, hf2⟩
          have hy_ne_head : y ≠ L.head hne := fun hy => onL_head_in x₁ (hy ▸ ho1)
          obtain ⟨z, hz⟩ := (onL_mid y hy_ne_head hy_ne_last).mpr ⟨x₁, ho1⟩
          rcases onL_res y z hz with ⟨heyz, hnfyz⟩ | hfyz
          · rcases y with ⟨vy, by_⟩
            cases by_
            · have hz_eq : z = (vy, true) := by
                rcases heyz with ⟨heq, _, hz2⟩ | ⟨hy2, _, _⟩
                · exact Prod.ext heq.symm hz2
                · simp at hy2
              have hvS : vy ∉ S := fun hS => fl.src_in vy hS ⟨x₂, hf2⟩
              obtain ⟨u, hu⟩ := (fl.bal (vy, false) (Or.inl hvS) (Or.inr rfl)).mpr ⟨x₂, hf2⟩
              have hu_eq : u = (vy, true) := by
                rcases fl.sub _ _ hu with ⟨heq, _, hu2⟩ | ⟨hy2, _, _⟩
                · exact Prod.ext heq.symm hu2
                · simp at hy2
              rw [hz_eq] at hnfyz; rw [hu_eq] at hu
              exact (hnfyz hu).elim
            · have hx1 : x₁ = (vy, false) := by
                rcases hf'_sub _ _ (Or.inr ⟨ho1, hnf1⟩) with ⟨heq, hx2, _⟩ | ⟨_, hy2, _⟩
                · exact Prod.ext heq hx2
                · simp at hy2
              have hx2 : x₂ = (vy, false) := by
                rcases fl.sub _ _ hf2 with ⟨heq, hx2, _⟩ | ⟨_, hy2, _⟩
                · exact Prod.ext heq hx2
                · simp at hy2
              exact hx1.trans hx2.symm
          · exact (hno2 ((fl.in_le z x₂ y hfyz hf2) ▸ hz)).elim
        · exact onL_in_uniq x₁ x₂ y ho1 ho2
    have hf'_src_in : ∀ s ∈ S, ¬ ∃ y, f' y (s, false) := by
      intro s hs ⟨y, hy⟩
      rcases hy with ⟨hf, _⟩ | ⟨ho, _⟩
      · exact fl.src_in s hs ⟨y, hf⟩
      · exact no_enter_S s hs y ho
    have hf'_snk_out : ∀ t ∈ T, ¬ ∃ y, f' (t, true) y := by
      intro t ht ⟨y, hy⟩
      rcases hy with ⟨hf, _⟩ | ⟨ho, _⟩
      · exact fl.snk_out t ht ⟨y, hf⟩
      · exact no_leave_T t ht y ho
    have hf'_bal : ∀ x, x.1 ∉ S ∨ x.2 = true → x.1 ∉ T ∨ x.2 = false →
        ((∃ y, f' x y) ↔ (∃ y, f' y x)) := by
      intro x hxS hxT
      have hne_head : x ≠ L.head hne := by
        rcases hhS with ⟨s, hs, hEq, _⟩
        rw [hEq]; intro h; rw [h] at hxS; simp [hs] at hxS
      have hne_last : x ≠ L.getLast hne := by
        rcases hlT with ⟨t, ht, hEq, _⟩
        rw [hEq]; intro h; rw [h] at hxT; simp [ht] at hxT
      have hmid := onL_mid x hne_head hne_last
      have hbal := fl.bal x hxS hxT
      constructor
      · rintro ⟨y, ⟨hfy, hnoy⟩ | ⟨hoy, hnfy⟩⟩
        · by_cases hL : ∃ z, onL z x
          · obtain ⟨z, hz⟩ := hL
            obtain ⟨w, hw⟩ := hmid.mpr ⟨z, hz⟩
            by_cases hfz : fl.f x z
            · exact (hnoy ((fl.out_le x z y hfz hfy) ▸ hz)).elim
            · exact ⟨z, Or.inr ⟨hz, hfz⟩⟩
          · obtain ⟨u, hu⟩ := hbal.mp ⟨y, hfy⟩
            refine ⟨u, Or.inl ⟨hu, fun hou => ?_⟩⟩
            obtain ⟨z, hz⟩ := hmid.mp ⟨u, hou⟩
            exact hL ⟨z, hz⟩
        · obtain ⟨z, hz⟩ := hmid.mp ⟨y, hoy⟩
          by_cases hfz : fl.f x z
          · -- fl.f x z (so x had outgoing f, hence incoming f from some u)
            obtain ⟨u, hu⟩ := hbal.mp ⟨z, hfz⟩
            refine ⟨u, Or.inl ⟨hu, fun hou => ?_⟩⟩
            have huy : u = y := onL_out_uniq x u y hou hoy
            exact hnfy (huy ▸ hu)
          · exact ⟨z, Or.inr ⟨hz, hfz⟩⟩
      · rintro ⟨y, ⟨hfy, hnoy⟩ | ⟨hoy, hnfy⟩⟩
        · by_cases hL : ∃ z, onL x z
          · obtain ⟨z, hz⟩ := hL
            by_cases hfz : fl.f z x
            · exact (hnoy ((fl.in_le z y x hfz hfy) ▸ hz)).elim
            · exact ⟨z, Or.inr ⟨hz, hfz⟩⟩
          · obtain ⟨u, hu⟩ := hbal.mpr ⟨y, hfy⟩
            refine ⟨u, Or.inl ⟨hu, fun hou => ?_⟩⟩
            obtain ⟨z, hz⟩ := hmid.mpr ⟨u, hou⟩
            exact hL ⟨z, hz⟩
        · obtain ⟨z, hz⟩ := hmid.mpr ⟨y, hoy⟩
          by_cases hfz : fl.f z x
          · obtain ⟨u, hu⟩ := hbal.mpr ⟨z, hfz⟩
            refine ⟨u, Or.inl ⟨hu, fun hou => ?_⟩⟩
            have huy : u = y := onL_in_uniq u y x hou hoy
            exact hnfy (huy ▸ hu)
          · exact ⟨z, Or.inr ⟨hz, hfz⟩⟩
    let fl' : SplitFlow G S T :=
      ⟨f', hf'_sub, hf'_out, hf'_in, hf'_bal, hf'_src_in, hf'_snk_out⟩
    refine ⟨fl', ?_⟩
    -- Prove fl'.val = fl.val + 1!
    rcases hhS with ⟨s₀, hs₀S, hhead_eq, hs₀_unsat⟩
    have hfilter_eq : (S.filter fun s => ∃ y, fl'.f (s, false) y) =
        insert s₀ (S.filter fun s => ∃ y, fl.f (s, false) y) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hsS, y, ⟨hf, _⟩ | ⟨ho, _⟩⟩
        · exact Or.inr ⟨hsS, y, hf⟩
        · by_cases heq : s = s₀
          · exact Or.inl heq
          · exfalso
            have hne_head : (s, false) ≠ L.head hne := by rw [hhead_eq]; simp [heq]
            have hne_last : (s, false) ≠ L.getLast hne := by
              rcases hlT with ⟨t, _, ht, _⟩; rw [ht]; simp
            obtain ⟨z, hz⟩ := (onL_mid (s, false) hne_head hne_last).mp ⟨y, ho⟩
            exact no_enter_S s hsS z hz
      · rintro (rfl | ⟨hsS, y, hf⟩)
        · refine ⟨hs₀S, ?_⟩
          obtain ⟨y, hy⟩ := onL_head_out
          rw [hhead_eq] at hy
          exact ⟨y, Or.inr ⟨hy, fun hfy => fl.src_in s hs₀S ⟨y, hfy⟩⟩⟩
        · exact ⟨hsS, y, Or.inl ⟨hf, no_enter_S s hsS y⟩⟩
    have hs₀_not : s₀ ∉ S.filter fun s => ∃ y, fl.f (s, false) y := by
      exact fun h => hs₀_unsat (Finset.mem_filter.mp h).2
    unfold SplitFlow.val
    have hcard_eq : (S.filter fun s => ∃ y, fl'.f (s, false) y).card =
        (S.filter fun s => ∃ y, fl.f (s, false) y).card + 1 := by
      rw [hfilter_eq, Finset.card_insert_of_notMem hs₀_not]
    convert hcard_eq using 2; ext s; simp only [Finset.mem_filter]
  · -- Cut case: build X with |X| ≤ fl.val!
    right
    let X₁ : Finset (Fin n) := S.filter fun s => (∃ y, fl.f (s, false) y) ∧ (s, false) ∉ R
    let X₂ : Finset (Fin n) := Finset.univ.filter fun v => (v, false) ∈ R ∧ (v, true) ∉ R
    let X₃ : Finset (Fin n) := Finset.univ.filter fun u =>
      ∃ v, fl.f (u, true) (v, false) ∧ (u, true) ∈ R ∧ (v, false) ∉ R
    let X₄ : Finset (Fin n) := T.filter fun t => (∃ y, fl.f y (t, true)) ∧ (t, true) ∈ R
    let X : Finset (Fin n) := X₁ ∪ X₂ ∪ X₃ ∪ X₄
    -- No flow arc enters R
    have hno_in : (Finset.univ.filter fun p : SplitV n × SplitV n =>
        p.1 ∉ R ∧ p.2 ∈ R ∧ fl.f p.1 p.2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h
      rcases h with ⟨hp1, hp2, hf⟩
      obtain ⟨u, huS, hrt⟩ := (Finset.mem_filter.mp hp2).2
      have hres : resEdge fl p.2 p.1 := Or.inr hf
      exact hp1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, hrt.tail hres⟩)
    -- Map X₂ ∪ X₃ injectively into out-boundary arcs of fl leaving R
    let outArcs : Finset (SplitV n × SplitV n) :=
      Finset.univ.filter fun p => p.1 ∈ R ∧ p.2 ∉ R ∧ fl.f p.1 p.2
    have hX23_le : X₂.card + X₃.card ≤ outArcs.card := by
      let outInt := outArcs.filter fun p => p.1.2 = false
      let outExt := outArcs.filter fun p => p.1.2 = true
      have hdisj : Disjoint outInt outExt := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        rw [hb1] at hb2; simp at hb2
      have hle_sum : outInt.card + outExt.card ≤ outArcs.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hX2_le : X₂.card ≤ outInt.card := by
        refine Finset.card_le_card_of_injOn (fun v => ((v, false), (v, true))) ?_ ?_
        · intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨hvf, hvt⟩
          have hfvt : fl.f (v, false) (v, true) := by
            by_contra hnf
            obtain ⟨u, huS, hrt⟩ := (Finset.mem_filter.mp hvf).2
            have hres : resEdge fl (v, false) (v, true) :=
              Or.inl ⟨Or.inl ⟨rfl, rfl, rfl⟩, hnf⟩
            exact hvt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, hrt.tail hres⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, hvt, hfvt⟩, rfl⟩
        · intro v₁ _ v₂ _ h
          exact congrArg (fun p : SplitV n × SplitV n => p.1.1) h
      have hX3_le : X₃.card ≤ outExt.card := by
        have hch : ∀ u ∈ X₃, ∃ v, fl.f (u, true) (v, false) ∧ (u, true) ∈ R ∧ (v, false) ∉ R :=
          fun u hu => (Finset.mem_filter.mp hu).2
        refine Finset.card_le_card_of_injOn
          (fun u => if h : u ∈ X₃ then ((u, true), ((hch u h).choose, false)) else ((u, true), (u, false)))
          ?_ ?_
        · intro u hu
          have hu' : u ∈ X₃ := hu
          dsimp only
          rw [dif_pos hu']
          obtain ⟨hf, huR, hvR⟩ := (hch u hu').choose_spec
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huR, hvR, hf⟩, rfl⟩
        · intro u₁ hu₁ u₂ hu₂ h
          have hu₁' : u₁ ∈ X₃ := hu₁
          have hu₂' : u₂ ∈ X₃ := hu₂
          dsimp only at h
          rw [dif_pos hu₁', dif_pos hu₂'] at h
          exact congrArg (fun p : SplitV n × SplitV n => p.1.1) h
      omega
    have hbal := flow_cut_balance fl R
    have hS_split : (S.filter fun s => (s, false) ∈ R ∧ ∃ y, fl.f (s, false) y).card + X₁.card = fl.val := by
      change (S.filter fun s => (s, false) ∈ R ∧ ∃ y, fl.f (s, false) y).card +
        (S.filter fun s => (∃ y, fl.f (s, false) y) ∧ (s, false) ∉ R).card =
        (S.filter fun s => ∃ y, fl.f (s, false) y).card
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext s
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro s h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
    have hX4_eq : (T.filter fun t => (t, true) ∈ R ∧ ∃ y, fl.f y (t, true)).card = X₄.card := by
      congr 1; ext t; simp [X₄, and_comm]
    have hcardX : X.card ≤ fl.val := by
      have h1 : X.card ≤ X₁.card + X₂.card + X₃.card + X₄.card := by
        calc X.card ≤ (X₁ ∪ X₂ ∪ X₃).card + X₄.card := Finset.card_union_le _ _
          _ ≤ (X₁ ∪ X₂).card + X₃.card + X₄.card := by gcongr; exact Finset.card_union_le _ _
          _ ≤ X₁.card + X₂.card + X₃.card + X₄.card := by gcongr; exact Finset.card_union_le _ _
      have h2 : (outArcs.card : ℤ) =
          ((S.filter fun s => (s, false) ∈ R ∧ ∃ y, fl.f (s, false) y).card : ℤ) - (X₄.card : ℤ) := by
        have hbal' : (outArcs.card : ℤ) - (0 : ℤ) =
            ((S.filter fun s => (s, false) ∈ R ∧ ∃ y, fl.f (s, false) y).card : ℤ) - (X₄.card : ℤ) := by
          rw [← hX4_eq, ← Nat.cast_zero, ← hno_in]
          exact hbal
        linarith
      omega
    refine ⟨X, hcardX, ?_⟩
    intro L hne hch hhS hlT
    by_contra hnoX
    push Not at hnoX
    -- Show by induction along L that every vertex w ∈ L has (w, false) ∈ R and (w, true) ∈ R
    have hall : ∀ i : ℕ, (hi : i < L.length) → (L[i], false) ∈ R ∧ (L[i], true) ∈ R := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hmem0 : L[0] ∈ L := List.getElem_mem hi
        have h0S : L[0] ∈ S := by
          have := hhS hne; rw [List.head_eq_getElem_zero] at this; exact this
        have h0nX : L[0] ∉ X := hnoX L[0] hmem0
        have h0R : (L[0], false) ∈ R := by
          by_cases hsat : ∃ y, fl.f (L[0], false) y
          · by_contra hnR
            exact h0nX (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨h0S, hsat, hnR⟩))))
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (L[0], false), ⟨L[0], h0S, rfl, hsat⟩, .refl⟩
        have h0Rt : (L[0], true) ∈ R := by
          by_contra hnRt
          exact h0nX (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0R, hnRt⟩))))
        exact ⟨h0R, h0Rt⟩
      | succ j ih =>
        intro hi
        have hj : j < L.length := by omega
        obtain ⟨_, hjRt⟩ := ih hj
        have hadj : G.Adj L[j] L[j + 1] := List.isChain_iff_getElem.mp hch j hi
        have hjnX : L[j] ∉ X := hnoX L[j] (List.getElem_mem hj)
        have hjnX3 : L[j] ∉ X₃ := fun h =>
          hjnX (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hnextR : (L[j + 1], false) ∈ R := by
          by_cases hfe : fl.f (L[j], true) (L[j + 1], false)
          · by_contra hnR
            exact hjnX3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, L[j + 1], hfe, hjRt, hnR⟩)
          · obtain ⟨u, huS, hrt⟩ := (Finset.mem_filter.mp hjRt).2
            have hres : resEdge fl (L[j], true) (L[j + 1], false) :=
              Or.inl ⟨Or.inr ⟨rfl, rfl, hadj⟩, hfe⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, hrt.tail hres⟩
        have hnextnX : L[j + 1] ∉ X := hnoX L[j + 1] (List.getElem_mem hi)
        have hnextRt : (L[j + 1], true) ∈ R := by
          by_contra hnRt
          exact hnextnX (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnextR, hnRt⟩))))
        exact ⟨hnextR, hnextRt⟩
    have hlast_idx : L.length - 1 < L.length := Nat.sub_lt (List.length_pos_iff.mpr hne) (by omega)
    have hlast_Rt : (L.getLast hne, true) ∈ R := by
      rw [List.getLast_eq_getElem]; exact (hall _ hlast_idx).2
    have hlastT : L.getLast hne ∈ T := hlT hne
    have hlastnX4 : L.getLast hne ∉ X₄ := fun h =>
      hnoX (L.getLast hne) (List.getLast_mem hne) (Finset.mem_union_right _ h)
    have hlast_unsat : ¬ ∃ y, fl.f y (L.getLast hne, true) := fun hsat =>
      hlastnX4 (Finset.mem_filter.mpr ⟨hlastT, hsat, hlast_Rt⟩)
    exact hreach ⟨(L.getLast hne, true), hlast_Rt, L.getLast hne, hlastT, rfl, hlast_unsat⟩

/-- Extract a single path in `G` starting from a saturated source `s ∈ S` along a `SplitFlow`. -/
private lemma extract_flow_path {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (fl : SplitFlow G S T) (s : Fin n) (hs : s ∈ S) (hsat : ∃ y, fl.f (s, false) y) :
    ∃ L : List (Fin n), L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      L.head? = some s ∧ (∃ t ∈ T, L.getLast? = some t) ∧
      (∀ v ∈ L, fl.f (v, false) (v, true)) ∧
      (∀ i (hi : i + 1 < L.length), fl.f (L[i], true) (L[i + 1], false)) := by
  classical
  -- Follow the unique chain of edges from (s, false) in SplitV n
  have step_out : ∀ v : Fin n, fl.f (v, false) (v, true) →
      v ∈ T ∨ ∃ w : Fin n, fl.f (v, true) (w, false) ∧ fl.f (w, false) (w, true) := by
    intro v hfv
    by_cases hvT : v ∈ T
    · exact Or.inl hvT
    · right
      obtain ⟨y, hy⟩ := (fl.bal (v, true) (Or.inr rfl) (Or.inl hvT)).mpr ⟨(v, false), hfv⟩
      rcases fl.sub _ _ hy with ⟨_, hx2, _⟩ | ⟨_, hy2, hadj⟩
      · simp at hx2
      · rcases y with ⟨w, bw⟩
        simp at hy2
        subst hy2
        have hwS : w ∉ S := fun hwS => fl.src_in w hwS ⟨(v, true), hy⟩
        obtain ⟨z, hz⟩ := (fl.bal (w, false) (Or.inl hwS) (Or.inr rfl)).mpr ⟨(v, true), hy⟩
        have hz_eq : z = (w, true) := by
          rcases fl.sub _ _ hz with ⟨heq, _, hz2⟩ | ⟨hw2, _, _⟩
          · exact Prod.ext heq.symm hz2
          · simp at hw2
        rw [hz_eq] at hz
        exact ⟨w, hy, hz⟩
  -- Build by well-founded recursion on `n - visited.card`
  have hbuild : ∀ (k : ℕ) (acc : List (Fin n)) (v : Fin n),
      acc.Nodup → (∀ u ∈ acc, fl.f (u, false) (u, true)) →
      (∀ u ∈ acc, u ≠ s → ∃ prev ∈ acc, fl.f (prev, true) (u, false)) →
      (acc = [] → v = s) →
      (∀ h : acc ≠ [], fl.f (acc.getLast h, true) (v, false)) →
      (∀ h : acc ≠ [], acc.head h = s) →
      acc.IsChain G.Adj →
      (∀ i (hi : i + 1 < acc.length), fl.f (acc[i], true) (acc[i + 1], false)) →
      fl.f (v, false) (v, true) → v ∉ acc → n - acc.length ≤ k →
      ∃ L : List (Fin n), L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        L.head? = some s ∧ (∃ t ∈ T, L.getLast? = some t) ∧
        (∀ u ∈ L, fl.f (u, false) (u, true)) ∧
        (∀ i (hi : i + 1 < L.length), fl.f (L[i], true) (L[i + 1], false)) := by
    intro k
    induction k with
    | zero =>
      intro acc v hnd _ _ _ _ _ _ _ _ hv_not hle
      exfalso
      have hcard : acc.toFinset.card = acc.length := List.toFinset_card_of_nodup hnd
      have hsub : insert v acc.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hle_n : (insert v acc.toFinset).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_card hsub
      have hv_not' : v ∉ acc.toFinset := by simpa using hv_not
      rw [Finset.card_insert_of_notMem hv_not', hcard] at hle_n
      omega
    | succ k ih =>
      intro acc v hnd hacc_f hacc_prev hnil hlast hhead hch hchf hfv hv_not hle
      let acc' := acc ++ [v]
      have hnd' : acc'.Nodup := List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy hxy => by
        simp at hy; subst hy hxy; exact hv_not hx⟩
      have hacc'_f : ∀ u ∈ acc', fl.f (u, false) (u, true) := by
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · exact hacc_f u h
        · simp at h; subst h; exact hfv
      have hne' : acc' ≠ [] := by simp [acc']
      have hhead' : acc'.head hne' = s := by
        by_cases ha : acc = []
        · subst ha; simp [acc', hnil rfl]
        · rw [List.head_append_of_ne_nil ha]; exact hhead ha
      have hch' : acc'.IsChain G.Adj := by
        by_cases ha : acc = []
        · subst ha; simp [acc']
        · refine isChain_append_of_adj hch (by simp) ha (by simp) ?_
          have hfl := hlast ha
          rcases fl.sub _ _ hfl with ⟨_, h1, _⟩ | ⟨_, _, hadj⟩
          · simp at h1
          · exact hadj
      have hchf' : ∀ i (hi : i + 1 < acc'.length), fl.f (acc'[i], true) (acc'[i + 1], false) := by
        intro i hi
        have hlen' : acc'.length = acc.length + 1 := by simp [acc']
        by_cases hilt : i + 1 < acc.length
        · have h1 : acc'[i] = acc[i] := List.getElem_append_left (by omega)
          have h2 : acc'[i + 1] = acc[i + 1] := List.getElem_append_left hilt
          rw [h1, h2]; exact hchf i hilt
        · have hi_eq : i = acc.length - 1 := by omega
          have ha : acc ≠ [] := by intro h; simp [h] at hlen' hi hilt; omega
          have h1 : acc'[i] = acc.getLast ha := by
            rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
            congr 1
          have h2 : acc'[i + 1] = v := by
            have : i + 1 = acc.length := by omega
            simp [acc', this]
          rw [h1, h2]; exact hlast ha
      rcases step_out v hfv with hvT | ⟨w, hvw, hfw⟩
      · refine ⟨acc', hne', hnd', hch', ?_, ⟨v, hvT, by simp [acc']⟩, hacc'_f, hchf'⟩
        rw [List.head?_eq_some_head hne', hhead']
      · have hw_not : w ∉ acc' := by
          intro hw
          rcases List.mem_append.mp hw with hwa | hwv
          · by_cases hws : w = s
            · subst hws; exact fl.src_in w hs ⟨(v, true), hvw⟩
            · obtain ⟨prev, hprev, hfprev⟩ := hacc_prev w hwa hws
              have hpeq : prev = v :=
                congrArg Prod.fst (fl.in_le (prev, true) (v, true) (w, false) hfprev hvw)
              exact hv_not (hpeq ▸ hprev)
          · simp at hwv; subst hwv
            rcases fl.sub _ _ hvw with ⟨_, h1, _⟩ | ⟨_, _, hadj⟩
            · simp at h1
            · exact hadj.ne rfl
        have hacc'_prev : ∀ u ∈ acc', u ≠ s → ∃ prev ∈ acc', fl.f (prev, true) (u, false) := by
          intro u hu hus
          rcases List.mem_append.mp hu with hua | huv
          · obtain ⟨prev, hprev, hfprev⟩ := hacc_prev u hua hus
            exact ⟨prev, List.mem_append_left _ hprev, hfprev⟩
          · simp at huv; subst huv
            have ha : acc ≠ [] := fun ha => hus (hnil ha)
            exact ⟨acc.getLast ha, List.mem_append_left _ (List.getLast_mem ha), hlast ha⟩
        exact ih acc' w hnd' hacc'_f hacc'_prev (fun h => (hne' h).elim)
          (fun _ => by simp [acc', hvw]) (fun _ => hhead') hch' hchf' hfw hw_not (by simp [acc']; omega)
  obtain ⟨y, hy⟩ := hsat
  have hy_eq : y = (s, true) := by
    rcases fl.sub _ _ hy with ⟨heq, _, hy2⟩ | ⟨hs2, _, _⟩
    · exact Prod.ext heq.symm hy2
    · simp at hs2
  rw [hy_eq] at hy
  exact hbuild n [] s (by simp) (by simp) (by simp) (fun _ => rfl) (by simp) (by simp)
    (by simp) (by simp) hy (by simp) (by omega)

/-- Menger's theorem for `k = 3`: if no separator of size `≤ 2` disconnects `S` from `T` in `G`,
then there exist 3 pairwise vertex-disjoint simple `S`-`T` paths. -/
private lemma menger_three_paths {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hsep : ∀ X : Finset (Fin n), X.card ≤ 2 →
      ∃ L : List (Fin n), L ≠ [] ∧ L.IsChain G.Adj ∧
        (∀ h, L.head h ∈ S) ∧ (∀ h, L.getLast h ∈ T) ∧ ∀ x ∈ L, x ∉ X) :
    ∃ P : Fin 3 → List (Fin n),
      (∀ i, P i ≠ [] ∧ (P i).Nodup ∧ (P i).IsChain G.Adj ∧
        (∀ h, (P i).head h ∈ S) ∧ (∀ h, (P i).getLast h ∈ T)) ∧
      (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) := by
  classical
  have hstep : ∀ fl : SplitFlow G S T, fl.val ≤ 2 → ∃ fl' : SplitFlow G S T, fl'.val = fl.val + 1 := by
    intro fl hle
    rcases splitFlow_augment_or_cut fl with haug | ⟨X, hXcard, hXsep⟩
    · exact haug
    · exfalso
      obtain ⟨L, hne, hch, hh, hl, havoid⟩ := hsep X (hXcard.trans hle)
      obtain ⟨x, hxL, hxX⟩ := hXsep L hne hch hh hl
      exact havoid x hxL hxX
  obtain ⟨fl1, h1⟩ := hstep (zeroSplitFlow G S T) (by rw [zeroSplitFlow_val]; omega)
  rw [zeroSplitFlow_val] at h1
  obtain ⟨fl2, h2⟩ := hstep fl1 (by omega)
  obtain ⟨fl3, h3⟩ := hstep fl2 (by omega)
  have hcard3 : (S.filter fun s => ∃ y, fl3.f (s, false) y).card = 3 := by
    change fl3.val = 3; omega
  let satS := S.filter fun s => ∃ y, fl3.f (s, false) y
  let e : ↥satS ≃ Fin 3 := Finset.equivFinOfCardEq hcard3
  have hex : ∀ i : Fin 3, ∃ L : List (Fin n), L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      L.head? = some (e.symm i).1 ∧ (∃ t ∈ T, L.getLast? = some t) ∧
      (∀ v ∈ L, fl3.f (v, false) (v, true)) ∧
      (∀ k (hk : k + 1 < L.length), fl3.f (L[k], true) (L[k + 1], false)) := by
    intro i
    have hm := (Finset.mem_filter.mp (e.symm i).2)
    exact extract_flow_path fl3 (e.symm i).1 hm.1 hm.2
  choose P hP using hex
  refine ⟨P, ?_, ?_⟩
  · intro i
    obtain ⟨hne, hnd, hch, hh, ⟨t, htT, hl⟩, _, _⟩ := hP i
    refine ⟨hne, hnd, hch, ?_, ?_⟩
    · intro h
      have h1 : (P i).head h = (e.symm i).1 := by
        rw [List.head?_eq_some_head h] at hh; exact Option.some.inj hh
      rw [h1]; exact (Finset.mem_filter.mp (e.symm i).2).1
    · intro h
      have h1 : (P i).getLast h = t := by
        rw [List.getLast?_eq_some_getLast h] at hl; exact Option.some.inj hl
      rw [h1]; exact htT
  · intro i j hij v hvi hvj
    -- Show every vertex on P i uniquely determines its starting source e.symm i!
    have huniq_src : ∀ (r : Fin 3) (L : List (Fin n)), L = P r →
        ∀ k (hk : k < L.length), ∀ (r' : Fin 3) (k' : ℕ) (hk' : k' < (P r').length),
          L[k] = (P r')[k'] → r = r' := by
      intro r L hL k
      induction k with
      | zero =>
        intro hk r' k' hk' heq
        subst hL
        obtain ⟨hne_r, _, _, hh_r, _, _, _⟩ := hP r
        have h0r : (P r)[0] = (e.symm r).1 := by
          rw [← List.head_eq_getElem_zero hne_r]
          rw [List.head?_eq_some_head hne_r] at hh_r; exact Option.some.inj hh_r
        rw [h0r] at heq
        by_cases hk'0 : k' = 0
        · subst hk'0
          obtain ⟨hne_r', _, _, hh_r', _, _, _⟩ := hP r'
          have h0r' : (P r')[0] = (e.symm r').1 := by
            rw [← List.head_eq_getElem_zero hne_r']
            rw [List.head?_eq_some_head hne_r'] at hh_r'; exact Option.some.inj hh_r'
          rw [h0r'] at heq
          exact e.symm.injective (Subtype.ext heq)
        · exfalso
          have hprev := (hP r').2.2.2.2.2.2 (k' - 1) (by omega)
          have hget : (P r')[k' - 1 + 1]'(by omega) = (P r')[k']'hk' := by congr 1; omega
          rw [hget, ← heq] at hprev
          exact fl3.src_in (e.symm r).1 (Finset.mem_filter.mp (e.symm r).2).1 ⟨_, hprev⟩
      | succ k ih =>
        intro hk r' k' hk' heq
        subst hL
        by_cases hk'0 : k' = 0
        · subst hk'0
          exfalso
          obtain ⟨hne_r', _, _, hh_r', _, _, _⟩ := hP r'
          have h0r' : (P r')[0] = (e.symm r').1 := by
            rw [← List.head_eq_getElem_zero hne_r']
            rw [List.head?_eq_some_head hne_r'] at hh_r'; exact Option.some.inj hh_r'
          have hprev := (hP r).2.2.2.2.2.2 k hk
          rw [heq, h0r'] at hprev
          exact fl3.src_in (e.symm r').1 (Finset.mem_filter.mp (e.symm r').2).1 ⟨_, hprev⟩
        · have hp1 := (hP r).2.2.2.2.2.2 k hk
          have hp2 := (hP r').2.2.2.2.2.2 (k' - 1) (by omega)
          have hget : (P r')[k' - 1 + 1]'(by omega) = (P r')[k']'hk' := by congr 1; omega
          rw [hget, ← heq] at hp2
          have hprev_eq : (P r)[k]'(by omega) = (P r')[k' - 1]'(by omega) :=
            congrArg Prod.fst (fl3.in_le _ _ _ hp1 hp2)
          exact ih (by omega) r' (k' - 1) (by omega) hprev_eq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvi
    obtain ⟨k', hk', heq⟩ := List.mem_iff_getElem.mp hvj
    exact hij (huniq_src i (P i) rfl k hk j k' hk' heq.symm)

/-- Trim a simple `S`-`T` path to a subpath starting in `S`, ending in `T`, with all internal
vertices strictly outside `S ∪ T`. -/
private lemma trim_ST_path {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (L : List (Fin n)) (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hh : L.head hne ∈ S) (hl : L.getLast hne ∈ T) :
    ∃ L' : List (Fin n), L' ≠ [] ∧ L'.Nodup ∧ L'.IsChain G.Adj ∧
      (∀ x ∈ L', x ∈ L) ∧ (∀ h, L'.head h ∈ S) ∧ (∀ h, L'.getLast h ∈ T) ∧
      (∀ i (hi : i < L'.length), 0 < i → L'[i] ∉ S) ∧
      (∀ i (hi : i < L'.length), i + 1 < L'.length → L'[i] ∉ T) := by
  classical
  -- First take minimal-length sublist of contiguous slice of L with head ∈ S and getLast ∈ T
  let P (m : ℕ) : Prop := ∃ L' : List (Fin n), L'.length = m ∧ L' ≠ [] ∧ L'.Nodup ∧
    L'.IsChain G.Adj ∧ (∀ x ∈ L', x ∈ L) ∧ (∀ h, L'.head h ∈ S) ∧ (∀ h, L'.getLast h ∈ T)
  have hexP : ∃ m, P m := ⟨L.length, L, rfl, hne, hnd, hch, fun _ h => h, fun _ => hh, fun _ => hl⟩
  set m := Nat.find hexP
  obtain ⟨L', hlenm, hne', hnd', hch', hsub, hh', hl'⟩ := Nat.find_spec hexP
  refine ⟨L', hne', hnd', hch', hsub, hh', hl', ?_, ?_⟩
  · intro i hi hi0 hiS
    let Q := L'.drop i
    have hneQ : Q ≠ [] := by simp [Q]; omega
    have hlt : Q.length < m := by simp [Q, hlenm]; omega
    apply Nat.find_min hexP hlt
    refine ⟨Q, rfl, hneQ, hnd'.sublist (List.drop_sublist _ _), hch'.drop i,
      fun x hx => hsub x (List.mem_of_mem_drop hx), ?_, ?_⟩
    · intro h
      have : Q.head h = L'[i] := by rw [List.head_eq_getElem_zero]; simp [Q]
      rw [this]; exact hiS
    · intro h
      have : Q.getLast h = L'.getLast hne' := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [Q, List.getElem_drop, List.length_drop]; congr 1; omega
      rw [this]; exact hl' hne'
  · intro i hi hilt hiT
    let Q := L'.take (i + 1)
    have hneQ : Q ≠ [] := by simp [Q]; exact hne'
    have hlt : Q.length < m := by rw [List.length_take_of_le (by omega)]; omega
    apply Nat.find_min hexP hlt
    refine ⟨Q, rfl, hneQ, hnd'.sublist (List.take_sublist _ _), hch'.take (i + 1),
      fun x hx => hsub x (List.mem_of_mem_take hx), ?_, ?_⟩
    · intro h
      have : Q.head h = L'.head hne' := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [Q]
      rw [this]; exact hh' hne'
    · intro h
      have : Q.getLast h = L'[i] := by
        rw [List.getLast_eq_getElem]
        have hQl : Q.length = i + 1 := List.length_take_of_le (by omega)
        simp [Q, hQl]
      rw [this]; exact hiT

/-- In a 3-connected graph, any two disjoint sets `S, T` of size `≥ 3` are joined by 3 pairwise
vertex-disjoint simple paths whose internal vertices avoid `S ∪ T`. -/
private lemma three_connected_menger_sets {G : SimpleGraph (Fin n)} (h3 : IsThreeConnected G)
    {S T : Finset (Fin n)} (hS : 3 ≤ S.card) (hT : 3 ≤ T.card) :
    ∃ P : Fin 3 → List (Fin n),
      (∀ i, P i ≠ [] ∧ (P i).Nodup ∧ (P i).IsChain G.Adj ∧
        (∀ h, (P i).head h ∈ S) ∧ (∀ h, (P i).getLast h ∈ T) ∧
        (∀ k (hk : k < (P i).length), 0 < k → (P i)[k] ∉ S) ∧
        (∀ k (hk : k < (P i).length), k + 1 < (P i).length → (P i)[k] ∉ T)) ∧
      (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) := by
  classical
  have hsep : ∀ X : Finset (Fin n), X.card ≤ 2 →
      ∃ L : List (Fin n), L ≠ [] ∧ L.IsChain G.Adj ∧
        (∀ h, L.head h ∈ S) ∧ (∀ h, L.getLast h ∈ T) ∧ ∀ x ∈ L, x ∉ X := by
    intro X hX
    have hSX : (S \ X).Nonempty := by
      have hcard : S.card - X.card ≤ (S \ X).card := Finset.le_card_sdiff X S
      exact Finset.card_pos.mp (by omega)
    have hTX : (T \ X).Nonempty := by
      have hcard : T.card - X.card ≤ (T \ X).card := Finset.le_card_sdiff X T
      exact Finset.card_pos.mp (by omega)
    obtain ⟨s, hs⟩ := hSX
    obtain ⟨t, ht⟩ := hTX
    have hsX : s ∈ ((X : Set (Fin n))ᶜ) := (Finset.mem_sdiff.mp hs).2
    have htX : t ∈ ((X : Set (Fin n))ᶜ) := (Finset.mem_sdiff.mp ht).2
    obtain ⟨L, _, hne, hh, hl, hm, hch⟩ := exists_simple_list_path (h3.2 X hX) hsX htX
    refine ⟨L, hne, hch, ?_, ?_, fun x hx => hm x hx⟩
    · intro h
      have : L.head h = s := by rw [List.head?_eq_some_head h] at hh; exact Option.some.inj hh
      rw [this]; exact (Finset.mem_sdiff.mp hs).1
    · intro h
      have : L.getLast h = t := by rw [List.getLast?_eq_some_getLast h] at hl; exact Option.some.inj hl
      rw [this]; exact (Finset.mem_sdiff.mp ht).1
  obtain ⟨P₀, hP₀, hdisj₀⟩ := menger_three_paths hsep
  have htrim : ∀ i : Fin 3, ∃ L', L' ≠ [] ∧ L'.Nodup ∧ L'.IsChain G.Adj ∧
      (∀ x ∈ L', x ∈ P₀ i) ∧ (∀ h, L'.head h ∈ S) ∧ (∀ h, L'.getLast h ∈ T) ∧
      (∀ k (hk : k < L'.length), 0 < k → L'[k] ∉ S) ∧
      (∀ k (hk : k < L'.length), k + 1 < L'.length → L'[k] ∉ T) := by
    intro i
    obtain ⟨hne, hnd, hch, hh, hl⟩ := hP₀ i
    exact trim_ST_path (P₀ i) hne hnd hch (hh hne) (hl hne)
  choose P hP using htrim
  refine ⟨P, fun i => ?_, fun i j hij x hxi hxj => ?_⟩
  · obtain ⟨hne, hnd, hch, _, hh, hl, hiS, hiT⟩ := hP i
    exact ⟨hne, hnd, hch, hh, hl, hiS, hiT⟩
  · exact hdisj₀ i j hij ((hP i).2.2.2.1 x hxi) ((hP j).2.2.2.1 x hxj)

end MengerThree

section DisjointCyclesPrism

variable {n : ℕ}

/-- Split a `SimpleCycle G` at 3 distinct vertices `u : Fin 3 → Fin n` into 3 pairwise disjoint,
nonempty, connected, pairwise-adjacent arcs `A : Fin 3 → Set (Fin n)` with `u i ∈ A i`. -/
private lemma split_cycle_into_three_arcs {G : SimpleGraph (Fin n)} (C : SimpleCycle G)
    (u : Fin 3 → Fin n) (hu_mem : ∀ i, u i ∈ C.vset) (hu_inj : Function.Injective u) :
    ∃ A : Fin 3 → Set (Fin n),
      (∀ i, u i ∈ A i ∧ A i ⊆ (C.vset : Set (Fin n)) ∧ (G.induce (A i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y) := by
  classical
  have hex_idx : ∀ i : Fin 3, ∃ t : Fin C.len, C.verts t = u i := by
    intro i
    simpa [SimpleCycle.vset] using hu_mem i
  choose idx hidx using hex_idx
  have hidx_inj : Function.Injective idx := fun i j h =>
    hu_inj ((hidx i).symm.trans (congrArg C.verts h |>.trans (hidx j)))
  -- Sort idx 0, idx 1, idx 2 into an ordering perm : Equiv.Perm (Fin 3) with idx(perm 0) < idx(perm 1) < idx(perm 2)
  have hsort : ∃ σ : Equiv.Perm (Fin 3),
      (idx (σ 0)).val < (idx (σ 1)).val ∧ (idx (σ 1)).val < (idx (σ 2)).val := by
    set a := (idx 0).val
    set b := (idx 1).val
    set c := (idx 2).val
    have hab : a ≠ b := fun h => by have := hidx_inj (Fin.ext h); contradiction
    have hac : a ≠ c := fun h => by have := hidx_inj (Fin.ext h); contradiction
    have hbc : b ≠ c := fun h => by have := hidx_inj (Fin.ext h); contradiction
    by_cases h1 : a < b
    · by_cases h2 : b < c
      · exact ⟨Equiv.refl _, h1, h2⟩
      · by_cases h3 : a < c
        · refine ⟨Equiv.swap (1 : Fin 3) 2, ?_, ?_⟩
          · change a < c; exact h3
          · change c < b; omega
        · refine ⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2, ?_, ?_⟩
          · change c < a; omega
          · change a < b; exact h1
    · by_cases h2 : a < c
      · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_, ?_⟩
        · change b < a; omega
        · change a < c; exact h2
      · by_cases h3 : b < c
        · refine ⟨Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1, ?_, ?_⟩
          · change b < c; exact h3
          · change c < a; omega
        · refine ⟨Equiv.swap (0 : Fin 3) 2, ?_, ?_⟩
          · change c < b; omega
          · change b < a; omega
  obtain ⟨σ, h01, h12⟩ := hsort
  set a := (idx (σ 0)).val
  set b := (idx (σ 1)).val
  set c := (idx (σ 2)).val
  have hclen : c < C.len := (idx (σ 2)).isLt
  -- Define 3 index sets on Fin C.len covering all of Fin C.len
  let I : Fin 3 → Set (Fin C.len)
    | ⟨0, _⟩ => {t | a ≤ t.val ∧ t.val < b}
    | ⟨1, _⟩ => {t | b ≤ t.val ∧ t.val < c}
    | ⟨2, _⟩ => {t | c ≤ t.val ∨ t.val < a}
  let A_ord (r : Fin 3) : Set (Fin n) := C.verts '' I r
  -- Helper: interval [p, q) in Fin C.len (with p < q ≤ C.len) gives a connected image
  have hconn_Icc : ∀ (p q : ℕ) (hpq : p < q) (hq : q ≤ C.len),
      (G.induce (C.verts '' {t : Fin C.len | p ≤ t.val ∧ t.val < q})).Connected := by
    intro p q hpq hq
    let S := C.verts '' {t : Fin C.len | p ≤ t.val ∧ t.val < q}
    have : Nonempty ↥S := ⟨⟨C.verts ⟨p, by omega⟩, ⟨⟨p, by omega⟩, ⟨le_rfl, hpq⟩, rfl⟩⟩⟩
    refine ⟨fun x y => ?_⟩
    have hto : ∀ (m : ℕ) (hm : p ≤ m) (hmlt : m < q),
        (G.induce S).Reachable ⟨C.verts ⟨p, by omega⟩, ⟨⟨p, by omega⟩, ⟨le_rfl, hpq⟩, rfl⟩⟩
          ⟨C.verts ⟨m, by omega⟩, ⟨⟨m, by omega⟩, ⟨hm, hmlt⟩, rfl⟩⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm hmlt
        have hp0 : p = 0 := by omega
        subst hp0; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm hmlt
        by_cases hpm : p = m + 1
        · subst hpm; exact SimpleGraph.Reachable.refl _
        · have ih' := ih (by omega) (by omega)
          have hadj : G.Adj (C.verts ⟨m, by omega⟩) (C.verts ⟨m + 1, by omega⟩) := by
            have := C.adj ⟨m, by omega⟩
            have hmod : (m + 1) % C.len = m + 1 := Nat.mod_eq_of_lt (by omega)
            simpa [hmod] using this
          exact ih'.trans (SimpleGraph.Adj.reachable hadj)
    obtain ⟨tx, ⟨hx1, hx2⟩, hxe⟩ := x.2
    obtain ⟨ty, ⟨hy1, hy2⟩, hye⟩ := y.2
    have hrx := hto tx.val hx1 hx2
    have hry := hto ty.val hy1 hy2
    have hxe' : (⟨C.verts tx, ⟨tx, ⟨hx1, hx2⟩, rfl⟩⟩ : ↥S) = x := Subtype.ext hxe
    have hye' : (⟨C.verts ty, ⟨ty, ⟨hy1, hy2⟩, rfl⟩⟩ : ↥S) = y := Subtype.ext hye
    exact (hxe' ▸ hrx).symm.trans (hye' ▸ hry)
  have hconn_wrap : (G.induce (A_ord 2)).Connected := by
    have : Nonempty ↥(A_ord 2) := ⟨⟨C.verts ⟨c, hclen⟩, ⟨⟨c, hclen⟩, Or.inl le_rfl, rfl⟩⟩⟩
    refine ⟨fun x y => ?_⟩
    have hto_c : ∀ (d : ℕ) (hd : d < C.len - c + a),
        let idx_d : Fin C.len := ⟨(c + d) % C.len, Nat.mod_lt _ (by omega)⟩
        (hmem : idx_d ∈ I 2) →
        (G.induce (A_ord 2)).Reachable
          ⟨C.verts ⟨c, hclen⟩, ⟨⟨c, hclen⟩, Or.inl le_rfl, rfl⟩⟩
          ⟨C.verts idx_d, ⟨idx_d, hmem, rfl⟩⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd idx_d hmem
        have hmod : (c + 0) % C.len = c := Nat.mod_eq_of_lt hclen
        have : (⟨C.verts idx_d, ⟨idx_d,hmem,rfl⟩⟩ : ↥(A_ord 2)) =
            ⟨C.verts ⟨c, hclen⟩, ⟨⟨c, hclen⟩, Or.inl le_rfl, rfl⟩⟩ := by
          exact Subtype.ext (congrArg C.verts (Fin.ext hmod))
        rw [this]
      | succ d ih =>
        intro hd idx_d hmem
        have hmem_prev : (⟨(c + d) % C.len, Nat.mod_lt _ (by omega)⟩ : Fin C.len) ∈ I 2 := by
          change c ≤ (c + d) % C.len ∨ (c + d) % C.len < a
          by_cases h1 : c + d < C.len
          · left; rw [Nat.mod_eq_of_lt h1]; omega
          · right
            have : (c + d) % C.len = c + d - C.len := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        have ih' := ih (by omega) hmem_prev
        have hadj : G.Adj (C.verts ⟨(c + d) % C.len, Nat.mod_lt _ (by omega)⟩)
            (C.verts ⟨(c + (d + 1)) % C.len, Nat.mod_lt _ (by omega)⟩) := by
          have := C.adj ⟨(c + d) % C.len, Nat.mod_lt _ (by omega)⟩
          have hmod : ((c + d) % C.len + 1) % C.len = (c + (d + 1)) % C.len := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          simpa [hmod] using this
        exact ih'.trans (SimpleGraph.Adj.reachable hadj)
    have hreach : ∀ z : ↥(A_ord 2),
        (G.induce (A_ord 2)).Reachable
          ⟨C.verts ⟨c, hclen⟩, ⟨⟨c, hclen⟩, Or.inl le_rfl, rfl⟩⟩ z := by
      intro z
      obtain ⟨tz, htz, hze⟩ := z.2
      rcases htz with hge | hlt
      · have hd : tz.val - c < C.len - c + a := by omega
        have hmod : (c + (tz.val - c)) % C.len = tz.val := by
          rw [Nat.add_sub_cancel' hge, Nat.mod_eq_of_lt tz.isLt]
        have hmem_m : (⟨(c + (tz.val - c)) % C.len, Nat.mod_lt _ (by omega)⟩ : Fin C.len) ∈ I 2 :=
          Or.inl (by change c ≤ (c + (tz.val - c)) % C.len; rw [hmod]; exact hge)
        have h := hto_c (tz.val - c) hd hmem_m
        have hze' : (⟨C.verts ⟨(c + (tz.val - c)) % C.len, Nat.mod_lt _ (by omega)⟩,
            ⟨⟨(c + (tz.val - c)) % C.len, Nat.mod_lt _ (by omega)⟩, hmem_m, rfl⟩⟩ : ↥(A_ord 2)) = z := by
          exact Subtype.ext ((congrArg C.verts (Fin.ext hmod)).trans hze)
        exact hze' ▸ h
      · have hd : C.len - c + tz.val < C.len - c + a := by omega
        have hmod : (c + (C.len - c + tz.val)) % C.len = tz.val := by
          have : c + (C.len - c + tz.val) = tz.val + C.len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt tz.isLt]
        have hmem_m : (⟨(c + (C.len - c + tz.val)) % C.len, Nat.mod_lt _ (by omega)⟩ : Fin C.len) ∈ I 2 :=
          Or.inr (by change (c + (C.len - c + tz.val)) % C.len < a; rw [hmod]; exact hlt)
        have h := hto_c (C.len - c + tz.val) hd hmem_m
        have hze' : (⟨C.verts ⟨(c + (C.len - c + tz.val)) % C.len, Nat.mod_lt _ (by omega)⟩,
            ⟨⟨(c + (C.len - c + tz.val)) % C.len, Nat.mod_lt _ (by omega)⟩, hmem_m, rfl⟩⟩ : ↥(A_ord 2)) = z := by
          exact Subtype.ext ((congrArg C.verts (Fin.ext hmod)).trans hze)
        exact hze' ▸ h
    exact (hreach x).symm.trans (hreach y)
  -- Transfer back via σ.symm so A i = A_ord (σ.symm i)
  refine ⟨fun i => A_ord (σ.symm i), ?_, ?_, ?_⟩
  · intro i
    have hmem : u i ∈ A_ord (σ.symm i) := by
      have hi : idx (σ (σ.symm i)) = idx i := by simp
      have hidx_mem : idx (σ (σ.symm i)) ∈ I (σ.symm i) := by
        generalize hr : σ.symm i = r
        fin_cases r
        · exact ⟨le_rfl, h01⟩
        · exact ⟨le_rfl, h12⟩
        · exact Or.inl le_rfl
      refine ⟨idx i, hi ▸ hidx_mem, hidx i⟩
    have hsub : A_ord (σ.symm i) ⊆ (C.vset : Set (Fin n)) := by
      rintro _ ⟨t, _, rfl⟩; simp [SimpleCycle.vset]
    have hconn : (G.induce (A_ord (σ.symm i))).Connected := by
      generalize hr : σ.symm i = r
      fin_cases r
      · exact hconn_Icc a b h01 (by omega)
      · exact hconn_Icc b c h12 (by omega)
      · exact hconn_wrap
    exact ⟨hmem, hsub, hconn⟩
  · intro i j hij
    have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have ht : t₁ = t₂ := C.inj heq.symm
    subst ht
    generalize hri : σ.symm i = ri at ht₁ hne
    generalize hrj : σ.symm j = rj at ht₂ hne
    fin_cases ri <;> fin_cases rj
    all_goals simp_all [I] <;> omega
  · intro i j hij
    have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    have hC3 : 3 ≤ C.len := C.hlen
    -- Adjacency between any two distinct A_ord r, A_ord s
    have hadj01 : ∃ x ∈ A_ord 0, ∃ y ∈ A_ord 1, G.Adj x y := by
      refine ⟨C.verts ⟨b - 1, by omega⟩, ⟨⟨b - 1, by omega⟩, ⟨by simp only; omega, by simp only; omega⟩, rfl⟩,
        C.verts ⟨b, by omega⟩, ⟨⟨b, by omega⟩, ⟨le_rfl, h12⟩, rfl⟩, ?_⟩
      have := C.adj ⟨b - 1, by omega⟩
      have hmod : (b - 1 + 1) % C.len = b := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
      simpa [hmod] using this
    have hadj12 : ∃ x ∈ A_ord 1, ∃ y ∈ A_ord 2, G.Adj x y := by
      refine ⟨C.verts ⟨c - 1, by omega⟩, ⟨⟨c - 1, by omega⟩, ⟨by simp only; omega, by simp only; omega⟩, rfl⟩,
        C.verts ⟨c, hclen⟩, ⟨⟨c, hclen⟩, Or.inl le_rfl, rfl⟩, ?_⟩
      have := C.adj ⟨c - 1, by omega⟩
      have hmod : (c - 1 + 1) % C.len = c := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hclen]
      simpa [hmod] using this
    have hadj20 : ∃ x ∈ A_ord 2, ∃ y ∈ A_ord 0, G.Adj x y := by
      by_cases ha0 : a = 0
      · refine ⟨C.verts ⟨C.len - 1, by omega⟩, ⟨⟨C.len - 1, by omega⟩, Or.inl (by simp only; omega), rfl⟩,
          C.verts ⟨0, by omega⟩, ⟨⟨0, by omega⟩, ⟨by omega, by simp only; omega⟩, rfl⟩, ?_⟩
        have := C.adj ⟨C.len - 1, by omega⟩
        have hmod : (C.len - 1 + 1) % C.len = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simpa [hmod] using this
      · refine ⟨C.verts ⟨a - 1, by omega⟩, ⟨⟨a - 1, by omega⟩, Or.inr (by simp only; omega), rfl⟩,
          C.verts ⟨a, by omega⟩, ⟨⟨a, by omega⟩, ⟨le_rfl, h01⟩, rfl⟩, ?_⟩
        have := C.adj ⟨a - 1, by omega⟩
        have hmod : (a - 1 + 1) % C.len = a := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
        simpa [hmod] using this
    change ∃ x ∈ A_ord (σ.symm i), ∃ y ∈ A_ord (σ.symm j), G.Adj x y
    generalize hri : σ.symm i = ri at hne ⊢
    generalize hrj : σ.symm j = rj at hne ⊢
    fin_cases ri <;> fin_cases rj
    · exact (hne rfl).elim
    · exact hadj01
    · obtain ⟨x, hx, y, hy, h⟩ := hadj20; exact ⟨y, hy, x, hx, h.symm⟩
    · obtain ⟨x, hx, y, hy, h⟩ := hadj01; exact ⟨y, hy, x, hx, h.symm⟩
    · exact (hne rfl).elim
    · exact hadj12
    · exact hadj20
    · obtain ⟨x, hx, y, hy, h⟩ := hadj12; exact ⟨y, hy, x, hx, h.symm⟩
    · exact (hne rfl).elim

/-- A 3-connected graph containing two vertex-disjoint simple cycles has a triangular prism minor. -/
private lemma two_disjoint_cycles_imp_prism {G : SimpleGraph (Fin n)} (h3 : IsThreeConnected G)
    (C₁ C₂ : SimpleCycle G) (hdisj : Disjoint C₁.vset C₂.vset) :
    HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))) := by
  classical
  have hS : 3 ≤ C₁.vset.card := by rw [C₁.card_vset]; exact C₁.hlen
  have hT : 3 ≤ C₂.vset.card := by rw [C₂.card_vset]; exact C₂.hlen
  obtain ⟨P, hP, hPdisj⟩ := three_connected_menger_sets h3 hS hT
  let u : Fin 3 → Fin n := fun i => (P i).head (hP i).1
  let v : Fin 3 → Fin n := fun i => (P i).getLast (hP i).1
  have hu_mem : ∀ i, u i ∈ C₁.vset := fun i => (hP i).2.2.2.1 (hP i).1
  have hv_mem : ∀ i, v i ∈ C₂.vset := fun i => (hP i).2.2.2.2.1 (hP i).1
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hmem : u i ∈ P j := by rw [hij]; exact List.head_mem (hP j).1
    exact hPdisj i j hne (List.head_mem (hP i).1) hmem
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hmem : v i ∈ P j := by rw [hij]; exact List.getLast_mem (hP j).1
    exact hPdisj i j hne (List.getLast_mem (hP i).1) hmem
  obtain ⟨A, hA, hAdisj, hAadj⟩ := split_cycle_into_three_arcs C₁ u hu_mem hu_inj
  obtain ⟨B₀, hB₀, hB₀disj, hB₀adj⟩ := split_cycle_into_three_arcs C₂ v hv_mem hv_inj
  -- Attach tail of P i (which is nonempty since u i ∈ C₁ and v i ∈ C₂ are disjoint!) to B₀ i
  have hlen2 : ∀ i, 2 ≤ (P i).length := by
    intro i
    by_contra! hlt
    have hlen1 : (P i).length = 1 := by have := List.length_pos_iff.mpr (hP i).1; omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
    have hux : u i = x := by simp [u, hx]
    have hvx : v i = x := by simp [v, hx]
    exact Finset.disjoint_left.mp hdisj (hux ▸ hu_mem i) (hvx ▸ hv_mem i)
  let tailSet (i : Fin 3) : Set (Fin n) := {x | x ∈ (P i).tail}
  let B (i : Fin 3) : Set (Fin n) := B₀ i ∪ tailSet i
  have htail_disj_C1 : ∀ i, Disjoint (tailSet i) (C₁.vset : Set (Fin n)) := by
    intro i
    rw [Set.disjoint_left]
    intro x hxt hxC1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxt
    have hget : (P i).tail[j] = (P i)[j + 1]'(by simp at hj; omega) := List.getElem_tail hj
    rw [hget] at hxC1
    exact (hP i).2.2.2.2.2.1 (j + 1) (by simp at hj; omega) (by omega) hxC1
  have htail_disj_C2_except : ∀ i x, x ∈ tailSet i → x ∈ C₂.vset → x = v i := by
    intro i x hxt hxC2
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxt
    have hlen_lt : j + 1 < (P i).length := by simp at hj; omega
    have hget : (P i).tail[j] = (P i)[j + 1]'hlen_lt := List.getElem_tail hj
    rw [hget] at hxC2 ⊢
    by_cases hlast : j + 1 + 1 < (P i).length
    · exact ((hP i).2.2.2.2.2.2 (j + 1) hlen_lt hlast hxC2).elim
    · have : j + 1 = (P i).length - 1 := by omega
      simp only [v, List.getLast_eq_getElem (hP i).1]
      congr 1
  have hB_conn : ∀ i, (G.induce (B i)).Connected := by
    intro i
    have : Nonempty ↥(B i) := ⟨⟨v i, Or.inl (hB₀ i).1⟩⟩
    let incB : G.induce (B₀ i) →g G.induce (B i) := ⟨fun u => ⟨u.1, Or.inl u.2⟩, fun h => h⟩
    refine ⟨fun a b => ?_⟩
    have hreach : ∀ z : ↥(B i), (G.induce (B i)).Reachable z ⟨v i, Or.inl (hB₀ i).1⟩ := by
      intro z
      rcases z.2 with hzB | hzT
      · obtain ⟨w⟩ := (hB₀ i).2.2 ⟨z.1, hzB⟩ ⟨v i, (hB₀ i).1⟩
        exact ⟨w.map incB⟩
      · -- Walk along (P i).tail to getLast = v i!
        obtain ⟨j, hj, hze⟩ := List.mem_iff_getElem.mp hzT
        have htail_walk : ∀ (d : ℕ) (k : ℕ) (hk : k < (P i).tail.length),
            (P i).tail.length - 1 - k = d →
            (G.induce (B i)).Reachable
              ⟨(P i).tail[k], Or.inr (List.getElem_mem hk)⟩
              ⟨v i, Or.inl (hB₀ i).1⟩ := by
          intro d
          induction d with
          | zero =>
            intro k hk h0
            have hkl : k = (P i).tail.length - 1 := by omega
            have hneT : (P i).tail ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; have := hlen2 i; omega
            have heq : (P i).tail[k] = v i := by
              have h1 : (P i).tail[k] = (P i).tail.getLast hneT := by
                rw [List.getLast_eq_getElem]; congr 1
              rw [h1, List.getLast_tail hneT]
            have : (⟨(P i).tail[k], Or.inr (List.getElem_mem hk)⟩ : ↥(B i)) =
                ⟨v i, Or.inl (hB₀ i).1⟩ := Subtype.ext heq
            rw [this]
          | succ d ih =>
            intro k hk hd
            have hk1 : k + 1 < (P i).tail.length := by omega
            have hadj : G.Adj (P i).tail[k] (P i).tail[k + 1] :=
              List.isChain_iff_getElem.mp (hP i).2.2.1.tail k hk1
            refine SimpleGraph.Reachable.trans ?_ (ih (k + 1) hk1 (by omega))
            exact SimpleGraph.Adj.reachable hadj
        have h := htail_walk ((P i).tail.length - 1 - j) j hj rfl
        have hze' : (⟨(P i).tail[j], Or.inr (List.getElem_mem hj)⟩ : ↥(B i)) = z := Subtype.ext hze
        exact hze' ▸ h
    exact (hreach a).trans (hreach b).symm
  -- Assemble the minor f : Fin 3 × Fin 2 → Set (Fin n)
  let f : Fin 3 × Fin 2 → Set (Fin n) := fun p => if p.2 = 0 then A p.1 else B p.1
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩
    fin_cases b
    · exact ⟨⟨u i, (hA i).1⟩, (hA i).2.2⟩
    · exact ⟨⟨v i, Or.inl (hB₀ i).1⟩, hB_conn i⟩
  · rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hne
    fin_cases b₁ <;> fin_cases b₂
    · have hij : i ≠ j := fun h => hne (by simp [h])
      exact hAdisj i j hij
    · simp only [f]
      refine Disjoint.union_right ?_ ?_
      · exact (Finset.disjoint_coe.mpr hdisj).mono (hA i).2.1 (hB₀ j).2.1
      · exact (htail_disj_C1 j).symm.mono_left (hA i).2.1
    · simp only [f]
      refine Disjoint.union_left ?_ ?_
      · exact (Finset.disjoint_coe.mpr hdisj).symm.mono (hB₀ i).2.1 (hA j).2.1
      · exact (htail_disj_C1 i).mono_right (hA j).2.1
    · have hij : i ≠ j := fun h => hne (by simp [h])
      simp only [f]
      refine Disjoint.union_left (Disjoint.union_right (hB₀disj i j hij) ?_) (Disjoint.union_right ?_ ?_)
      · rw [Set.disjoint_left]
        intro x hxB hxT
        have hxv : x = v j := htail_disj_C2_except j x hxT ((hB₀ i).2.1 hxB)
        exact Set.disjoint_left.mp (hB₀disj i j hij) hxB (hxv ▸ (hB₀ j).1)
      · rw [Set.disjoint_left]
        intro x hxT hxB
        have hxv : x = v i := htail_disj_C2_except i x hxT ((hB₀ j).2.1 hxB)
        exact Set.disjoint_left.mp (hB₀disj i j hij) (hxv ▸ (hB₀ i).1) hxB
      · rw [Set.disjoint_left]
        intro x hxi hxj
        exact hPdisj i j hij (List.mem_of_mem_tail hxi) (List.mem_of_mem_tail hxj)
  · rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hadj
    rcases hadj with ⟨hij, hb⟩ | ⟨hb, hi⟩
    · subst hb
      fin_cases b₁
      · exact hAadj i j hij
      · obtain ⟨x, hx, y, hy, h⟩ := hB₀adj i j hij
        exact ⟨x, Or.inl hx, y, Or.inl hy, h⟩
    · subst hi
      have h1 : G.Adj (u i) ((P i)[1]'(by have := hlen2 i; omega)) := by
        have := List.isChain_iff_getElem.mp (hP i).2.2.1 0 (by have := hlen2 i; omega)
        simpa [u, List.head_eq_getElem_zero (hP i).1] using this
      have hmem1 : (P i)[1]'(by have := hlen2 i; omega) ∈ tailSet i := by
        have h0 : (0 : ℕ) < (P i).tail.length := by simp; have := hlen2 i; omega
        have hget : (P i).tail[0]'h0 = (P i)[1]'(by have := hlen2 i; omega) := List.getElem_tail h0
        exact hget ▸ List.getElem_mem h0
      fin_cases b₁ <;> fin_cases b₂
      · exact (hb rfl).elim
      · exact ⟨u i, (hA i).1, (P i)[1]'(by have := hlen2 i; omega), Or.inr hmem1, h1⟩
      · exact ⟨(P i)[1]'(by have := hlen2 i; omega), Or.inr hmem1, u i, (hA i).1, h1.symm⟩
      · exact (hb rfl).elim

end DisjointCyclesPrism

section BranchSets

variable {n : ℕ} {G : SimpleGraph (Fin n)} {X Y Z : Set (Fin n)}

private def Touch (G : SimpleGraph (Fin n)) (X Y : Set (Fin n)) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

private lemma Touch.symm (h : Touch G X Y) : Touch G Y X := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨y,hy,x,hx,e.symm⟩

private lemma triSets (dxy : Disjoint X Y) (dyz : Disjoint Y Z) (dzx : Disjoint Z X)
    (cx : (G.induce X).Connected) (cy : (G.induce Y).Connected) (cz : (G.induce Z).Connected)
    (a : Touch G X Y) (b : Touch G Y Z) (c : Touch G Z X) :
    ∃ C : SimpleCycle G, (C.vset : Set (Fin n)) ⊆ X ∪ Y ∪ Z := by
  obtain ⟨x,hx,y,hy,e⟩ := a
  obtain ⟨y',hy',z,hz,f⟩ := b
  obtain ⟨z',hz',x',hx',g⟩ := c
  exact cycle_of_three_sets dxy dyz dzx cx cy cz hx hx' hy hy' hz hz' e f g

private lemma oneConn (G : SimpleGraph (Fin n)) (a : Fin n) :
    (G.induce ({a} : Set (Fin n))).Connected := by
  let : Nonempty ↥({a} : Set (Fin n)) := ⟨⟨a,rfl⟩⟩
  exact ⟨fun x y => by rw [Subsingleton.elim x y]⟩

private lemma crossing {D : Set (Fin n)} (hc : (G.induce D).Connected) (X : Set (Fin n))
    {x y : Fin n} (hx : x ∈ D) (hy : y ∈ D) (h : x ∈ X) (k : y ∉ X) :
    ∃ u ∈ X, ∃ v ∈ D, v ∉ X ∧ G.Adj u v := by
  by_contra hn
  have step : ∀ t : D, (G.induce D).Reachable ⟨x,hx⟩ t → t.val ∈ X := by
    intro t ht
    rw [reachable_iff_reflTransGen] at ht
    induction ht with
    | refl => exact h
    | @tail u v _ huv ih =>
      by_contra hv
      exact hn ⟨u,ih,v,v.property,hv,huv⟩
  exact k (step ⟨y,hy⟩ (hc _ _))

private lemma growInside {ι : Type} [Nonempty ι] {D : Set (Fin n)} (hD : (G.induce D).Connected)
    (f : ι → Set (Fin n)) (hs : ∀ i, f i ⊆ D) (hc : ∀ i, (G.induce (f i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    ∃ g : ι → Set (Fin n), (∀ i, f i ⊆ g i) ∧ (∀ i, (G.induce (g i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧ (⋃ i, g i) = D := by
  classical
  let P : Set (Set (Fin n)) := {W | W ⊆ D ∧ ∃ g : ι → Set (Fin n), (∀ i, f i ⊆ g i) ∧
    (∀ i, (G.induce (g i)).Connected) ∧ (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧ (⋃ i, g i) = W}
  have hp : P.Nonempty := ⟨_, Set.iUnion_subset hs, f, fun _ => Set.Subset.rfl, hc, hd, rfl⟩
  obtain ⟨W, ⟨hw, g, hfg, cg, dg, rfl⟩, hm⟩ :=
    Set.exists_max_image P Set.ncard (Set.toFinite _) hp
  refine ⟨g,hfg,cg,dg,Set.Subset.antisymm hw ?_⟩
  intro z hz
  by_contra hn
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a,ha⟩ := (Set.nonempty_coe_sort.mp (cg i).nonempty)
  obtain ⟨u,hu,v,hv,hvn,e⟩ := crossing hD (⋃ j, g j) (hw (Set.mem_iUnion.mpr ⟨i,ha⟩)) hz
    (Set.mem_iUnion.mpr ⟨i,ha⟩) hn
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hu
  let r := fun j => if j = k then g j ∪ {v} else g j
  have sub : ∀ j, g j ⊆ r j := by intro j; unfold r; split <;> grind
  have ne : ∀ j, v ∉ g j := fun j h => hvn (Set.mem_iUnion.mpr ⟨j,h⟩)
  have gt : (⋃ j, g j) ⊂ (⋃ j, r j) := by
    refine ⟨Set.iUnion_mono sub, fun h => hvn (h (Set.mem_iUnion.mpr ⟨k,?_⟩))⟩
    simp [r]
  apply (Set.ncard_lt_ncard gt).not_ge
  apply hm
  refine ⟨Set.iUnion_subset fun j => ?_, r, fun j => (hfg j).trans (sub j), ?_, ?_, rfl⟩
  · have : g j ⊆ D := (Set.subset_iUnion g j).trans hw
    unfold r
    split
    · exact Set.union_subset this (Set.singleton_subset_iff.mpr hv)
    · exact this
  · intro j
    by_cases hj : j = k
    · subst j
      rw [show r k = g k ∪ {v} from if_pos rfl]
      exact connected_induce_union (cg k).preconnected (oneConn G v).preconnected hk rfl e
    · rw [show r j = g j from if_neg hj]; exact cg j
  · intro j l hjl
    have h := dg j l hjl
    by_cases hj : j = k
    · subst j
      simpa [r,Ne.symm hjl] using Disjoint.union_left h
        (show Disjoint ({v} : Set (Fin n)) (g l) by simp [ne])
    by_cases hl : l = k
    · subst l
      simpa [r,hj] using Disjoint.union_right h
        (show Disjoint (g j) ({v} : Set (Fin n)) by simp [ne])
    simpa [r,hj,hl] using h

private lemma growCover {ι : Type} [Nonempty ι] (h3 : IsThreeConnected G)
    (f : ι → Set (Fin n)) (hc : ∀ i, (G.induce (f i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    ∃ g : ι → Set (Fin n), (∀ i, f i ⊆ g i) ∧ (∀ i, (G.induce (g i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧ ∀ x, ∃ i, x ∈ g i := by
  have h := h3.2 ∅ (by simp)
  rw [show ((↑(∅ : Finset (Fin n)) : Set (Fin n))ᶜ) = Set.univ by ext; simp] at h
  obtain ⟨g,hs,c,d,e⟩ := growInside h f (fun _ => Set.subset_univ _) hc hd
  exact ⟨g,hs,c,d,fun x => Set.mem_iUnion.mp (e.symm ▸ Set.mem_univ x : x ∈ ⋃ i, g i)⟩

private lemma splitSet (hc : (G.induce X).Connected) {x y : Fin n} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    ∃ U V : Set (Fin n), U ∪ V = X ∧ Disjoint U V ∧ (G.induce U).Connected ∧
      (G.induce V).Connected ∧ x ∈ U ∧ y ∈ V ∧ Touch G U V := by
  let f : Bool → Set (Fin n) := fun i => if i then {x} else {y}
  have cf : ∀ i, (G.induce (f i)).Connected := by
    intro i; cases i <;> exact oneConn _ _
  have df : ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
    intro i j h; cases i <;> cases j <;> simp_all [f, Ne.symm hne]
  obtain ⟨g,hs,c,d,e⟩ := growInside hc f (by intro i; cases i <;> simp [f,hx,hy]) cf df
  have eq : g true ∪ g false = X := by
    rw [← e]
    ext t
    simp [Bool.exists_bool, or_comm]
  have a : x ∈ g true := hs true rfl
  have b : y ∈ g false := hs false rfl
  have dj := d true false (by decide)
  obtain ⟨u,hu,v,hv,hvn,e'⟩ := crossing hc (g true) hx hy a
    (fun h => Set.disjoint_left.mp dj h b)
  rw [← eq] at hv
  exact ⟨_,_,eq,dj,c _,c _,a,b,u,hu,v,hv.resolve_left hvn,e'⟩

private lemma thirdNeighbor (h3 : IsThreeConnected G) (hx : X.Nonempty) (hsize : 3 ≤ Xᶜ.ncard)
    (a b : Fin n) (ha : a ∉ X) (hb : b ∉ X) :
    ∃ x ∈ X, ∃ y ∉ X, G.Adj x y ∧ y ≠ a ∧ y ≠ b := by
  have lt : ({a,b} : Set (Fin n)).ncard < Xᶜ.ncard := by
    have := Set.ncard_insert_le a ({b} : Set (Fin n))
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨y,hy,hn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard lt
  obtain ⟨x,hx⟩ := hx
  have hs : ({a,b} : Finset (Fin n)).card ≤ 2 := by
    exact (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨u,hu,v,hv,k,e⟩ := crossing (h3.2 _ hs) X (x := x) (y := y)
    (by simp; grind) (by simpa using hn) hx hy
  simp at hv
  exact ⟨u,hu,v,k,e,hv⟩

end BranchSets

section Five
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Deleting one edge from a complete graph of order at least five leaves it
three-connected. Any three surviving vertices include a universal vertex. -/
private lemma complete_not_minimal (hn : 5 ≤ n) (hall : ∀ a b, a ≠ b → G.Adj a b)
    (hm : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H) : False := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun t => h.2.2 t.symm, fun t => h.2.1 t.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  apply hm H (lt_of_le_not_ge (fun {x y} h => hall x y h.1)
    (fun h => (h (hall _ _ hab)).2.1 ⟨rfl, rfl⟩))
  refine ⟨by omega, fun S hS => ?_⟩
  have hcard : (insert a (insert b S)).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_insert_le a (insert b S)
    have := card_insert_le b S
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert, not_or] at hc
  let V := (S : Set (Fin n))ᶜ
  let z : V := ⟨c, hc.2.2⟩
  have : Nonempty V := ⟨z⟩
  have to_z : ∀ x : V, (H.induce V).Reachable x z := by
    intro x
    by_cases h : x.1 = c
    · have hx : x = z := Subtype.ext h
      rw [hx]
    · exact Adj.reachable (G := H.induce V) (u := x) (v := z)
        ⟨h, fun t => hc.2.1 t.2, fun t => hc.1 t.2⟩
  exact ⟨fun x y => (to_z x).trans (to_z y).symm⟩

/-- Three of five branches can be chosen away from any specified two. -/
private lemma five_avoids (f : Fin 5 → Set (Fin n))
    (hc : ∀ i, (G.induce (f i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (he : ∀ i j, i ≠ j → Touch G (f i) (f j)) (i j : Fin 5) :
    ∃ C : SimpleCycle G, Disjoint (C.vset : Set (Fin n)) (f i ∪ f j) := by
  have hcard : 2 < ({i, j}ᶜ : Finset (Fin 5)).card := by
    rw [card_compl, Fintype.card_fin]
    have h := card_insert_le i ({j} : Finset (Fin 5))
    rw [card_singleton] at h
    omega
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.mp hcard
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at ha hb hc'
  obtain ⟨C, hC⟩ := triSets (hd a b hab) (hd b c hbc) (hd c a hac.symm)
    (hc a) (hc b) (hc c) (he a b hab) (he b c hbc) (he c a hac.symm)
  refine ⟨C, Disjoint.mono_left hC ?_⟩
  exact ((Disjoint.union_right (hd a i ha.1) (hd a j ha.2)).union_left
    (Disjoint.union_right (hd b i hb.1) (hd b j hb.2))).union_left
    (Disjoint.union_right (hd c i hc'.1) (hd c j hc'.2))

/-- In the absence of disjoint cycles, each pair of distinct branches has
a unique joining edge. The same applies within a branch split in two. -/
private lemma unique_joining_edge
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    {X Y : Set (Fin n)} (d : Disjoint X Y)
    (cx : (G.induce X).Connected) (cy : (G.induce Y).Connected)
    (avoid : ∃ C : SimpleCycle G, Disjoint (C.vset : Set (Fin n)) (X ∪ Y))
    {x x' y y' : Fin n} (hx : x ∈ X) (hx' : x' ∈ X) (hy : y ∈ Y) (hy' : y' ∈ Y)
    (h : G.Adj x y) (h' : G.Adj x' y') : x = x' ∧ y = y' := by
  by_contra hne
  obtain ⟨C, hC⟩ := avoid
  obtain ⟨D, hD⟩ := cycle_of_two_edges_between_sets d cx cy hx hx' hy hy' h h'
    (by exact not_and_or.mp hne)
  exact nd C D (Finset.disjoint_left.mpr (fun _ ha hb =>
    Set.disjoint_left.mp hC ha (hD hb)))

/-- Each half of a split branch must reach two other branches.
Otherwise two vertices would separate it from the rest of the model. -/
private lemma five_two_neighbors (h3 : IsThreeConnected G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (f : Fin 5 → Set (Fin n)) (hc : ∀ i, (G.induce (f i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (he : ∀ i j, i ≠ j → Touch G (f i) (f j)) (hcov : ∀ x, ∃ i, x ∈ f i)
    {i : Fin 5} {X Y : Set (Fin n)} (hxy : X ∪ Y = f i) (d : Disjoint X Y)
    (cx : (G.induce X).Connected) (cy : (G.induce Y).Connected) (e : Touch G X Y) :
    ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ Touch G X (f a) ∧ Touch G X (f b) := by
  obtain ⟨C, hC⟩ := five_avoids f hc hd he i i
  rw [Set.union_self, ← hxy] at hC
  have hsz : 3 ≤ Xᶜ.ncard := by
    have hsub : (C.vset : Set (Fin n)) ⊆ Xᶜ := fun _ hu hv =>
      Set.disjoint_left.mp hC hu (Or.inl hv)
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, SimpleCycle.card_vset] at hle
    exact C.hlen.trans hle
  obtain ⟨u, hu, v, hv, huv⟩ := e
  have hvx : v ∉ X := fun h => Set.disjoint_left.mp d h hv
  have find_other : ∀ x ∈ X, ∀ y ∉ X, G.Adj x y → y ≠ v → ∃ k, i ≠ k ∧ y ∈ f k := by
    intro x hx y hy adj hne
    obtain ⟨k, hk⟩ := hcov y
    refine ⟨k, ?_, hk⟩
    rintro rfl
    rw [← hxy] at hk
    exact hne (unique_joining_edge nd d cx cy ⟨C, hC⟩ hx hu (hk.resolve_left hy) hv adj huv).2
  obtain ⟨x, hx, p, hp, exp, hpv, _⟩ :=
    thirdNeighbor h3 ⟨u, hu⟩ hsz v v hvx hvx
  obtain ⟨y, hy, q, hq, eyq, hqv, hqp⟩ :=
    thirdNeighbor h3 ⟨u, hu⟩ hsz v p hvx hp
  obtain ⟨a, hia, hpa⟩ := find_other x hx p hp exp hpv
  obtain ⟨b, hib, hqb⟩ := find_other y hy q hq eyq hqv
  refine ⟨a, b, hia, hib, ?_, ⟨x, hx, p, hpa, exp⟩, ⟨y, hy, q, hqb, eyq⟩⟩
  rintro rfl
  have sub : X ⊆ f i := hxy ▸ Set.subset_union_left
  exact hqp (unique_joining_edge nd (hd i a hia) (hc i) (hc a)
    (five_avoids f hc hd he i a) (sub hy) (sub hx) hqb hpa eyq exp).2

private lemma five_singletons (h3 : IsThreeConnected G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (f : Fin 5 → Set (Fin n)) (hc : ∀ i, (G.induce (f i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (he : ∀ i j, i ≠ j → Touch G (f i) (f j)) (hcov : ∀ x, ∃ i, x ∈ f i)
    (i : Fin 5) : (f i).Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨X, Y, hxy, d, cx, cy, _, _, e⟩ := splitSet (hc i) hx hy hne
  obtain ⟨a, b, hia, hib, hab, exa, exb⟩ :=
    five_two_neighbors h3 nd f hc hd he hcov hxy d cx cy e
  obtain ⟨r, s, hir, his, hrs, eyr, eys⟩ :=
    five_two_neighbors h3 nd f hc hd he hcov (Set.union_comm Y X |>.trans hxy) d.symm cy cx e.symm
  have sx : X ⊆ f i := by rw [← hxy]; exact Set.subset_union_left
  have sy : Y ⊆ f i := by rw [← hxy]; exact Set.subset_union_right
  have apart : ∀ j k, i ≠ j → Touch G X (f j) → Touch G Y (f k) → Disjoint (f j) (f k) := by
    intro j k hij ej ek
    apply hd
    rintro rfl
    obtain ⟨x', hx', p, hp, exp⟩ := ej
    obtain ⟨y', hy', q, hq, eyq⟩ := ek
    have heq := (unique_joining_edge nd (hd i j hij) (hc i) (hc j)
      (five_avoids f hc hd he i j) (sx hx') (sy hy') hp hq exp eyq).1
    exact Set.disjoint_left.mp d (heq ▸ hx') hy'
  have dx : ∀ j, i ≠ j → Disjoint X (f j) := fun j h => (hd i j h).mono_left sx
  have dy : ∀ j, i ≠ j → Disjoint Y (f j) := fun j h => (hd i j h).mono_left sy
  obtain ⟨C, hC⟩ := triSets (dx a hia) (hd a b hab) (dx b hib).symm cx (hc a) (hc b)
    exa (he a b hab) exb.symm
  obtain ⟨D, hD⟩ := triSets (dy r hir) (hd r s hrs) (dy s his).symm cy (hc r) (hc s)
    eyr (he r s hrs) eys.symm
  have sep : Disjoint (X ∪ f a ∪ f b) (Y ∪ f r ∪ f s) := by
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact (d.union_right (dx r hir)).union_right (dx s his)
    · exact ((dy a hia).symm.union_right (apart a r hia exa eyr)).union_right
        (apart a s hia exa eys)
    · exact ((dy b hib).symm.union_right (apart b r hib exb eyr)).union_right
        (apart b s hib exb eys)
  exact nd C D (Finset.disjoint_left.mpr (fun _ u v =>
    Set.disjoint_left.mp sep (hC u) (hD v)))

/-- A spanning five-branch clique model either splits into two disjoint
triangles or is itself a clique on five vertices. Both cases are excluded. -/
private lemma noFive {n : ℕ} (G : SimpleGraph (Fin n)) (h3 : IsThreeConnected G)
    (hm : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False) :
    ¬ HasMinor G (⊤ : SimpleGraph (Fin 5)) := by
  rintro ⟨g, hg, dg, eg⟩
  obtain ⟨f, sub, hc, hd, hcov⟩ := growCover h3 g (fun i => (hg i).2) dg
  have he : ∀ i j, i ≠ j → Touch G (f i) (f j) := by
    intro i j hij
    obtain ⟨x, hx, y, hy, e⟩ := eg i j ((top_adj i j).mpr hij)
    exact ⟨x, sub i hx, y, sub j hy, e⟩
  have hsing := five_singletons h3 nd f hc hd he hcov
  have hn : 5 ≤ n := by
    choose u hu using fun i => (hg i).1
    have inj : Function.Injective u := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (dg i j hne) (hij ▸ hu i) (hu j)
    simpa using Fintype.card_le_of_injective u inj
  apply complete_not_minimal hn _ hm
  intro x y hne
  obtain ⟨i, hi⟩ := hcov x
  obtain ⟨j, hj⟩ := hcov y
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hsing i hi hj)
  obtain ⟨a, ha, b, hb, e⟩ := he i j hij
  rw [hsing i hi ha, hsing j hj hb]
  exact e

end Five

section Collapse
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A spanning K₃,₃ minor model. The six parts may contain additional edges. -/
private structure SixModel (G : SimpleGraph (Fin n)) where
  L : Fin 3 → Set (Fin n)
  R : Fin 3 → Set (Fin n)
  cl : ∀ i, (G.induce (L i)).Connected
  cr : ∀ i, (G.induce (R i)).Connected
  dl : ∀ i j, i ≠ j → Disjoint (L i) (L j)
  dr : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  d : ∀ i j, Disjoint (L i) (R j)
  e : ∀ i j, Touch G (L i) (R j)
  cover : ∀ x, (∃ i, x ∈ L i) ∨ ∃ j, x ∈ R j

private def SixModel.flip (M : SixModel G) : SixModel G where
  L := M.R
  R := M.L
  cl := M.cr
  cr := M.cl
  dl := M.dr
  dr := M.dl
  d i j := (M.d j i).symm
  e i j := (M.e j i).symm
  cover x := (M.cover x).symm

private lemma otherIndices (i : Fin 3) : ∃ a b, a ≠ i ∧ b ≠ i ∧ a ≠ b := by
  revert i
  decide

private lemma otherIndex (i j : Fin 3) : ∃ k, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

private lemma modelSquare (M : SixModel G) (i : Fin 3) {X : Set (Fin n)}
    (cx : (G.induce X).Connected) (dx : Disjoint X (M.L i))
    (d : ∀ j, Disjoint X (M.R j)) {a b : Fin 3} (hab : a ≠ b)
    (ha : Touch G X (M.R a)) (hb : Touch G X (M.R b)) :
    ∃ C : SimpleCycle G, (C.vset : Set (Fin n)) ⊆ X ∪ M.R a ∪ M.L i ∪ M.R b := by
  obtain ⟨x,hx,u,hu,e⟩ := ha
  obtain ⟨v,hv,y,hy,f⟩ := (M.e i a).symm
  obtain ⟨z,hz,w,hw,g⟩ := M.e i b
  obtain ⟨t,ht,r,hr,h⟩ := hb.symm
  exact cycle_of_four_sets (d a) dx (d b) (M.d i a).symm (M.dr _ _ hab)
    (M.d i b) cx (M.cr a) (M.cl i) (M.cr b) hx hr hu hv hy hz hw ht e f g h

private lemma squareAvoid (M : SixModel G) (i j : Fin 3) :
    ∃ C : SimpleCycle G, Disjoint (C.vset : Set (Fin n)) (M.L i ∪ M.R j) := by
  obtain ⟨a,b,hai,hbi,hab⟩ := otherIndices i
  obtain ⟨u,v,huj,hvj,huv⟩ := otherIndices j
  obtain ⟨C,hC⟩ := modelSquare M b (M.cl a) (M.dl a b hab) (M.d a) huv (M.e a u) (M.e a v)
  refine ⟨C, Disjoint.mono_left hC ?_⟩
  exact (((Disjoint.union_right (M.dl _ _ hai) (M.d _ j)).union_left
    (Disjoint.union_right (M.d i _).symm (M.dr _ _ huj))).union_left
    (Disjoint.union_right (M.dl _ _ hbi) (M.d _ j))).union_left
    (Disjoint.union_right (M.d i _).symm (M.dr _ _ hvj))

/-- If X meets one right branch and Y meets the other two, an edge
from X to another left branch gives a triangle disjoint from a square. -/
private lemma noLeftExit (M : SixModel G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (i j : Fin 3) {X Y : Set (Fin n)}
    (sx : X ⊆ M.L i) (sy : Y ⊆ M.L i) (d : Disjoint X Y)
    (cx : (G.induce X).Connected) (cy : (G.induce Y).Connected)
    (e : Touch G X (M.R j)) (ey : ∀ k, k ≠ j → Touch G Y (M.R k))
    (l : Fin 3) (hl : l ≠ i) (el : Touch G X (M.L l)) : False := by
  obtain ⟨k,hki,hkl⟩ := otherIndex i l
  obtain ⟨u,v,huj,hvj,huv⟩ := otherIndices j
  obtain ⟨C,hC⟩ := triSets ((M.d i j).mono_left sx) (M.d l j).symm
    ((M.dl _ _ hl).mono_right sx) cx (M.cr j) (M.cl l) e (M.e l j).symm el.symm
  obtain ⟨D,hD⟩ := modelSquare M k cy ((M.dl _ _ hki.symm).mono_left sy)
    (fun a => (M.d i a).mono_left sy) huv (ey _ huj) (ey _ hvj)
  have right : ∀ a, a ≠ j → Disjoint (M.R a) (X ∪ M.R j ∪ M.L l) := by
    intro a ha
    exact (Disjoint.union_right ((M.d i a).symm.mono_right sx) (M.dr _ _ ha)).union_right
      (M.d l a).symm
  have left : Disjoint (M.L k) (X ∪ M.R j ∪ M.L l) :=
    (Disjoint.union_right ((M.dl _ _ hki).mono_right sx) (M.d k j)).union_right (M.dl _ _ hkl)
  have dy : Disjoint Y (X ∪ M.R j ∪ M.L l) :=
    (Disjoint.union_right d.symm ((M.d i j).mono_left sy)).union_right
      ((M.dl _ _ hl.symm).mono_left sy)
  exact nd D C (Finset.disjoint_coe.mp
    ((((dy.union_left (right u huj)).union_left left).union_left (right v hvj)).mono hD hC))

/-- There can be no 1+2 split of the three selected edges leaving a branch.
Only two vertices could connect the first piece to the rest of the graph. -/
private lemma noSplit (M : SixModel G) (h3 : IsThreeConnected G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (i j : Fin 3) {X Y : Set (Fin n)} (hxy : X ∪ Y = M.L i) (d : Disjoint X Y)
    (cx : (G.induce X).Connected) (cy : (G.induce Y).Connected) (t : Touch G X Y)
    (e : Touch G X (M.R j)) (ey : ∀ k, k ≠ j → Touch G Y (M.R k)) : False := by
  have sx : X ⊆ M.L i := hxy ▸ Set.subset_union_left
  have sy : Y ⊆ M.L i := hxy ▸ Set.subset_union_right
  obtain ⟨C,hC⟩ := squareAvoid M i j
  have havoid : Disjoint (C.vset : Set (Fin n)) (X ∪ Y) := by
    rw [hxy]
    exact hC.mono_right Set.subset_union_left
  have hsize : 3 ≤ Xᶜ.ncard := by
    have hsub : (C.vset : Set (Fin n)) ⊆ Xᶜ := fun _ hu hv =>
      Set.disjoint_left.mp havoid hu (Or.inl hv)
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, SimpleCycle.card_vset] at hle
    exact C.hlen.trans hle
  obtain ⟨x,hx,y,hy,h⟩ := t
  obtain ⟨a,ha,b,hb,p⟩ := e
  obtain ⟨u,hu,v,hv,q,hvy,hvb⟩ := thirdNeighbor h3 ⟨x,hx⟩ hsize y b
    (fun z => Set.disjoint_left.mp d z hy) (fun z => Set.disjoint_left.mp (M.d i j) (sx z) hb)
  rcases M.cover v with ⟨l,hl⟩ | ⟨k,hk⟩
  · by_cases li : l = i
    · subst l
      rw [← hxy] at hl
      exact hvy (unique_joining_edge nd d cx cy ⟨C,havoid⟩ hu hx (hl.resolve_left hv) hy q h).2
    · exact noLeftExit M nd i j sx sy d cx cy ⟨a,ha,b,hb,p⟩ ey l li ⟨u,hu,v,hl,q⟩
  · by_cases kj : k = j
    · subst k
      exact hvb (unique_joining_edge nd (M.d i j) (M.cl i) (M.cr j) (squareAvoid M i j) (sx hu) (sx ha) hk hb q p).2
    obtain ⟨w,hw,r,hr,s⟩ := ey _ kj
    have eq := (unique_joining_edge nd (M.d i k) (M.cl i) (M.cr k) (squareAvoid M i k) (sx hu) (sy hw) hk hr q s).1
    exact Set.disjoint_left.mp d (eq ▸ hu) hw

private lemma exhaustThree (a b c : Fin 3) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (k : Fin 3) (h : k ≠ a) : k = b ∨ k = c := by
  omega

private lemma sameEndpoint (M : SixModel G) (h3 : IsThreeConnected G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (i : Fin 3) (x y : Fin 3 → Fin n) (hx : ∀ j, x j ∈ M.L i)
    (hy : ∀ j, y j ∈ M.R j) (e : ∀ j, G.Adj (x j) (y j)) (a b : Fin 3) :
    x a = x b := by
  by_contra hne
  have hab : a ≠ b := fun h => hne (congrArg x h)
  obtain ⟨X,Y,hxy,d,cx,cy,ha,hb,t⟩ := splitSet (M.cl i) (hx a) (hx b) hne
  obtain ⟨c,ca,cb⟩ := otherIndex a b
  have hc := hx c
  rw [← hxy] at hc
  rcases hc with u | v
  · apply noSplit M h3 nd i b ((Set.union_comm Y X).trans hxy) d.symm cy cx t.symm
      ⟨_,hb,_,hy b,e b⟩
    intro k hk
    rcases exhaustThree b a c hab.symm cb ca k hk with rfl | rfl
    · exact ⟨_,ha,_,hy _,e _⟩
    · exact ⟨_,u,_,hy _,e _⟩
  · apply noSplit M h3 nd i a hxy d cx cy t ⟨_,ha,_,hy a,e a⟩
    intro k hk
    rcases exhaustThree a b c hab ca cb k hk with rfl | rfl
    · exact ⟨_,hb,_,hy _,e _⟩
    · exact ⟨_,v,_,hy _,e _⟩

/-- Grow the model to cover the graph, retaining the original nine edges.
The common endpoints therefore belong to the original branch sets. -/
private lemma collapseSix (G : SimpleGraph (Fin n)) (h3 : IsThreeConnected G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (F H : Fin 3 → Set (Fin n))
    (cf : ∀ i, (G.induce (F i)).Connected) (ch : ∀ i, (G.induce (H i)).Connected)
    (df : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (dh : ∀ i j, i ≠ j → Disjoint (H i) (H j))
    (d : ∀ i j, Disjoint (F i) (H j)) (t : ∀ i j, Touch G (F i) (H j)) :
    ∃ a b : Fin 3 → Fin n, (∀ i, a i ∈ F i) ∧ (∀ i, b i ∈ H i) ∧ ∀ i j, G.Adj (a i) (b j) := by
  let f : Fin 3 ⊕ Fin 3 → Set (Fin n) := Sum.elim F H
  have hc : ∀ k, (G.induce (f k)).Connected := by
    rintro (i|i)
    · exact cf i
    · exact ch i
  have hd : ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
    rintro (i|i) (j|j) h
    · exact df _ _ (fun e => h (congrArg Sum.inl e))
    · exact d i j
    · exact (d j i).symm
    · exact dh _ _ (fun e => h (congrArg Sum.inr e))
  obtain ⟨g,sub,cg,dg,cover⟩ := growCover h3 f hc hd
  have edge : ∀ i j, ∃ x ∈ F i, ∃ y ∈ H j, G.Adj x y := t
  choose x hx y hy e using edge
  have lx : ∀ i j, x i j ∈ g (.inl i) := fun i j => sub _ (hx i j)
  have ry : ∀ i j, y i j ∈ g (.inr j) := fun i j => sub _ (hy i j)
  let M : SixModel G := {
    L := fun i => g (.inl i)
    R := fun j => g (.inr j)
    cl := fun _ => cg _
    cr := fun _ => cg _
    dl := fun _ _ h => dg _ _ (by simpa using h)
    dr := fun _ _ h => dg _ _ (by simpa using h)
    d := fun _ _ => dg _ _ (by simp)
    e := fun i j => ⟨_,lx i j,_,ry i j,e i j⟩
    cover := by
      intro v
      obtain ⟨i|j,h⟩ := cover v
      · exact Or.inl ⟨_,h⟩
      · exact Or.inr ⟨_,h⟩ }
  refine ⟨fun i => x i 0, fun j => y 0 j, fun i => hx i 0, fun j => hy 0 j, ?_⟩
  intro i j
  have eqx := sameEndpoint M h3 nd i (x i) (y i) (lx i) (ry i) (e i) 0 j
  have eqy := sameEndpoint M.flip h3 nd j (fun k => y k j) (fun k => x k j)
    (fun k => ry k j) (fun k => lx k j) (fun k => (e k j).symm) 0 i
  change G.Adj (x i 0) (y 0 j)
  change y 0 j = y i j at eqy
  rw [eqx,eqy]
  exact e i j

private lemma actualK33 (G : SimpleGraph (Fin n)) (h3 : IsThreeConnected G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False) (h : HasMinor G K33) :
    ∃ a b : Fin 3 → Fin n, Function.Injective a ∧ Function.Injective b ∧
      ∀ i j, G.Adj (a i) (b j) := by
  obtain ⟨f,c,d,e⟩ := h
  let l : Fin 3 → Fin 6 := fun i => ⟨i.val, by omega⟩
  let r : Fin 3 → Fin 6 := fun j => ⟨j.val + 3, by omega⟩
  have dl : ∀ i j, i ≠ j → Disjoint (f (l i)) (f (l j)) := by
    intro i j hij
    apply d
    exact fun h => hij (Fin.ext (congrArg (@Fin.val 6) h))
  have dr : ∀ i j, i ≠ j → Disjoint (f (r i)) (f (r j)) := by
    intro i j hij
    apply d
    exact fun h => hij (Fin.ext (Nat.add_right_cancel (congrArg (@Fin.val 6) h)))
  have edges : ∀ i j, K33.Adj (l i) (r j) := by
    intro i j
    simp [K33, SimpleGraph.fromRel, l, r]
    omega
  obtain ⟨a,b,ha,hb,t⟩ := collapseSix G h3 nd (fun i => f (l i)) (fun j => f (r j))
    (fun _ => (c _).2) (fun _ => (c _).2) dl dr (fun i j => d _ _ (edges i j).ne)
    (fun i j => e _ _ (edges i j))
  refine ⟨a,b,?_,?_,t⟩
  · intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (dl i j hn) (h ▸ ha i) (ha j)
  · intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (dr i j hn) (h ▸ hb i) (hb j)

end Collapse

section ExtendBipartite
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} {X : Set (Fin n)}

private lemma bipDisjoint (e : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ ha hb => (e _ ha _ hb).ne rfl

private lemma bipSquare (e : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    ∃ C : SimpleCycle G, ∀ z ∈ C.vset, z ∈ A ∨ z ∈ B := by
  obtain ⟨a, c, ha', hc, hac⟩ := Finset.one_lt_card_iff.mp ha
  obtain ⟨b, d, hb', hd, hbd⟩ := Finset.one_lt_card_iff.mp hb
  have ab := e _ ha' _ hb'
  have cb := e _ hc _ hb'
  have cd := e _ hc _ hd
  have ad := e _ ha' _ hd
  obtain ⟨C, hC⟩ := cycle_of_four_sets
    (Set.disjoint_singleton.mpr ab.ne) (Set.disjoint_singleton.mpr hac)
    (Set.disjoint_singleton.mpr ad.ne) (Set.disjoint_singleton.mpr cb.symm.ne)
    (Set.disjoint_singleton.mpr hbd) (Set.disjoint_singleton.mpr cd.ne)
    (oneConn G _) (oneConn G _) (oneConn G _) (oneConn G _)
    rfl rfl rfl rfl rfl rfl rfl rfl ab cb.symm cd ad.symm
  refine ⟨C, fun z hz => ?_⟩
  have hm := hC hz
  simp only [Set.mem_union, Set.mem_singleton_iff] at hm
  rcases hm with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl ha'
  · exact Or.inr hb'
  · exact Or.inl hc
  · exact Or.inr hd

/-- Any cycle outside all but a short list of vertices on each side leaves a disjoint square. -/
private lemma bipConflict (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (e : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (C : SimpleCycle G) (U V : Finset (Fin n))
    (hu : U.card + 2 ≤ A.card) (hv : V.card + 2 ≤ B.card)
    (h : ∀ z ∈ C.vset, (z ∈ A → z ∈ U) ∧ (z ∈ B → z ∈ V)) : False := by
  have ha : 2 ≤ (A \ U).card := (show 2 ≤ A.card - U.card by omega).trans (le_card_sdiff _ _)
  have hb : 2 ≤ (B \ V).card := (show 2 ≤ B.card - V.card by omega).trans (le_card_sdiff _ _)
  obtain ⟨D, hD⟩ := bipSquare (G := G) (A := A \ U) (B := B \ V)
    (fun _ ha' _ hb' => e _ (mem_sdiff.mp ha').1 _ (mem_sdiff.mp hb').1) ha hb
  apply nd C D
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  rcases hD z hz' with hm | hm
  · exact (mem_sdiff.mp hm).2 ((h z hz).1 (mem_sdiff.mp hm).1)
  · exact (mem_sdiff.mp hm).2 ((h z hz).2 (mem_sdiff.mp hm).1)

/-- An outside component cannot touch both sides. -/
private lemma bipNoMixed (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (e : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (cx : (G.induce X).Connected)
    (xa : ∀ a ∈ A, a ∉ X) (xb : ∀ b ∈ B, b ∉ X)
    {a b : Fin n} (ha' : a ∈ A) (hb' : b ∈ B)
    (ta : Touch G X {a}) (tb : Touch G X {b}) : False := by
  have ab := e a ha' b hb'
  obtain ⟨C, hC⟩ := triSets (Set.disjoint_singleton_right.mpr (xa _ ha'))
    (Set.disjoint_singleton.mpr ab.ne) (Set.disjoint_singleton_left.mpr (xb _ hb'))
    cx (oneConn _ _) (oneConn _ _) ta ⟨a, rfl, b, rfl, ab⟩ tb.symm
  apply bipConflict nd e C {a} {b} (by simpa using ha) (by simpa using hb)
  intro z hz
  have hm := hC hz
  simp only [Set.mem_union, Set.mem_singleton_iff] at hm
  have d := Finset.disjoint_left.mp (bipDisjoint e)
  rcases hm with (hm | rfl) | rfl
  · exact ⟨fun h => (xa _ h hm).elim, fun h => (xb _ h hm).elim⟩
  · exact ⟨fun _ => mem_singleton_self _, fun h => (d ha' h).elim⟩
  · exact ⟨fun h => (d h hb').elim, fun _ => mem_singleton_self _⟩

/-- Two contacts on the same side force that side to have only three vertices. -/
private lemma bipCard (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (e : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (cx : (G.induce X).Connected)
    (xa : ∀ a ∈ A, a ∉ X) (xb : ∀ b ∈ B, b ∉ X)
    {a c : Fin n} (ha' : a ∈ A) (hc : c ∈ A) (hac : a ≠ c)
    (ta : Touch G X {a}) (tc : Touch G X {c}) : A.card = 3 := by
  by_contra hne
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have ab := e a ha' b hb'
  have cb := e c hc b hb'
  obtain ⟨x, hx, u, hu, ex⟩ := ta
  change u = a at hu
  subst u
  obtain ⟨y, hy, v, hv, ey⟩ := tc
  change v = c at hv
  subst v
  obtain ⟨C, hC⟩ := cycle_of_four_sets
    (Set.disjoint_singleton_right.mpr (xa _ ha'))
    (Set.disjoint_singleton_right.mpr (xb _ hb'))
    (Set.disjoint_singleton_right.mpr (xa _ hc))
    (Set.disjoint_singleton.mpr ab.ne) (Set.disjoint_singleton.mpr hac)
    (Set.disjoint_singleton.mpr cb.symm.ne)
    cx (oneConn G _) (oneConn G _) (oneConn G _)
    hx hy rfl rfl rfl rfl rfl rfl ex ab cb.symm ey.symm
  apply bipConflict nd e C {a,c} {b} (by have : ({a,c} : Finset (Fin n)).card ≤ 2 := card_le_two; omega)
    (by simpa using hb)
  intro z hz
  have hm := hC hz
  simp only [Set.mem_union, Set.mem_singleton_iff] at hm
  have d := Finset.disjoint_left.mp (bipDisjoint e)
  rcases hm with ((hm | rfl) | rfl) | rfl
  · exact ⟨fun h => (xa _ h hm).elim, fun h => (xb _ h hm).elim⟩
  · exact ⟨fun _ => mem_insert_self _ _, fun h => (d ha' h).elim⟩
  · exact ⟨fun h => (d h hb').elim, fun _ => mem_singleton_self _⟩
  · exact ⟨fun _ => mem_insert_of_mem (mem_singleton_self _), fun h => (d hc h).elim⟩



/-- A maximal connected set in the complement can only have outside neighbours
in the given bipartite graph. -/
private lemma bipComponent (G : SimpleGraph (Fin n)) {z : Fin n} (ha : z ∉ A) (hb : z ∉ B) :
    ∃ X : Set (Fin n), X.Nonempty ∧ (G.induce X).Connected ∧
      (∀ a ∈ A, a ∉ X) ∧ (∀ b ∈ B, b ∉ X) ∧
      ∀ y ∉ X, Touch G X {y} → y ∈ A ∨ y ∈ B := by
  let P : Set (Set (Fin n)) := {X | (G.induce X).Connected ∧
    (∀ a ∈ A, a ∉ X) ∧ (∀ b ∈ B, b ∉ X)}
  have hp : P.Nonempty := ⟨{z}, oneConn G z, by simpa, by simpa⟩
  obtain ⟨X, ⟨cx, xa, xb⟩, hm⟩ := (Set.toFinite P).exists_maximal hp
  refine ⟨X, Set.nonempty_coe_sort.mp cx.nonempty, cx, xa, xb, ?_⟩
  rintro y hy ⟨x, hx, y', hy', e⟩
  change y' = y at hy'
  subst y'
  by_contra! hn
  have hconn : (G.induce (X ∪ {y})).Connected :=
    connected_induce_union cx.preconnected (oneConn G y).preconnected hx rfl e
  have hs : X ∪ {y} ∈ P := by
    refine ⟨hconn, ?_, ?_⟩
    · rintro a h (hx' | hy')
      · exact xa _ h hx'
      · exact hn.1 ((Set.mem_singleton_iff.mp hy') ▸ h)
    · rintro b h (hx' | hy')
      · exact xb _ h hx'
      · exact hn.2 ((Set.mem_singleton_iff.mp hy') ▸ h)
  exact hy (hm hs Set.subset_union_left (Or.inr rfl))

/-- If all contacts of a component are in `A`, there are three of them by
3-connectivity. The component and two vertices of `B` form one side of a
minor model, so the collapse lemma gives a new common neighbour. -/
private lemma bipAdd (h3 : IsThreeConnected G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (collapse : ∀ (F H : Fin 3 → Set (Fin n)),
      (∀ i, (G.induce (F i)).Connected) → (∀ i, (G.induce (H i)).Connected) →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i j, i ≠ j → Disjoint (H i) (H j)) →
      (∀ i j, Disjoint (F i) (H j)) → (∀ i j, Touch G (F i) (H j)) →
      ∃ a b : Fin 3 → Fin n, (∀ i, a i ∈ F i) ∧ (∀ i, b i ∈ H i) ∧ ∀ i j, G.Adj (a i) (b j))
    (e : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (nx : X.Nonempty) (cx : (G.induce X).Connected)
    (xa : ∀ a ∈ A, a ∉ X) (xb : ∀ b ∈ B, b ∉ X)
    (loc : ∀ y ∉ X, Touch G X {y} → y ∈ A) :
    ∃ z ∈ X, ∀ a ∈ A, G.Adj a z := by
  have sz : 3 ≤ Xᶜ.ncard := by
    have sub : (A : Set (Fin n)) ⊆ Xᶜ := fun z hz => xa _ hz
    apply le_trans _ (Set.ncard_le_ncard sub)
    rwa [Set.ncard_coe_finset]
  have next (u v : Fin n) (hu : u ∈ A) (hv : v ∈ A) :
      ∃ w ∈ A, Touch G X {w} ∧ w ≠ u ∧ w ≠ v := by
    obtain ⟨x, hx, w, hw, h, hwu, hwv⟩ := thirdNeighbor h3 nx sz u v (xa _ hu) (xa _ hv)
    have t : Touch G X {w} := ⟨x, hx, w, rfl, h⟩
    exact ⟨w, loc w hw t, t, hwu, hwv⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨a, ha', ta, _, _⟩ := next u u hu hu
  obtain ⟨c, hc, tc, hca, _⟩ := next a a ha' ha'
  obtain ⟨d, hd, td, hda, hdc⟩ := next a c ha' hc
  have asz := bipCard nd e ha hb cx xa xb ha' hc hca.symm ta tc
  have eq : ({a,c,d} : Finset (Fin n)) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ha'
      · exact hc
      · exact hd
    · rw [asz, Finset.card_eq_three.mpr ⟨a,c,d,hca.symm,hda.symm,hdc.symm,rfl⟩]
  have all (v) (hv : v ∈ A) : Touch G X {v} := by
    rw [← eq, mem_insert, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ta
    · exact tc
    · exact td
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans asz)).symm
  obtain ⟨b, b', hb', hb'', hbb'⟩ := one_lt_card_iff.mp (show 1 < B.card by omega)
  let F : Fin 3 → Set (Fin n) := fun i => {(f i).1}
  let H : Fin 3 → Set (Fin n) := ![X, {b}, {b'}]
  have cF : ∀ i, (G.induce (F i)).Connected := fun _ => oneConn _ _
  have cH : ∀ i, (G.induce (H i)).Connected := by
    intro i
    fin_cases i
    · exact cx
    · exact oneConn _ _
    · exact oneConn _ _
  have dF : ∀ i j, i ≠ j → Disjoint (F i) (F j) :=
    fun _ _ h => Set.disjoint_singleton.mpr (fun he => h (f.injective (Subtype.ext he)))
  have dH : ∀ i j, i ≠ j → Disjoint (H i) (H j) := by
    intro i j hij
    have h1 : Disjoint X {b} := Set.disjoint_singleton_right.mpr (xb _ hb')
    have h2 : Disjoint X {b'} := Set.disjoint_singleton_right.mpr (xb _ hb'')
    have h3' : Disjoint ({b} : Set (Fin n)) {b'} := Set.disjoint_singleton.mpr hbb'
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm |
        exact h3' | exact h3'.symm
  have d : ∀ i j, Disjoint (F i) (H j) := by
    intro i j
    fin_cases j
    · exact Set.disjoint_singleton_left.mpr (xa _ (f i).2)
    · exact Set.disjoint_singleton.mpr (e _ (f i).2 _ hb').ne
    · exact Set.disjoint_singleton.mpr (e _ (f i).2 _ hb'').ne
  have t : ∀ i j, Touch G (F i) (H j) := by
    intro i j
    fin_cases j
    · exact (all _ (f i).2).symm
    · exact ⟨_, rfl, b, rfl, e _ (f i).2 _ hb'⟩
    · exact ⟨_, rfl, b', rfl, e _ (f i).2 _ hb''⟩
  obtain ⟨s, r, hs, hr, hed⟩ := collapse F H cF cH dF dH d t
  refine ⟨r 0, hr 0, fun a ha' => ?_⟩
  obtain ⟨i, hi⟩ := f.surjective ⟨a, ha'⟩
  have heq : s i = (f i).1 := hs i
  simpa only [heq, hi] using hed i 0


/-- If the other side has four vertices, treating one of them as an outside
component shows that this side has exactly three. -/
private lemma bipSmallSide (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (e : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (ha : 3 ≤ A.card) (hb : 4 ≤ B.card) :
    A.card = 3 := by
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨a, c, ha', hc, hac⟩ := one_lt_card_iff.mp (show 1 < A.card by omega)
  have he : ∀ a ∈ A, ∀ v ∈ B.erase b, G.Adj a v :=
    fun _ hu _ hv => e _ hu _ (mem_erase.mp hv).2
  have hsz : 3 ≤ (B.erase b).card := by rw [card_erase_of_mem hb']; omega
  exact bipCard nd he ha hsz (oneConn G b) (fun _ h => (e _ h b hb').ne)
    (fun _ h => (mem_erase.mp h).1) ha' hc hac
    ⟨b, rfl, a, rfl, (e _ ha' _ hb').symm⟩ ⟨b, rfl, c, rfl, (e _ hc _ hb').symm⟩

/-- Enlarge a copy of `K₃,₃` to a maximal complete bipartite subgraph.
Any component left outside it would supply another vertex for one side. -/
private lemma extendBip {n : ℕ} (G : SimpleGraph (Fin n)) (h3 : IsThreeConnected G)
    (nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False)
    (collapse : ∀ (F H : Fin 3 → Set (Fin n)),
      (∀ i, (G.induce (F i)).Connected) → (∀ i, (G.induce (H i)).Connected) →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i j, i ≠ j → Disjoint (H i) (H j)) →
      (∀ i j, Disjoint (F i) (H j)) → (∀ i j, Touch G (F i) (H j)) →
      ∃ a b : Fin 3 → Fin n, (∀ i, a i ∈ F i) ∧ (∀ i, b i ∈ H i) ∧ ∀ i j, G.Adj (a i) (b j))
    (a b : Fin 3 → Fin n) (ia : Function.Injective a) (ib : Function.Injective b)
    (he : ∀ i j, G.Adj (a i) (b j)) :
    6 ≤ n ∧ ∃ A : Finset (Fin n), A.card = 3 ∧ ∀ a ∈ A, ∀ b ∉ A, G.Adj a b := by
  let P : Set (Finset (Fin n) × Finset (Fin n)) :=
    {p | 3 ≤ p.1.card ∧ 3 ≤ p.2.card ∧ ∀ u ∈ p.1, ∀ v ∈ p.2, G.Adj u v}
  have hp : P.Nonempty := by
    refine ⟨(univ.image a, univ.image b), ?_, ?_, ?_⟩
    · simp [Finset.card_image_of_injective _ ia]
    · simp [Finset.card_image_of_injective _ ib]
    · intro u hu v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      exact he i j
  obtain ⟨⟨A,B⟩, ⟨ha, hb, e⟩, hm⟩ := (Set.toFinite P).exists_maximal hp
  change 3 ≤ A.card at ha
  change 3 ≤ B.card at hb
  change ∀ u ∈ A, ∀ v ∈ B, G.Adj u v at e
  have e' : ∀ v ∈ B, ∀ u ∈ A, G.Adj v u := fun _ hv _ hu => (e _ hu _ hv).symm
  have cover (z : Fin n) : z ∈ A ∨ z ∈ B := by
    by_contra! hn
    obtain ⟨X, nx, cx, xa, xb, loc⟩ := bipComponent G hn.1 hn.2
    by_cases h : ∃ v ∈ B, Touch G X {v}
    · obtain ⟨v, hv, tv⟩ := h
      have side : ∀ u ∉ X, Touch G X {u} → u ∈ B := fun u hu tu =>
        (loc _ hu tu).resolve_left (fun h' => bipNoMixed nd e ha hb cx xa xb h' hv tu tv)
      obtain ⟨x, hx, ex⟩ := bipAdd h3 nd collapse e' hb ha nx cx xb xa side
      have ins : A ⊆ insert x A := subset_insert _ _
      have hi : (insert x A, B) ∈ P := by
        refine ⟨ha.trans (card_le_card ins), hb, ?_⟩
        intro u hu v hv
        rcases mem_insert.mp hu with rfl | hu'
        · exact (ex _ hv).symm
        · exact e _ hu' _ hv
      exact xa x ((hm hi ⟨ins, le_rfl⟩).1 (mem_insert_self _ _)) hx
    · have side : ∀ u ∉ X, Touch G X {u} → u ∈ A := fun u hu tu =>
        (loc _ hu tu).resolve_right (fun h' => h ⟨u, h', tu⟩)
      obtain ⟨x, hx, ex⟩ := bipAdd h3 nd collapse e ha hb nx cx xa xb side
      have ins : B ⊆ insert x B := subset_insert _ _
      have hi : (A, insert x B) ∈ P := by
        refine ⟨ha, hb.trans (card_le_card ins), ?_⟩
        intro u hu v hv
        rcases mem_insert.mp hv with rfl | hv'
        · exact ex _ hu
        · exact e _ hu _ hv'
      exact xb x ((hm hi ⟨le_rfl, ins⟩).2 (mem_insert_self _ _)) hx
  constructor
  · have hsize := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint (bipDisjoint e), Fintype.card_fin] at hsize
    omega
  · by_cases hs : A.card = 3
    · exact ⟨A, hs, fun u hu v hv => e _ hu _ ((cover v).resolve_left hv)⟩
    · exact ⟨B, bipSmallSide nd e' hb (by omega),
        fun u hu v hv => e' _ hu _ ((cover v).resolve_right hv)⟩

end ExtendBipartite

section Classification

/-- In a minimal graph, the spanning complete bipartite subgraph found
above is the whole graph. At least one vertex on each side survives
any deletion of at most two vertices. -/
private lemma exactBipartition {n : ℕ} (G : SimpleGraph (Fin n))
    (hm : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H)
    (hn : 6 ≤ n) (A : Finset (Fin n)) (ha : A.card = 3)
    (e : ∀ a ∈ A, ∀ b ∉ A, G.Adj a b) :
    ∀ a b, G.Adj a b ↔ (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) := by
  let K : SimpleGraph (Fin n) := {
    Adj := fun a b => (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => by rcases h with h|h <;> exact h.2 h.1⟩ }
  have le : K ≤ G := by
    rintro a b (h|h)
    · exact e _ h.1 _ h.2
    · exact (e _ h.1 _ h.2).symm
  have conn : IsThreeConnected K := by
    refine ⟨by omega, ?_⟩
    intro S hs
    have left : (A \ S).Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by omega) (Finset.le_card_sdiff _ _))
    have right : (Aᶜ \ S).Nonempty := by
      have hc : 3 ≤ Aᶜ.card := by rw [card_compl, ha, Fintype.card_fin]; omega
      exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) (Finset.le_card_sdiff _ _))
    obtain ⟨a,ha'⟩ := left
    obtain ⟨b,hb'⟩ := right
    obtain ⟨aA,as'⟩ := mem_sdiff.mp ha'
    obtain ⟨bA,bs⟩ := mem_sdiff.mp hb'
    have bn := mem_compl.mp bA
    let D := ((S : Set (Fin n))ᶜ)
    let x : D := ⟨a,as'⟩
    let y : D := ⟨b,bs⟩
    let : Nonempty D := ⟨x⟩
    have xy : (K.induce D).Adj x y := Or.inl ⟨aA,bn⟩
    have reach (z : D) : (K.induce D).Reachable x z := by
      by_cases hz : z.val ∈ A
      · exact xy.reachable.trans (SimpleGraph.Adj.reachable (Or.inr ⟨hz,bn⟩))
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨aA,hz⟩)
    exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
  have eq : G = K := (le.eq_or_lt.resolve_right (fun h => hm K h conn)).symm
  rw [eq]
  intro a b
  rfl

private lemma classification {n : ℕ} (G : SimpleGraph (Fin n)) (h3 : IsThreeConnected G)
    (hm : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H)
    (hnp : ¬ IsPlanar G)
    (hp : ¬ HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)))) :
    6 ≤ n ∧ ∃ A : Finset (Fin n), A.card = 3 ∧
      ∀ a b, G.Adj a b ↔ (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) := by
  have nd : ∀ C D : SimpleCycle G, Disjoint C.vset D.vset → False :=
    fun C D d => hp (two_disjoint_cycles_imp_prism h3 C D d)
  have h33 : HasMinor G K33 := by
    by_contra h
    exact hnp ⟨noFive G h3 hm nd, h⟩
  obtain ⟨a,b,ia,ib,he⟩ := actualK33 G h3 nd h33
  obtain ⟨hn,A,ha,e⟩ := extendBip G h3 nd (collapseSix G h3 nd) a b ia ib he
  exact ⟨hn,A,ha,exactBipartition G hm hn A ha e⟩

end Classification

/-! ### An injection of codes into spanning trees of a complete bipartite subgraph

Label the small side by `Fin 3`. A code chooses an ordered pair `x,y` on the large
side and a label for every vertex on that side except `x`. If `x ≠ y`, the label
of `y` gives the central vertex `c` of the path `c+1, x, c, y, c+2`. If `x = y`,
use the star with centre `x` instead. All other vertices are leaves.
-/

section BipartiteCodes

private abbrev TreeCode (B : Type) := Σ x : B, B × ({b : B // b ≠ x} → Fin 3)

namespace TreeCode
variable {B : Type} [DecidableEq B]

private def centre (p : TreeCode B) : Fin 3 :=
  if h : p.2.1 ≠ p.1 then p.2.2 ⟨_, h⟩ else 0

private def label (p : TreeCode B) (b : B) : Fin 3 :=
  if h : b ≠ p.1 then p.2.2 ⟨_, h⟩ else centre p

private lemma label_x (p : TreeCode B) : label p p.1 = centre p := by
  simp [label]

private lemma label_y (p : TreeCode B) : label p p.2.1 = centre p := by
  by_cases h : p.2.1 = p.1
  · rw [h, label_x]
  · simp [label, centre, h]

private def link (p : TreeCode B) (b : B) (i : Fin 3) : Prop :=
  i = label p b ∨ (b = p.1 ∧ i = centre p + 1) ∨ (b = p.2.1 ∧ i = centre p + 2)

private lemma centre_shares (p : TreeCode B) (i : Fin 3) :
    ∃ b, link p b (centre p) ∧ link p b i := by
  have hall : ∀ c i : Fin 3, i = c ∨ i = c + 1 ∨ i = c + 2 := by decide
  rcases hall (centre p) i with rfl | rfl | rfl
  · exact ⟨p.1, Or.inl (label_x p).symm, Or.inl (label_x p).symm⟩
  · exact ⟨p.1, Or.inl (label_x p).symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨p.2.1, Or.inl (label_y p).symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private lemma extras (p : TreeCode B) {b : B} {i j : Fin 3} (hij : i ≠ j)
    (hi : link p b i) (hj : link p b j) : label p b = centre p := by
  rcases hi with hi | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rcases hj with hj | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (hij (hi.trans hj.symm)).elim
    · exact label_x p
    · exact label_y p
  · exact label_x p
  · exact label_y p

private lemma at_x (p : TreeCode B) {b : B} (h : label p b = centre p)
    (hi : link p b (centre p + 1)) : b = p.1 := by
  have hd : ∀ c : Fin 3, c + 1 ≠ c ∧ c + 1 ≠ c + 2 := by decide
  rcases hi with hi | ⟨h', _⟩ | ⟨_, hi⟩
  · exact ((hd _).1 (hi.trans h)).elim
  · exact h'
  · exact ((hd _).2 hi).elim

private lemma at_y (p : TreeCode B) {b : B} (h : label p b = centre p)
    (hi : link p b (centre p + 2)) : b = p.2.1 := by
  have hd : ∀ c : Fin 3, c + 2 ≠ c ∧ c + 2 ≠ c + 1 := by decide
  rcases hi with hi | ⟨_, hi⟩ | ⟨h', _⟩
  · exact ((hd _).1 (hi.trans h)).elim
  · exact ((hd _).2 hi).elim
  · exact h'

private lemma centre_or_star (p : TreeCode B) (d : Fin 3)
    (hd : ∀ i, ∃ b, link p b d ∧ link p b i) : d = centre p ∨ p.1 = p.2.1 := by
  have hall : ∀ c i : Fin 3, i = c ∨ i = c + 1 ∨ i = c + 2 := by decide
  have hne : ∀ c : Fin 3, c + 1 ≠ c + 2 := by decide
  have aux : ∀ b, link p b (centre p + 1) → link p b (centre p + 2) → p.1 = p.2.1 := by
    intro b h1 h2
    have hb := extras p (hne _) h1 h2
    exact (at_x p hb h1).symm.trans (at_y p hb h2)
  rcases hall (centre p) d with h | rfl | rfl
  · exact Or.inl h
  · obtain ⟨b, h1, h2⟩ := hd (centre p + 2)
    exact Or.inr (aux b h1 h2)
  · obtain ⟨b, h2, h1⟩ := hd (centre p + 1)
    exact Or.inr (aux b h1 h2)

private lemma link_inj {p q : TreeCode B} (h : ∀ b i, link p b i ↔ link q b i) : p = q := by
  have hc : centre p = centre q := by
    have hp := centre_or_star p (centre q) (by simp_rw [h]; exact centre_shares q)
    have hq := centre_or_star q (centre p) (by simp_rw [← h]; exact centre_shares p)
    rcases hp with hp | hp
    · exact hp.symm
    rcases hq with hq | hq
    · exact hq
    · simp [centre, hp, hq]
  have hx : p.1 = q.1 := by
    have hu := (h p.1 (centre p)).mp (Or.inl (label_x p).symm)
    have hv := (h p.1 (centre p + 1)).mp (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [hc] at hu hv
    have hne : ∀ c : Fin 3, c ≠ c + 1 := by decide
    exact at_x q (extras q (hne _) hu hv) hv
  have hy : p.2.1 = q.2.1 := by
    have hu := (h p.2.1 (centre p)).mp (Or.inl (label_y p).symm)
    have hv := (h p.2.1 (centre p + 2)).mp (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [hc] at hu hv
    have hne : ∀ c : Fin 3, c ≠ c + 2 := by decide
    exact at_y q (extras q (hne _) hu hv) hv
  have hl : label p = label q := by
    funext b
    rcases (h b (label p b)).mp (Or.inl rfl) with h' | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h'
    · rw [label_x, ← hx, label_x, hc]
    · rw [label_y, ← hy, label_y, hc]
  rcases p with ⟨x, y, f⟩
  rcases q with ⟨x', y', f'⟩
  change x = x' at hx
  change y = y' at hy
  subst x' y'
  have hf : f = f' := by
    funext b
    simpa [label, b.2] using congrFun hl b.1
  rw [hf]

private lemma card [Fintype B] :
    Fintype.card (TreeCode B) = Fintype.card B ^ 2 * 3 ^ (Fintype.card B - 1) := by
  have hneq (x : B) : Fintype.card {b : B // b ≠ x} = Fintype.card B - 1 := by
    simp [Ne, Fintype.card_subtype_compl]
  simp [TreeCode, Fintype.card_sigma, Fintype.card_prod, hneq, pow_two, mul_assoc]


variable {n : ℕ} {A : Finset (Fin n)} (e : Fin 3 ≃ ↥A)

private def graph (p : TreeCode ↥(Aᶜ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => ∃ (b : ↥(Aᶜ)) (i : Fin 3),
    u = (e i).1 ∧ v = b.1 ∧ link p b i)

private lemma parts_ne (i : Fin 3) (b : ↥(Aᶜ)) : (e i).1 ≠ b.1 :=
  fun h => (Finset.mem_compl.mp b.2) (h ▸ (e i).2)

private lemma graph_adj (p : TreeCode ↥(Aᶜ)) (b : ↥(Aᶜ)) (i : Fin 3) :
    (graph e p).Adj (e i).1 b.1 ↔ link p b i := by
  constructor
  · rintro ⟨_, ⟨b', i', hi, hb, h⟩ | ⟨_, i', hi, _, _⟩⟩
    · obtain rfl := e.injective (Subtype.ext hi)
      obtain rfl := Subtype.ext hb
      exact h
    · exact (parts_ne e i' b hi.symm).elim
  · exact fun h => ⟨parts_ne e i b, Or.inl ⟨b, i, rfl, rfl, h⟩⟩

private lemma graph_injective : Function.Injective (graph e) := by
  intro p q hpq
  apply link_inj
  intro b i
  rw [← graph_adj e, ← graph_adj e, hpq]

private lemma graph_le (G : SimpleGraph (Fin n)) (he : ∀ a ∈ A, ∀ b ∉ A, G.Adj a b)
    (p : TreeCode ↥(Aᶜ)) : graph e p ≤ G := by
  rintro _ _ ⟨_, ⟨b, i, rfl, rfl, _⟩ | ⟨b, i, rfl, rfl, _⟩⟩
  · exact he _ (e i).2 _ (Finset.mem_compl.mp b.2)
  · exact (he _ (e i).2 _ (Finset.mem_compl.mp b.2)).symm

private lemma graph_connected (p : TreeCode ↥(Aᶜ)) : (graph e p).Connected := by
  have hsmall (i : Fin 3) : (graph e p).Reachable (e (centre p)).1 (e i).1 := by
    obtain ⟨b, h1, h2⟩ := centre_shares p i
    exact ((graph_adj e p b _).mpr h1).reachable.trans
      ((graph_adj e p b _).mpr h2).symm.reachable
  refine ((graph e p).connected_iff_exists_forall_reachable).mpr ⟨(e (centre p)).1, ?_⟩
  intro v
  by_cases hv : v ∈ A
  · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
    simpa only [hi] using hsmall i
  · let b : ↥(Aᶜ) := ⟨v, Finset.mem_compl.mpr hv⟩
    exact (hsmall (label p b)).trans ((graph_adj e p b _).mpr (Or.inl rfl)).reachable

private lemma graph_edge_bound (p : TreeCode ↥(Aᶜ)) :
    Nat.card (graph e p).edgeSet ≤ Fintype.card ↥(Aᶜ) + 2 := by
  let edgeOf (b : ↥(Aᶜ)) (i : Fin 3) := s((e i).1, b.1)
  let base := Finset.univ.image (fun b => edgeOf b (label p b))
  let ext := insert (edgeOf p.2.1 (centre p + 2)) base
  let allEdges := insert (edgeOf p.1 (centre p + 1)) ext
  have hmem (b : ↥(Aᶜ)) (i : Fin 3) (hi : link p b i) : edgeOf b i ∈ allEdges := by
    rcases hi with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hsub : (graph e p).edgeSet ⊆ (allEdges : Set (Sym2 (Fin n))) := by
    intro z
    induction z using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      rintro ⟨_, ⟨b, i, rfl, rfl, hi⟩ | ⟨b, i, rfl, rfl, hi⟩⟩
      · exact hmem b i hi
      · rw [Sym2.eq_swap]
        exact hmem b i hi
  have hbase : base.card ≤ Fintype.card ↥(Aᶜ) :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hext : ext.card ≤ base.card + 1 := Finset.card_insert_le _ _
  have hall : allEdges.card ≤ ext.card + 1 := Finset.card_insert_le _ _
  rw [Nat.card_coe_set_eq]
  apply (Set.ncard_le_ncard hsub).trans
  rw [Set.ncard_coe_finset]
  omega

private lemma graph_isTree (hA : A.card = 3) (hk : 6 ≤ n) (p : TreeCode ↥(Aᶜ)) :
    (graph e p).IsTree := by
  have hc := graph_connected e p
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_
    hc.card_vert_le_card_edgeSet_add_one⟩
  have hb := graph_edge_bound e p
  rw [Fintype.card_coe, Finset.card_compl, hA, Fintype.card_fin] at hb
  rw [Nat.card_fin]
  omega

end TreeCode

private lemma bip_lower {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hA : A.card = 3) (hk : 6 ≤ n) (he : ∀ a ∈ A, ∀ b ∉ A, G.Adj a b) :
    (n - 3) ^ 2 * 3 ^ (n - 4) ≤ spanTreeCount G := by
  let e : Fin 3 ≃ ↥A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hA)).symm
  let f : TreeCode ↥(Aᶜ) → {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} :=
    fun p => ⟨TreeCode.graph e p, TreeCode.graph_le e G he p, TreeCode.graph_isTree e hA hk p⟩
  have hf : Function.Injective f := fun _ _ h => TreeCode.graph_injective e (congrArg Subtype.val h)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, TreeCode.card, Fintype.card_coe,
    Finset.card_compl, hA, Fintype.card_fin, Nat.sub_sub] at h
  exact h

end BipartiteCodes

section Competitor

/-- All ternary codes for choices of parents at the nonroot vertices. -/
private def ternaryWords : (m : ℕ) → List (Fin m → Fin 3)
  | 0 => [Fin.elim0]
  | m+1 => (ternaryWords m).flatMap fun f =>
    [Fin.cons 0 f, Fin.cons 1 f, Fin.cons 2 f]

private lemma mem_ternaryWords {m : ℕ} (f : Fin m → Fin 3) : f ∈ ternaryWords m := by
  induction m with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ m ih =>
    apply List.mem_flatMap.mpr
    refine ⟨Fin.tail f, ih _, ?_⟩
    have h : Fin.cons (f 0) (Fin.tail f) = f := Fin.cons_self_tail f
    generalize f 0 = j at h
    fin_cases j <;> simp_all

private def testSix (f : Fin 5 → Fin 3) : Bool :=
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let e := f 4
  !((a == 0 && b == 0) || (a == 1 && c == 0) || (a == 2 && d == 0) ||
    (b == 1 && c == 1) || (b == 2 && e == 0) || (d == 1 && e == 1) ||
    (a == 0 && b == 1 && c == 0) || (a == 1 && c == 1 && b == 0) ||
    (a == 0 && b == 2 && e == 1 && d == 0) || (a == 2 && d == 1 && e == 0 && b == 0))

private def testSeven (f : Fin 6 → Fin 3) : Bool :=
  !((f 0 == 1 && f 1 == 2) || (f 1 == 1 && f 2 == 2) || (f 2 == 1 && f 3 == 2) ||
    (f 3 == 1 && f 4 == 2) || (f 4 == 1 && f 5 == 2))

private def testEight (f : Fin 7 → Fin 3) : Bool := !(f 0 == 1 && f 1 == 2)

/-- Take the first edge of a shortest walk to the root. -/
private lemma parent_exists {m : ℕ} {T : SimpleGraph (Fin (m+1))}
    (ht : T.Connected) (i : Fin m) :
    ∃ v, T.Adj i.castSucc v ∧ T.dist v (Fin.last m) < T.dist i.castSucc (Fin.last m) := by
  obtain ⟨p, hp⟩ := ht.exists_walk_length_eq_dist i.castSucc (Fin.last m)
  have hn : ¬ p.Nil := fun h => Fin.castSucc_ne_last i h.eq
  refine ⟨p.snd, Walk.adj_snd hn, ?_⟩
  have he := Walk.length_tail_add_one hn
  exact lt_of_le_of_lt (dist_le p.tail) (by omega)

/-- If a second tree contains all the chosen parent edges of the first,
their intersection is connected, so the two trees coincide. -/
private lemma same_parents {m : ℕ} {T U : SimpleGraph (Fin (m+1))}
    (ht : T.IsTree) (hu : U.IsTree)
    (h : ∀ i : Fin m, ∃ v, (T ⊓ U).Adj i.castSucc v ∧
      T.dist v (Fin.last m) < T.dist i.castSucc (Fin.last m)) : T = U := by
  have hr (x : Fin (m+1)) : (T ⊓ U).Reachable x (Fin.last m) := by
    induction x using (measure (fun x => T.dist x (Fin.last m))).wf.induction with
    | h x ih =>
      by_cases hx : x = Fin.last m
      · subst x
        exact Reachable.rfl
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hx
      obtain ⟨v, hv, hd⟩ := h i
      exact hv.reachable.trans (ih v hd)
  have hc : (T ⊓ U).Connected :=
    ⟨fun x y => (hr x).trans (hr y).symm⟩
  exact le_antisymm
    (((isTree_iff_minimal_connected.mp ht).2 hc inf_le_left).trans inf_le_right)
    (((isTree_iff_minimal_connected.mp hu).2 hc inf_le_right).trans inf_le_left)

/-- Count spanning trees by encoding the parents with letters from a three-element
alphabet. Any restriction on the words implied by decreasing depth can be used. -/
private lemma parent_bound {m : ℕ} {J : SimpleGraph (Fin (m+1))}
    (p : Fin m → Fin 3 → Fin (m+1)) (hp : ∀ (i : Fin m) v, J.Adj i.castSucc v → ∃ c, p i c = v)
    (S : Set (Fin m → Fin 3))
    (hs : ∀ (f : Fin m → Fin 3) (d : Fin (m+1) → ℕ),
      (∀ i, d (p i (f i)) < d i.castSucc) → f ∈ S) :
    spanTreeCount J ≤ S.ncard := by
  classical
  let trees := {T : SimpleGraph (Fin (m+1)) | T ≤ J ∧ T.IsTree}
  have hex (T : SimpleGraph (Fin (m+1))) :
      ∃ f : Fin m → Fin 3, T ∈ trees → ∀ i : Fin m,
        T.Adj i.castSucc (p i (f i)) ∧
        T.dist (p i (f i)) (Fin.last m) < T.dist i.castSucc (Fin.last m) := by
    by_cases ht : T ∈ trees
    · have hp' (i : Fin m) : ∃ c, T.Adj i.castSucc (p i c) ∧
          T.dist (p i c) (Fin.last m) < T.dist i.castSucc (Fin.last m) := by
        obtain ⟨v, hv, hd⟩ := parent_exists ht.2.connected i
        obtain ⟨c, rfl⟩ := hp i v (ht.1 hv)
        exact ⟨c, hv, hd⟩
      choose f hf using hp'
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => 0, fun h => (ht h).elim⟩
  choose f hf using hex
  apply Set.ncard_le_ncard_of_injOn f
  · exact fun T ht => hs (f T) (fun v => T.dist v (Fin.last m)) (fun i => (hf T ht i).2)
  · intro T ht U hu eq
    apply same_parents ht.2 hu.2
    intro i
    refine ⟨p i (f T i), ⟨(hf T ht i).1, ?_⟩, (hf T ht i).2⟩
    rw [eq]
    exact (hf U hu i).1

private lemma parent_list_bound {m : ℕ} {J : SimpleGraph (Fin (m+1))}
    (p : Fin m → Fin 3 → Fin (m+1)) (hp : ∀ (i : Fin m) v, J.Adj i.castSucc v → ∃ c, p i c = v)
    (test : (Fin m → Fin 3) → Bool)
    (hs : ∀ (f : Fin m → Fin 3) (d : Fin (m+1) → ℕ),
      (∀ i, d (p i (f i)) < d i.castSucc) → test f = true) :
    spanTreeCount J ≤ ((ternaryWords m).filter test).length := by
  classical
  apply le_trans (parent_bound p hp (↑((ternaryWords m).filter test).toFinset) ?_)
  · rw [Set.ncard_coe_finset]
    exact List.toFinset_card_le _
  · intro f d hd
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_ternaryWords f, hs f d hd⟩)

/-- The two rows of length three are triangles, and equal columns are joined. -/
private def smallCol (x : Fin 6) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

private def smallPrism : SimpleGraph (Fin 6) :=
  fromRel (fun x y => x.val / 3 = y.val / 3 ∨ smallCol x = smallCol y)

private instance : DecidableRel smallPrism.Adj := by unfold smallPrism; infer_instance

private lemma smallPrism_connected : IsThreeConnected smallPrism := by
  refine ⟨by decide, ?_⟩
  intro S hS
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image smallCol).card < (univ : Finset (Fin 3)).card by
      simp only [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le (by omega))
  have hv : ∀ j : Fin 3, ∃ u v : Fin 6,
      smallCol u = j ∧ smallCol v = j ∧ smallPrism.Adj u v ∧
      ∀ x, x ≠ u → x ≠ v → smallPrism.Adj u x ∨ smallPrism.Adj v x := by decide
  obtain ⟨u, v, hu, hv', ha, he⟩ := hv j
  let A := (↑S : Set (Fin 6))ᶜ
  let U : A := ⟨u, fun h => hj (mem_image.mpr ⟨u, h, hu⟩)⟩
  let V : A := ⟨v, fun h => hj (mem_image.mpr ⟨v, h, hv'⟩)⟩
  have huv : (smallPrism.induce A).Adj U V := ha
  refine (connected_iff_exists_forall_reachable _).mpr ⟨U, fun x => ?_⟩
  by_cases heq : U = x
  · exact heq ▸ Reachable.rfl
  by_cases heq' : V = x
  · exact heq' ▸ huv.reachable
  rcases he x.val (fun h => heq (Subtype.ext h.symm)) (fun h => heq' (Subtype.ext h.symm))
      with h | h
  · exact ((show (smallPrism.induce A).Adj U x from h)).reachable
  · exact huv.reachable.trans (show (smallPrism.induce A).Adj V x from h).reachable

private def smallP : Fin 5 → Fin 3 → Fin 6 :=
  ![![1, 2, 3], ![0, 2, 4], ![0, 1, 5], ![0, 4, 5], ![1, 3, 5]]

/-- Rule out all mutual pairs of parents and the two orientations of both the
triangle and the square avoiding the root. This leaves at most 77 possible words. -/
private lemma smallPrism_count : spanTreeCount smallPrism ≤ 77 := by
  have hp : ∀ (i : Fin 5) v, smallPrism.Adj i.castSucc v → ∃ c, smallP i c = v := by decide
  apply le_trans (parent_list_bound smallP hp testSix ?_)
  · decide +kernel
  intro f d hd
  have a : d (smallP 0 (f 0)) < d 0 := hd 0
  have b : d (smallP 1 (f 1)) < d 1 := hd 1
  have c : d (smallP 2 (f 2)) < d 2 := hd 2
  have e : d (smallP 3 (f 3)) < d 3 := hd 3
  have g : d (smallP 4 (f 4)) < d 4 := hd 4
  by_contra h
  unfold testSix at h
  replace h := (show ∀ x : Bool, ¬(!x) = true → x = true by decide) _ h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc, and_assoc] at h
  rcases h with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨ha,he⟩ | ⟨hb,hc⟩ | ⟨hb,hg⟩ | ⟨he,hg⟩ |
    ⟨ha,hb,hc⟩ | ⟨ha,hc,hb⟩ | ⟨ha,hb,hg,he⟩ | ⟨ha,he,hg,hb⟩
  · rw [ha] at a; rw [hb] at b
    exact (not_lt_of_ge a.le) b
  · rw [ha] at a; rw [hc] at c
    exact (not_lt_of_ge a.le) c
  · rw [ha] at a; rw [he] at e
    exact (not_lt_of_ge a.le) e
  · rw [hb] at b; rw [hc] at c
    exact (not_lt_of_ge b.le) c
  · rw [hb] at b; rw [hg] at g
    exact (not_lt_of_ge b.le) g
  · rw [he] at e; rw [hg] at g
    exact (not_lt_of_ge e.le) g
  · rw [ha] at a; rw [hb] at b; rw [hc] at c
    exact (not_lt_of_ge a.le) (c.trans b)
  · rw [ha] at a; rw [hb] at b; rw [hc] at c
    exact (not_lt_of_ge a.le) (b.trans c)
  · rw [ha] at a; rw [hb] at b; rw [he] at e; rw [hg] at g
    exact (not_lt_of_ge a.le) ((e.trans g).trans b)
  · rw [ha] at a; rw [hb] at b; rw [he] at e; rw [hg] at g
    exact (not_lt_of_ge a.le) ((b.trans g).trans e)

/-- A wheel with rim length m+2 and hub at the last vertex. -/
private def cmpWheel (m : ℕ) : SimpleGraph (Fin (m+2+1)) :=
  fromRel fun x y => y = Fin.last (m+2) ∨
    ∃ i : Fin (m+2), x = i.castSucc ∧ y = (i+1).castSucc

private lemma wheel_step {m : ℕ} (i : Fin (m+2)) :
    (cmpWheel m).Adj i.castSucc (i+1).castSucc := by
  refine (fromRel_adj ..).mpr ⟨?_, Or.inl (Or.inr ⟨i, rfl, rfl⟩)⟩
  simpa only [ne_eq, Fin.castSucc_inj, left_eq_add] using
    (show (1 : Fin (m+2)) ≠ 0 by
      intro h
      have := congrArg Fin.val h
      simp at this)

private lemma wheel_cover {m k : ℕ} (S : Finset (Fin (m+2+1)))
    (f : Fin (k+1) → Fin (m+2))
    (hs : ∀ i, (f i).castSucc ∉ S)
    (hsurj : ∀ x ∉ S, ∃ i, (f i).castSucc = x)
    (hadj : ∀ i j : Fin (k+1), i.val + 1 = j.val → f i + 1 = f j) :
    ((cmpWheel m).induce (↑S : Set (Fin (m+2+1)))ᶜ).Connected := by
  let A := (↑S : Set (Fin (m+2+1)))ᶜ
  have step (i j : Fin (k+1)) (h : i.val + 1 = j.val) :
      (cmpWheel m).Adj (f i).castSucc (f j).castSucc := by
    rw [← hadj i j h]
    exact wheel_step _
  let F : pathGraph (k+1) →g (cmpWheel m).induce A := {
    toFun i := ⟨(f i).castSucc, hs i⟩
    map_rel' := by
      intro i j hij
      rcases pathGraph_adj.mp hij with h | h
      · exact step i j h
      · exact (step j i h).symm
  }
  apply (pathGraph_connected k).map F
  intro x
  obtain ⟨i, hi⟩ := hsurj x.val x.property
  exact ⟨i, Subtype.ext hi⟩

private lemma wheel_consecutive {m : ℕ} {i j : Fin (m+2)}
    (h : i.val + 1 = j.val) : i + 1 = j := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (show i < Fin.last (m+1) by change i.val < m+1; omega), h]

/-- Deleting the hub leaves a spanning path of the rim, rotated to
start immediately after the other deleted vertex when there is one. -/
private lemma wheel_connected (m : ℕ) (hm : 1 ≤ m) : IsThreeConnected (cmpWheel m) := by
  refine ⟨by omega, ?_⟩
  intro S hS
  by_cases hc : Fin.last (m+2) ∈ S
  · have hsurj (x : Fin (m+2+1)) (hx : x ∉ S) : ∃ i : Fin (m+2), i.castSucc = x :=
      Fin.exists_castSucc_eq.mpr fun heq => hx (heq.symm ▸ hc)
    by_cases hz : ∃ z : Fin (m+2), z.castSucc ∈ S
    · obtain ⟨z, hz⟩ := hz
      have hu : (S.erase (Fin.last (m+2))).card ≤ 1 := by
        rw [card_erase_of_mem hc]
        omega
      apply wheel_cover S (fun i : Fin (m+1) => i.succ + z)
      · intro i hi
        have heq := card_le_one.mp hu _ (mem_erase.mpr ⟨Fin.castSucc_ne_last _, hi⟩) _
          (mem_erase.mpr ⟨Fin.castSucc_ne_last _, hz⟩)
        apply Fin.succ_ne_zero i
        apply add_right_cancel (b := z)
        rw [zero_add]
        exact Fin.castSucc_inj.mp heq
      · intro x hx
        obtain ⟨j, rfl⟩ := hsurj x hx
        have hn : j ≠ z := fun h => hx (h.symm ▸ hz)
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr (sub_ne_zero.mpr hn)
        exact ⟨i, by rw [hi, sub_add_cancel]⟩
      · intro i j hij
        rw [add_right_comm, wheel_consecutive (i := i.succ) (j := j.succ) (by simp only [Fin.val_succ]; omega)]
    · exact wheel_cover S (fun i : Fin (m+2) => i)
        (fun i hi => hz ⟨i, hi⟩) hsurj (fun _ _ h => wheel_consecutive h)
  · refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨_, hc⟩, fun x => ?_⟩
    by_cases hx : x.val = Fin.last (m+2)
    · rw [show x = ⟨_, hc⟩ from Subtype.ext hx]
    · apply Reachable.symm
      apply Adj.reachable
      rw [induce_adj, cmpWheel, fromRel_adj]
      exact ⟨hx, Or.inl (Or.inl rfl)⟩

private def wheelP {m : ℕ} (i : Fin (m+2)) (j : Fin 3) : Fin (m+2+1) :=
  if j = 0 then Fin.last (m+2) else if j = 1 then (i+1).castSucc else (i-1).castSucc

private lemma wheel_options {m : ℕ} (i : Fin (m+2)) (v : Fin (m+2+1))
    (h : (cmpWheel m).Adj i.castSucc v) : ∃ c, wheelP i c = v := by
  rcases ((fromRel_adj ..).mp h).2 with (rfl | ⟨j, hj, rfl⟩) | (h | ⟨j, rfl, hj⟩)
  · exact ⟨0, rfl⟩
  · obtain rfl := Fin.castSucc_inj.mp hj
    exact ⟨1, rfl⟩
  · exact (Fin.castSucc_ne_last _ h).elim
  · have h' := Fin.castSucc_inj.mp hj
    exact ⟨2, by simp [wheelP, h']⟩

private lemma no_backtrack {m : ℕ} {f : Fin (m+2) → Fin 3} {d : Fin (m+2+1) → ℕ}
    (hd : ∀ i, d (wheelP i (f i)) < d i.castSucc)
    (i j : Fin (m+2)) (h : i + 1 = j) : ((f i == 1) && (f j == 2)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hij
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hij
  obtain ⟨hi, hj⟩ := hij
  have a := hd i
  have b := hd j
  rw [hi] at a
  rw [hj] at b
  simp [wheelP, ← h] at a b
  exact a.not_ge b.le

private lemma wheel_seven : spanTreeCount (cmpWheel 4) ≤ 377 := by
  apply le_trans (parent_list_bound wheelP wheel_options testSeven ?_)
  · decide +kernel
  intro f d hd
  have h := no_backtrack hd
  unfold testSeven
  rw [h 0 1 rfl, h 1 2 rfl, h 2 3 rfl, h 3 4 rfl, h 4 5 rfl]
  rfl

private lemma wheel_eight : spanTreeCount (cmpWheel 5) ≤ 1944 := by
  apply le_trans (parent_list_bound wheelP wheel_options testEight ?_)
  · decide +kernel
  intro f d hd
  unfold testEight
  rw [no_backtrack hd 0 1 rfl]
  rfl

private lemma wheel_large (m : ℕ) (hm : 6 ≤ m) :
    spanTreeCount (cmpWheel m) < m^2 * 3^(m-1) := by
  apply lt_of_le_of_lt (parent_bound wheelP wheel_options Set.univ (fun _ _ _ => trivial))
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  have hpow : 3^(m+2) = 27 * 3^(m-1) := by
    rw [show m+2 = 3 + (m-1) by omega, pow_add]
    rfl
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)

/-- A prism on six vertices and wheels thereafter suffice to beat the lower bound. -/
private lemma competitor (n : ℕ) (hn : 6 ≤ n) :
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < (n-3)^2 * 3^(n-4) := by
  by_cases h : n = 6
  · subst n
    exact ⟨smallPrism, smallPrism_connected, lt_of_le_of_lt smallPrism_count (by decide)⟩
  by_cases h' : n = 7
  · subst n
    exact ⟨cmpWheel 4, wheel_connected 4 (by decide), lt_of_le_of_lt wheel_seven (by decide)⟩
  by_cases h'' : n = 8
  · subst n
    exact ⟨cmpWheel 5, wheel_connected 5 (by decide), lt_of_le_of_lt wheel_eight (by decide)⟩
  obtain ⟨m, hm, rfl⟩ : ∃ m, 6 ≤ m ∧ n = m+2+1 := ⟨n-3, by omega, by omega⟩
  refine ⟨cmpWheel m, wheel_connected m (by omega), ?_⟩
  rw [show m+2+1-3 = m by omega, show m+2+1-4 = m-1 by omega]
  exact wheel_large m hm

end Competitor

end OMA.P_mo_42187_R1_H1

open OMA.P_mo_42187_R1_H1

theorem OMA.solution : OMA.R_mo_42187_R1.H1 := by
  intro n G h3 hm hnp hp
  obtain ⟨hn,A,ha,e⟩ := classification G h3 hm hnp hp
  obtain ⟨J,hJ,lt⟩ := competitor n hn
  exact ⟨J,hJ,lt_of_lt_of_le lt (bip_lower G A ha hn
    (fun a h b k => (e a b).mpr (Or.inl ⟨h,k⟩)))⟩
