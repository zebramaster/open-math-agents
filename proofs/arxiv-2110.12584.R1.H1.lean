import OMAReductions.R_arxiv_2110_12584_R1

/-!
Proof of `OMA.R_arxiv_2110_12584_R1.H1`: the nonplanar small-deletion lemma
for loopless 2-edge-connected cubic multigraphs.

Removing at most two edges `B` from a loopless bridgeless cubic multigraph `d`
leaves no Tutte violator `U`. Every odd component of `(underlying d Bᶜ) - U`
has an odd number of incident cut edges in the full cubic multigraph, and
bridgelessness rules out a cut of size `1`, so every odd component has at least
`3` cut edges. Each such cut edge either lies in `B` (contributing to at most
`2` components) or joins the component to `U` (bounded by `3 * U.ncard`).
Thus `3 * k ≤ 3 * U.ncard + 2 * B.ncard ≤ 3 * U.ncard + 4`, and since `V` has
even cardinality, `k` and `U.ncard` have the same parity, yielding `k ≤ U.ncard`.
-/

namespace OMA.P_arxiv_2110_12584_R1_H1

open SimpleGraph OMA.S_arxiv_2110_12584

section Helpers

variable {V E : Type} [Fintype V] [Fintype E]

private noncomputable def incFinset (d : Endpoints V E) (v : V) : Finset E := by
  classical
  exact Finset.univ.filter fun e => (d e).1 = v ∨ (d e).2 = v

private noncomputable def cutFinset (d : Endpoints V E) (S : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter fun e =>
    ((d e).1 ∈ S ∧ (d e).2 ∉ S) ∨ ((d e).2 ∈ S ∧ (d e).1 ∉ S)

private noncomputable def internalFinset (d : Endpoints V E) (S : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter fun e => (d e).1 ∈ S ∧ (d e).2 ∈ S

omit [Fintype V] in
private lemma card_incFinset_eq_degreeIn (d : Endpoints V E) (v : V) :
    (incFinset d v).card = degreeIn d Set.univ v := by
  classical
  unfold incFinset degreeIn
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

omit [Fintype V] in
private lemma double_count_cut (d : Endpoints V E) (hloop : ∀ e, (d e).1 ≠ (d e).2)
    (S : Finset V) :
    ∑ v ∈ S, (incFinset d v).card =
      2 * (internalFinset d S).card + (cutFinset d S).card := by
  classical
  have hterm : ∀ e : E,
      (∑ v ∈ S, if (d e).1 = v ∨ (d e).2 = v then 1 else 0) =
        2 * (if (d e).1 ∈ S ∧ (d e).2 ∈ S then 1 else 0) +
          (if ((d e).1 ∈ S ∧ (d e).2 ∉ S) ∨ ((d e).2 ∈ S ∧ (d e).1 ∉ S) then 1 else 0) := by
    intro e
    have hsplit :
        (∑ v ∈ S, if (d e).1 = v ∨ (d e).2 = v then 1 else 0) =
          (∑ v ∈ S, if (d e).1 = v then 1 else 0) +
            (∑ v ∈ S, if (d e).2 = v then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h1 : (d e).1 = v
      · have h2 : (d e).2 ≠ v := fun h2 => hloop e (h1.trans h2.symm)
        simp [h1, h2]
      · by_cases h2 : (d e).2 = v <;> simp [h1, h2]
    rw [hsplit]
    have hs1 : (∑ v ∈ S, if (d e).1 = v then 1 else 0) = if (d e).1 ∈ S then 1 else 0 := by
      simp [eq_comm]
    have hs2 : (∑ v ∈ S, if (d e).2 = v then 1 else 0) = if (d e).2 ∈ S then 1 else 0 := by
      simp [eq_comm]
    rw [hs1, hs2]
    by_cases h1 : (d e).1 ∈ S <;> by_cases h2 : (d e).2 ∈ S <;> simp [h1, h2]
  have hlhs :
      (∑ v ∈ S, (incFinset d v).card) =
        ∑ e : E, ∑ v ∈ S, if (d e).1 = v ∨ (d e).2 = v then 1 else 0 := by
    calc
      ∑ v ∈ S, (incFinset d v).card
          = ∑ v ∈ S, ∑ e : E, if (d e).1 = v ∨ (d e).2 = v then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [incFinset, Finset.card_filter]
      _ = ∑ e : E, ∑ v ∈ S, if (d e).1 = v ∨ (d e).2 = v then 1 else 0 := by
            rw [Finset.sum_comm]
  rw [hlhs]
  calc
    (∑ e : E, ∑ v ∈ S, if (d e).1 = v ∨ (d e).2 = v then 1 else 0)
        = ∑ e : E,
            (2 * (if (d e).1 ∈ S ∧ (d e).2 ∈ S then 1 else 0) +
              (if ((d e).1 ∈ S ∧ (d e).2 ∉ S) ∨ ((d e).2 ∈ S ∧ (d e).1 ∉ S) then 1 else 0)) := by
          refine Finset.sum_congr rfl fun e _ => hterm e
    _ = 2 * (∑ e : E, if (d e).1 ∈ S ∧ (d e).2 ∈ S then 1 else 0) +
          (∑ e : E, if ((d e).1 ∈ S ∧ (d e).2 ∉ S) ∨ ((d e).2 ∈ S ∧ (d e).1 ∉ S) then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * (internalFinset d S).card + (cutFinset d S).card := by
          rw [internalFinset, cutFinset, Finset.card_filter, Finset.card_filter]

omit [Fintype V] in
private lemma cubic_cut_equation (d : Endpoints V E) (hloop : ∀ e, (d e).1 ≠ (d e).2)
    (hcubic : ∀ v, degreeIn d Set.univ v = 3) (S : Finset V) :
    3 * S.card = 2 * (internalFinset d S).card + (cutFinset d S).card := by
  have hsum : ∑ v ∈ S, (incFinset d v).card = 3 * S.card := by
    calc
      ∑ v ∈ S, (incFinset d v).card = ∑ _v ∈ S, 3 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [card_incFinset_eq_degreeIn, hcubic v]
      _ = 3 * S.card := by simp [mul_comm]
  rw [← hsum]
  exact double_count_cut d hloop S

private lemma even_card_verts (d : Endpoints V E) (hloop : ∀ e, (d e).1 ≠ (d e).2)
    (hcubic : ∀ v, degreeIn d Set.univ v = 3) :
    Fintype.card V % 2 = 0 := by
  have heq := cubic_cut_equation d hloop hcubic Finset.univ
  have hcut : cutFinset d Finset.univ = ∅ := by
    classical
    ext e
    simp [cutFinset]
  rw [hcut, Finset.card_empty, Finset.card_univ] at heq
  omega

omit [Fintype V] in
private lemma exists_cut_edge_of_walk {d : Endpoints V E} {A : Set E} {S : Finset V}
    {x y : V} (p : (underlying d A).Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ e ∈ A, e ∈ cutFinset d S := by
  classical
  induction p with
  | nil => exact absurd hx hy
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hy
    · obtain ⟨_, e, he, hend⟩ := hadj
      refine ⟨e, he, ?_⟩
      simp only [cutFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hend with h | h
      · left
        have h1 : (d e).1 = u := congrArg Prod.fst h
        have h2 : (d e).2 = v := congrArg Prod.snd h
        exact ⟨h1 ▸ hx, h2 ▸ hv⟩
      · right
        have h1 : (d e).1 = v := congrArg Prod.fst h
        have h2 : (d e).2 = u := congrArg Prod.snd h
        exact ⟨h2 ▸ hx, h1 ▸ hv⟩

private lemma three_le_card_cut_of_odd (d : Endpoints V E) (hloop : ∀ e, (d e).1 ≠ (d e).2)
    (hcubic : ∀ v, degreeIn d Set.univ v = 3)
    (hbridge : ∀ e : E, (underlying d {f | f ≠ e}).Connected)
    (S : Finset V) (hodd : Odd S.card) :
    3 ≤ (cutFinset d S).card := by
  classical
  have heq := cubic_cut_equation d hloop hcubic S
  obtain ⟨m, hm⟩ := hodd
  have hmod : (cutFinset d S).card % 2 = 1 := by omega
  by_contra hlt
  have hcard1 : (cutFinset d S).card = 1 := by omega
  obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard1
  have hpos : 0 < S.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hevenV : Fintype.card V % 2 = 0 := even_card_verts d hloop hcubic
  have hltV : S.card < Fintype.card V := by
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    omega
  have hneuniv : S ≠ Finset.univ := by
    intro huniv
    rw [huniv, Finset.card_univ] at hltV
    omega
  obtain ⟨y, hy⟩ : ∃ y : V, y ∉ S := by
    by_contra hall
    push Not at hall
    apply hneuniv
    ext v
    simp [hall v]
  obtain ⟨p⟩ := (hbridge e0) x y
  obtain ⟨f, hfne, hfcut⟩ := exists_cut_edge_of_walk p hx hy
  rw [he0, Finset.mem_singleton] at hfcut
  exact hfne hfcut

end Helpers

end OMA.P_arxiv_2110_12584_R1_H1

theorem OMA.solution : OMA.R_arxiv_2110_12584_R1.H1 := by
  classical
  intro V E _ _ d hloop hcubic _hconn hbridge B hB U hviol
  open SimpleGraph OMA.S_arxiv_2110_12584 OMA.P_arxiv_2110_12584_R1_H1 in
  let G' : SimpleGraph V := underlying d Bᶜ
  let D : G'.Subgraph := (⊤ : G'.Subgraph).deleteVerts U
  let H : SimpleGraph D.verts := D.coe
  change U.ncard < H.oddComponents.ncard at hviol
  let O : Finset H.ConnectedComponent := H.oddComponents.toFinset
  have hOcard : O.card = H.oddComponents.ncard := by
    rw [← Set.ncard_coe_finset]
    simp [O]
  have hDverts : D.verts = Set.univ \ U := by
    simp [D]
  have hparity : O.card % 2 = U.ncard % 2 := by
    have hodd_iff : Odd H.oddComponents.ncard ↔ Odd (Nat.card D.verts) :=
      SimpleGraph.odd_ncard_oddComponents H
    have hcardD : Nat.card D.verts = D.verts.ncard := (Set.ncard_def D.verts).symm
    have hsumVU : D.verts.ncard + U.ncard = Fintype.card V := by
      have hDc : D.verts.toFinset.card = D.verts.ncard := by
        rw [← Set.ncard_coe_finset]
        simp
      have hUc : U.toFinset.card = U.ncard := by
        rw [← Set.ncard_coe_finset]
        simp
      rw [← hDc, ← hUc]
      have hdisjVU : Disjoint D.verts.toFinset U.toFinset := by
        rw [Finset.disjoint_left]
        intro v hvD hvU
        rw [Set.mem_toFinset, hDverts] at hvD
        rw [Set.mem_toFinset] at hvU
        exact hvD.2 hvU
      have hunionVU : D.verts.toFinset ∪ U.toFinset = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Set.mem_toFinset, hDverts, Set.mem_sdiff,
          Set.mem_univ, true_and, Finset.mem_univ, iff_true]
        tauto
      rw [← Finset.card_union_of_disjoint hdisjVU, hunionVU, Finset.card_univ]
    have hevenV : Fintype.card V % 2 = 0 := even_card_verts d hloop hcubic
    rw [hOcard]
    by_cases hoddO : Odd H.oddComponents.ncard
    · have hoddD : Odd D.verts.ncard := by
        rw [← hcardD]
        exact hodd_iff.mp hoddO
      obtain ⟨a, ha⟩ := hoddO
      obtain ⟨b, hb⟩ := hoddD
      omega
    · have hnotD : ¬ Odd D.verts.ncard := by
        rw [← hcardD]
        exact fun h => hoddO (hodd_iff.mpr h)
      have hevO : H.oddComponents.ncard % 2 = 0 := by
        rw [Nat.odd_iff] at hoddO
        omega
      have hevD : D.verts.ncard % 2 = 0 := by
        rw [Nat.odd_iff] at hnotD
        omega
      omega
  let compVerts (c : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => ∃ hv : v ∈ D.verts, (⟨v, hv⟩ : D.verts) ∈ c.supp
  have hcomp_disj : ∀ {c1 c2 : H.ConnectedComponent} {v : V},
      v ∈ compVerts c1 → v ∈ compVerts c2 → c1 = c2 := by
    intro c1 c2 v h1 h2
    simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨hv1, hc1⟩ := h1
    obtain ⟨hv2, hc2⟩ := h2
    have hmk1 : H.connectedComponentMk ⟨v, hv1⟩ = c1 := hc1
    have hmk2 : H.connectedComponentMk ⟨v, hv1⟩ = c2 := hc2
    exact hmk1.symm.trans hmk2
  have hcomp_card : ∀ c : H.ConnectedComponent, (compVerts c).card = c.supp.ncard := by
    intro c
    have himg : (Subtype.val '' c.supp : Set V) = (compVerts c : Set V) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, compVerts, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨w, hw⟩, hwc, rfl⟩
        exact ⟨hw, hwc⟩
      · rintro ⟨hv, hvc⟩
        exact ⟨⟨v, hv⟩, hvc, rfl⟩
    rw [← Set.ncard_coe_finset, ← himg]
    exact Set.ncard_image_of_injective c.supp Subtype.val_injective
  have hcut_ge3 : ∀ c ∈ O, 3 ≤ (cutFinset d (compVerts c)).card := by
    intro c hc
    have hodd : Odd c.supp.ncard := by
      simpa [O, SimpleGraph.oddComponents] using hc
    rw [← hcomp_card c] at hodd
    exact three_le_card_cut_of_odd d hloop hcubic hbridge (compVerts c) hodd
  have hcut_notB_to_U : ∀ (c : H.ConnectedComponent) {e : E},
      e ∈ cutFinset d (compVerts c) → e ∉ B →
      ((d e).1 ∈ compVerts c ∧ (d e).2 ∈ U) ∨ ((d e).2 ∈ compVerts c ∧ (d e).1 ∈ U) := by
    intro c e hcut hnotB
    simp only [cutFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hcut
    rcases hcut with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · left
      refine ⟨h1, ?_⟩
      by_contra h2notU
      have h2D : (d e).2 ∈ D.verts := by
        rw [hDverts]
        exact ⟨Set.mem_univ _, h2notU⟩
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      obtain ⟨h1D, hc1⟩ := h1
      have h1notU : (d e).1 ∉ U := by
        rw [hDverts] at h1D
        exact h1D.2
      have hGadj : G'.Adj (d e).1 (d e).2 := ⟨hloop e, e, hnotB, Or.inl rfl⟩
      have hDadj : D.Adj (d e).1 (d e).2 := by
        rw [SimpleGraph.Subgraph.deleteVerts_adj]
        exact ⟨Set.mem_univ _, h1notU, Set.mem_univ _, h2notU, hGadj⟩
      have hHadj : H.Adj ⟨(d e).1, h1D⟩ ⟨(d e).2, h2D⟩ := hDadj
      have hmk2 : H.connectedComponentMk ⟨(d e).2, h2D⟩ = c :=
        (SimpleGraph.ConnectedComponent.eq.mpr hHadj.symm.reachable).trans hc1
      exact h2 (by simp [compVerts, h2D, hmk2])
    · right
      refine ⟨h2, ?_⟩
      by_contra h1notU
      have h1D : (d e).1 ∈ D.verts := by
        rw [hDverts]
        exact ⟨Set.mem_univ _, h1notU⟩
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      obtain ⟨h2D, hc2⟩ := h2
      have h2notU : (d e).2 ∉ U := by
        rw [hDverts] at h2D
        exact h2D.2
      have hGadj : G'.Adj (d e).2 (d e).1 := ⟨(hloop e).symm, e, hnotB, Or.inr rfl⟩
      have hDadj : D.Adj (d e).2 (d e).1 := by
        rw [SimpleGraph.Subgraph.deleteVerts_adj]
        exact ⟨Set.mem_univ _, h2notU, Set.mem_univ _, h1notU, hGadj⟩
      have hHadj : H.Adj ⟨(d e).2, h2D⟩ ⟨(d e).1, h1D⟩ := hDadj
      have hmk1 : H.connectedComponentMk ⟨(d e).1, h1D⟩ = c :=
        (SimpleGraph.ConnectedComponent.eq.mpr hHadj.symm.reachable).trans hc2
      exact h1 (by simp [compVerts, h1D, hmk1])
  have hsum_ge : 3 * O.card ≤ ∑ c ∈ O, (cutFinset d (compVerts c)).card := by
    calc
      3 * O.card = ∑ _c ∈ O, 3 := by simp [mul_comm]
      _ ≤ ∑ c ∈ O, (cutFinset d (compVerts c)).card :=
        Finset.sum_le_sum fun c hc => hcut_ge3 c hc
  have hsplit_sum :
      (∑ c ∈ O, (cutFinset d (compVerts c)).card) =
        (∑ c ∈ O, ((cutFinset d (compVerts c)).filter (· ∈ B)).card) +
          (∑ c ∈ O, ((cutFinset d (compVerts c)).filter (· ∉ B)).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hdisj : Disjoint ((cutFinset d (compVerts c)).filter (· ∈ B))
        ((cutFinset d (compVerts c)).filter (· ∉ B)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : (cutFinset d (compVerts c)).filter (· ∈ B) ∪
        (cutFinset d (compVerts c)).filter (· ∉ B) = cutFinset d (compVerts c) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hB_bound :
      (∑ c ∈ O, ((cutFinset d (compVerts c)).filter (· ∈ B)).card) ≤ 2 * B.ncard := by
    let Bf : Finset E := B.toFinset
    have hBf_card : Bf.card = B.ncard := by
      rw [← Set.ncard_coe_finset]
      simp [Bf]
    have hswap :
        (∑ c ∈ O, ((cutFinset d (compVerts c)).filter (· ∈ B)).card) =
          ∑ e ∈ Bf, (O.filter fun c => e ∈ cutFinset d (compVerts c)).card := by
      calc
        (∑ c ∈ O, ((cutFinset d (compVerts c)).filter (· ∈ B)).card)
            = ∑ c ∈ O, (Bf.filter fun e => e ∈ cutFinset d (compVerts c)).card := by
              refine Finset.sum_congr rfl fun c _ => ?_
              congr 1
              ext e
              simp [Bf, and_comm]
        _ = ∑ c ∈ O, ∑ e ∈ Bf, if e ∈ cutFinset d (compVerts c) then 1 else 0 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.card_filter]
        _ = ∑ e ∈ Bf, ∑ c ∈ O, if e ∈ cutFinset d (compVerts c) then 1 else 0 := by
              rw [Finset.sum_comm]
        _ = ∑ e ∈ Bf, (O.filter fun c => e ∈ cutFinset d (compVerts c)).card := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.card_filter]
    rw [hswap, ← hBf_card]
    calc
      (∑ e ∈ Bf, (O.filter fun c => e ∈ cutFinset d (compVerts c)).card)
          ≤ ∑ _e ∈ Bf, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            let S1 := O.filter fun c => (d e).1 ∈ compVerts c
            let S2 := O.filter fun c => (d e).2 ∈ compVerts c
            have hsub : (O.filter fun c => e ∈ cutFinset d (compVerts c)) ⊆ S1 ∪ S2 := by
              intro c hc
              simp only [Finset.mem_filter, cutFinset, Finset.mem_univ, true_and] at hc
              rw [Finset.mem_union]
              rcases hc.2 with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hc.1, h1⟩)
              · exact Or.inr (Finset.mem_filter.mpr ⟨hc.1, h2⟩)
            have hS1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun c1 h1 c2 h2 =>
              hcomp_disj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            have hS2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun c1 h1 c2 h2 =>
              hcomp_disj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            calc
              (O.filter fun c => e ∈ cutFinset d (compVerts c)).card
                  ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
              _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
              _ ≤ 1 + 1 := add_le_add hS1 hS2
      _ = 2 * Bf.card := by simp [mul_comm]
  have hU_bound :
      (∑ c ∈ O, ((cutFinset d (compVerts c)).filter (· ∉ B)).card) ≤ 3 * U.ncard := by
    let Uf : Finset V := U.toFinset
    have hUf_card : Uf.card = U.ncard := by
      rw [← Set.ncard_coe_finset]
      simp [Uf]
    let cross (c : H.ConnectedComponent) (u : V) : Finset E :=
      Finset.univ.filter fun e =>
        ((d e).1 ∈ compVerts c ∧ (d e).2 = u) ∨ ((d e).2 ∈ compVerts c ∧ (d e).1 = u)
    have hcover : ∀ c ∈ O,
        ((cutFinset d (compVerts c)).filter (· ∉ B)).card ≤
          ∑ u ∈ Uf, (cross c u).card := by
      intro c _
      have hsub :
          (cutFinset d (compVerts c)).filter (· ∉ B) ⊆ Uf.biUnion (cross c) := by
        intro e he
        rw [Finset.mem_filter] at he
        rcases hcut_notB_to_U c he.1 he.2 with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · refine Finset.mem_biUnion.mpr ⟨(d e).2, by simpa [Uf] using h2, ?_⟩
          simp [cross, h1]
        · refine Finset.mem_biUnion.mpr ⟨(d e).1, by simpa [Uf] using h1, ?_⟩
          simp [cross, h2]
      calc
        ((cutFinset d (compVerts c)).filter (· ∉ B)).card
            ≤ (Uf.biUnion (cross c)).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ Uf, (cross c u).card := Finset.card_biUnion_le
    have hdisj : ∀ u ∈ Uf, Set.PairwiseDisjoint (O : Set H.ConnectedComponent) (fun c => cross c u) := by
      intro u _ c1 _ c2 _ hne
      change Disjoint (cross c1 u) (cross c2 u)
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      rcases he1 with ⟨h1, hu2⟩ | ⟨h1, hu1⟩
      · rcases he2 with ⟨h2, _⟩ | ⟨_, hu1'⟩
        · exact hne (hcomp_disj h1 h2)
        · exact hloop e (hu1'.trans hu2.symm)
      · rcases he2 with ⟨_, hu2'⟩ | ⟨h2, _⟩
        · exact hloop e (hu1.trans hu2'.symm)
        · exact hne (hcomp_disj h1 h2)
    have hsub_inc : ∀ u ∈ Uf, O.biUnion (fun c => cross c u) ⊆ incFinset d u := by
      intro u _ e he
      obtain ⟨c, _, hce⟩ := Finset.mem_biUnion.mp he
      simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and] at hce
      simp only [incFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hce with ⟨_, h2⟩ | ⟨_, h1⟩
      · exact Or.inr h2
      · exact Or.inl h1
    calc
      (∑ c ∈ O, ((cutFinset d (compVerts c)).filter (· ∉ B)).card)
          ≤ ∑ c ∈ O, ∑ u ∈ Uf, (cross c u).card := Finset.sum_le_sum hcover
      _ = ∑ u ∈ Uf, ∑ c ∈ O, (cross c u).card := Finset.sum_comm
      _ ≤ ∑ u ∈ Uf, 3 := by
            refine Finset.sum_le_sum fun u hu => ?_
            calc
              (∑ c ∈ O, (cross c u).card)
                  = (O.biUnion (fun c => cross c u)).card :=
                    (Finset.card_biUnion (hdisj u hu)).symm
              _ ≤ (incFinset d u).card := Finset.card_le_card (hsub_inc u hu)
              _ = 3 := by rw [card_incFinset_eq_degreeIn, hcubic u]
      _ = 3 * Uf.card := by simp [mul_comm]
      _ = 3 * U.ncard := by rw [hUf_card]
  omega
