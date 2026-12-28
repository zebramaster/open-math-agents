-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A local cut argument for marked cubic multigraphs. We sum the nonnegative
weights 2 - w over touched edges. This sum counts two units for each
edge and subtracts the number of marks. Its submodularity will also
control the union of two extensions, even if that union contains cycles.
-/

namespace Golay.Core

open Finset

variable (G : Core) {ψ : State}

private def pot (E : Finset ℕ) := ∑ e ∈ E, (2 - G.w e)

private lemma pot_mono {E F : Finset ℕ} (h : E ⊆ F) :
    G.pot E ≤ G.pot F := sum_le_sum_of_subset h

private lemma pot_sum (E : Finset ℕ) :
    G.pot E + ∑ e ∈ E, G.w e = 2 * E.card := by
  unfold pot
  rw [← sum_add_distrib, sum_const_nat (m := 2), Nat.mul_comm]
  intro e _
  exact Nat.sub_add_cancel (G.two e)

private lemma pot_marks (U : Finset ℕ) :
    G.pot (G.edges U) + (G.marks U).card = 2 * (G.edges U).card := by
  unfold marks
  rw [card_biUnion (fun _ _ _ _ hij => G.disj _ _ hij)]
  exact G.pot_sum _

private lemma pot_star {v : ℕ} (hv : v ∈ G.vs) : G.pot (G.star v) + G.s v = 6 := by
  have h := G.pot_sum (G.star v)
  rw [G.deg v hv] at h
  exact h

private lemma edges_mono {U V : Finset ℕ} (h : U ⊆ V) :
    G.edges U ⊆ G.edges V := biUnion_subset_biUnion_of_subset_left _ h

private lemma marks_mono {U V : Finset ℕ} (h : U ⊆ V) :
    G.marks U ⊆ G.marks V := biUnion_subset_biUnion_of_subset_left _ (G.edges_mono h)

private lemma star_sub {v : ℕ} {U : Finset ℕ} (hv : v ∈ U) :
    G.star v ⊆ G.edges U := fun _ hi => mem_biUnion.mpr ⟨v, hv, hi⟩

private lemma load_le {v : ℕ} {U : Finset ℕ} (hv : v ∈ U) :
    G.s v ≤ (G.marks U).card := by
  unfold marks
  rw [card_biUnion (fun _ _ _ _ hij => G.disj _ _ hij)]
  exact sum_le_sum_of_subset (G.star_sub hv) (f := G.w)

private lemma weight_le {v e : ℕ} (he : e ∈ G.star v) : G.w e ≤ G.s v :=
  single_le_sum (f := G.w) (fun _ _ => Nat.zero_le _) he

private lemma weights_le {v e f : ℕ} (he : e ∈ G.star v) (hf : f ∈ G.star v)
    (hne : e ≠ f) : G.w e + G.w f ≤ G.s v := by
  rw [← sum_pair hne]
  exact sum_le_sum_of_subset (insert_subset he (singleton_subset_iff.mpr hf))

private lemma pot_submodular (U V : Finset ℕ) :
    G.pot (G.edges (U ∪ V)) + G.pot (G.edges (U ∩ V)) ≤
      G.pot (G.edges U) + G.pot (G.edges V) := by
  have h : G.edges (U ∩ V) ⊆ G.edges U ∩ G.edges V :=
    subset_inter (G.edges_mono inter_subset_left) (G.edges_mono inter_subset_right)
  have hu : G.edges (U ∪ V) = G.edges U ∪ G.edges V := union_biUnion
  rw [hu]
  exact (Nat.add_le_add_left (G.pot_mono h) _).trans_eq sum_union_inter

/-- When a cut costs at most five, every touched mark costs a full bit.
The final hypothesis accounts for truncated subtraction in `cost`. -/
private lemma tiny (h : G.Cuts ψ) {U : Finset ℕ} (hU : U ⊆ G.vs)
    (he : (G.edges U).card ≤ 8) (hb : 2 * (G.edges U).card ≤ 3 * U.card + 5)
    (hn : 0 < (G.marks U).card ∨ 3 * U.card ≤ 2 * (G.edges U).card) :
    3 * U.card ≤ G.pot (G.edges U) := by
  have hm := G.pot_marks U
  have hc := h.strong.small _ _ (h.cut U hU)
  unfold cost at hc
  omega

private lemma load_single (h : G.Cuts ψ) {v : ℕ} (hv : v ∈ G.vs) :
    G.s v ≤ 3 := by
  have hat : G.edges {v} = G.star v := singleton_biUnion
  have hcard : (G.edges {v}).card = 3 := hat ▸ G.deg v hv
  have hp := G.tiny h (singleton_subset_iff.mpr hv) (by omega)
    (by rw [card_singleton]; omega) (.inr (by rw [card_singleton]; omega))
  rw [card_singleton, hat] at hp
  have hs := G.pot_star hv
  omega

/-- Adding a vertex along one incident edge. Equalities track any further
edges returning to the old vertices, including parallel edges. -/
private structure Join (U : Finset ℕ) (v e : ℕ) : Prop where
  edge : e ∈ G.star v ∩ G.edges U
  count : (G.edges (insert v U)).card + (G.star v ∩ G.edges U).card =
    (G.edges U).card + 3
  bound : (G.edges (insert v U)).card ≤ (G.edges U).card + 2
  balance : G.pot (G.edges (insert v U)) + G.pot (G.star v ∩ G.edges U) +
    G.s v = G.pot (G.edges U) + 6
  grow : G.pot (G.edges (insert v U)) + (G.s v - G.w e) ≤ G.pot (G.edges U) + 4

private lemma join_at {U : Finset ℕ} {v e : ℕ} (hv : v ∈ G.vs)
    (he : e ∈ G.star v) (hb : e ∈ G.edges U) : G.Join U v e := by
  have hei := mem_inter.mpr ⟨he, hb⟩
  have hh : G.edges (insert v U) = G.star v ∪ G.edges U := biUnion_insert
  have hc := card_union_add_card_inter (G.star v) (G.edges U)
  rw [← hh, G.deg v hv, Nat.add_comm 3] at hc
  have hp : G.pot (G.edges (insert v U)) + G.pot (G.star v ∩ G.edges U) =
      G.pot (G.star v) + G.pot (G.edges U) := by
    rw [hh]
    exact sum_union_inter
  have hs := G.pot_star hv
  have hi := card_pos.mpr ⟨_, hei⟩
  have hw := G.weight_le he
  have ht : 2 - G.w e ≤ G.pot (G.star v ∩ G.edges U) :=
    single_le_sum (f := fun i => 2 - G.w i) (fun _ _ => Nat.zero_le _) hei
  exact ⟨hei, hc, by omega, by omega, by omega⟩

private lemma pot_pair {E : Finset ℕ} {e f : ℕ} (he : e ∈ E) (hf : f ∈ E)
    (hne : e ≠ f) : (2 - G.w e) + (2 - G.w f) ≤ G.pot E := by
  have h := G.pot_mono (show ({e, f} : Finset ℕ) ⊆ E from
    insert_subset he (singleton_subset_iff.mpr hf))
  unfold pot at h
  rw [sum_pair hne] at h
  exact h

private lemma join_tight {U : Finset ℕ} {v e : ℕ} (j : G.Join U v e)
    (hb : G.pot (G.edges U) + 4 ≤
      G.pot (G.edges (insert v U)) + (G.s v - G.w e))
    (hw : ∀ i ∈ G.star v ∩ G.edges U, G.w i ≤ 1) :
    G.star v ∩ G.edges U = {e} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr j.edge)
  intro f hf
  apply mem_singleton.mpr
  by_contra hne
  have h1 := G.pot_pair hf j.edge hne
  have h2 := j.balance
  have h3 := hw f hf
  have h4 := G.weight_le (mem_inter.mp j.edge).1
  omega

private lemma join_full {U : Finset ℕ} {v e : ℕ} (j : G.Join U v e)
    (hc : (G.edges (insert v U)).card = (G.edges U).card + 2) :
    G.star v ∩ G.edges U = {e} := by
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr j.edge)
  rw [card_singleton]
  have hi := j.count
  omega

private def base (v e : ℕ) := insert (G.other v e) ({v} : Finset ℕ)

private structure PairData (v e : ℕ) : Prop where
  sub : G.base v e ⊆ G.vs
  size : (G.base v e).card = 2
  joined : G.Join {v} (G.other v e) e
  lower : 6 ≤ G.pot (G.edges (G.base v e))
  upper : G.pot (G.edges (G.base v e)) + G.s v + G.x v e ≤ 10
  count : (G.edges (G.base v e)).card ≤ 5

private lemma pair_data (h : G.Cuts ψ) {v e : ℕ} (hv : v ∈ G.vs) (he : e ∈ G.star v) :
    G.PairData v e := by
  have hu := G.adj v hv e he
  have hs : G.base v e ⊆ G.vs := insert_subset hu (singleton_subset_iff.mpr hv)
  have hc : (G.base v e).card = 2 := card_pair (G.ne v hv e he)
  have hat : G.edges {v} = G.star v := singleton_biUnion
  have j := G.join_at (U := {v}) hu (G.flip v hv e he) (by rwa [hat])
  have hp : (G.edges (G.base v e)).card ≤ 5 := by
    have hj := j.bound
    rw [hat, G.deg v hv] at hj
    exact hj
  have hl : 3 ≤ (G.edges (G.base v e)).card := by
    rw [← G.deg v hv]
    exact card_le_card (G.star_sub (by simp [base]))
  have hlow := G.tiny h hs (by omega) (by omega) (.inr (by omega))
  refine ⟨hs, hc, j, by omega, ?_, hp⟩
  have hg := j.grow
  rw [hat] at hg
  have hpot := G.pot_star hv
  unfold base x
  omega

private lemma load_pair (h : G.Cuts ψ) {v e : ℕ} (hv : v ∈ G.vs) (he : e ∈ G.star v) :
    G.s v + G.x v e ≤ 4 := by
  have hp := G.pair_data h hv he
  have hu := hp.upper
  have hl := hp.lower
  omega

private lemma parallel (h : G.Cuts ψ) {v e f : ℕ} (hv : v ∈ G.vs)
    (he : e ∈ G.star v) (hf : f ∈ G.star v) (hne : e ≠ f)
    (heq : G.other v f = G.other v e) : G.s v + G.x v e + G.x v f ≤ 5 := by
  have hp := G.pair_data h hv he
  have h1 := hp.joined.balance
  have h2 := hp.joined.count
  have h3 := hp.joined.edge
  have h4 := hp.lower
  have hat : G.edges {v} = G.star v := singleton_biUnion
  rw [hat] at h1 h2 h3
  have h5 := G.flip v hv f hf
  rw [heq] at h5
  have h6 := mem_inter.mpr ⟨h5, hf⟩
  have h7 := G.pot_pair h3 h6 hne
  have h8 := one_lt_card.mpr ⟨_, h3, _, h6, hne⟩
  have h9 := G.pot_star hv
  have h10 := G.pot_marks (G.base v e)
  have h11 := G.load_le (show G.other v e ∈ G.base v e from mem_insert_self _ _)
  rw [G.deg v hv] at h2
  have h12 := G.weight_le h5
  have h13 := G.weight_le (mem_inter.mp h3).1
  unfold base at h4 h10 h11
  unfold x
  rw [heq]
  omega

private lemma load_triple (h : G.Cuts ψ) {v e f : ℕ} (hv : v ∈ G.vs)
    (he : e ∈ G.star v) (hf : f ∈ G.star v) (hne : e ≠ f) :
    G.s v + G.x v e + G.x v f ≤ 5 := by
  by_cases heq : G.other v f = G.other v e
  · exact G.parallel h hv he hf hne heq
  have hp := G.pair_data h hv he
  have hn : G.other v f ∉ G.base v e := by simp [base, heq, G.ne v hv f hf]
  have hsub := insert_subset (G.adj v hv f hf) hp.sub
  have hsize := card_insert_of_notMem hn
  rw [hp.size] at hsize
  have j := G.join_at (U := G.base v e) (G.adj v hv f hf) (G.flip v hv f hf)
    (G.star_sub (by simp [base]) hf)
  have hbound := j.bound.trans (Nat.add_le_add_right hp.count 2)
  have hj := j.grow
  have hu := hp.upper
  by_cases hpos : 0 < (G.marks (insert (G.other v f) (G.base v e))).card
  · have hl := G.tiny h hsub (by omega) (by omega) (.inl hpos)
    unfold x at *
    omega
  · have hm := G.load_le (show G.other v f ∈ insert (G.other v f) (G.base v e)
        from mem_insert_self _ _)
    have hb := G.load_pair h hv he
    unfold x at hb ⊢
    omega

/-- A tight pair has a single edge between its endpoints and four marks. -/
private structure Tight (P : Finset ℕ) (e : ℕ) : Prop where
  sub : P ⊆ G.vs
  size : P.card = 2
  count : (G.edges P).card = 5
  value : G.pot (G.edges P) = 6
  mass : (G.marks P).card = 4
  start : ∀ u ∈ G.vs, e ∈ G.star u → u ∈ P
  exit : ∀ u ∈ P, ∀ f ∈ G.star u, f ≠ e → G.other u f ∉ P

private lemma tight_pair (h : G.Cuts ψ) {v e : ℕ} (hv : v ∈ G.vs) (he : e ∈ G.star v)
    (hs : G.s v = 2) (hw : ∀ i ∈ G.star v, G.w i ≤ 1) (hx : G.x v e = 2) :
    G.Tight (G.base v e) e := by
  have hp := G.pair_data h hv he
  have hl := hp.lower
  have hu := hp.upper
  have hpot : G.pot (G.edges (G.base v e)) = 6 := by omega
  have hat : G.edges {v} = G.star v := singleton_biUnion
  have hsingle := G.pot_star hv
  have hjoin := G.join_tight hp.joined (by
    rw [hat]
    unfold base at hpot
    unfold x at hx
    omega) (by
    rw [hat]
    exact fun i hi => hw i (mem_inter.mp hi).2)
  have hc := hp.joined.count
  rw [hjoin, card_singleton, hat, G.deg v hv] at hc
  have hn : (G.edges (G.base v e)).card = 5 := by unfold base; omega
  have hm := G.pot_marks (G.base v e)
  refine ⟨hp.sub, hp.size, hn, hpot, by omega, ?_, ?_⟩
  · intro u hu' heu
    rcases G.ends v hv e he u hu' heu with h1 | h1 <;> simp [base, h1]
  · intro u hu' f hf hne hback
    have hne' := G.ne u (hp.sub hu') f hf
    have hf' := G.flip u (hp.sub hu') f hf
    apply hne
    apply mem_singleton.mp
    rw [hat] at hjoin
    rw [← hjoin]
    simp only [base, mem_insert, mem_singleton] at hu' hback
    rcases hu' with rfl | rfl <;> rcases hback with h1 | h1
    · exact (hne' h1).elim
    · rw [h1] at hf'
      exact mem_inter.mpr ⟨hf, hf'⟩
    · rw [h1] at hf'
      exact mem_inter.mpr ⟨hf', hf⟩
    · exact (hne' h1).elim

/-- A cheap extension step adds one mark and cannot make a cycle. -/
private structure Three (P : Finset ℕ) (k f : ℕ) : Prop where
  sub : insert k P ⊆ G.vs
  fresh : k ∉ P
  size : (insert k P).card = 3
  count : (G.edges (insert k P)).card = 7
  value : G.pot (G.edges (insert k P)) = 9
  mass : (G.marks (insert k P)).card = 5
  link : G.star k ∩ G.edges P = {f}

private lemma third (h : G.Cuts ψ) {P : Finset ℕ} {e u f g : ℕ}
    (t : G.Tight P e) (a : G.Ext e u f g) : G.Three P (G.other u f) f := by
  have hu := t.start u a.mem a.start
  have hk := G.adj u a.mem f a.step
  have hf := G.flip u a.mem f a.step
  have hn := t.exit u hu f a.step a.diff
  have hU := insert_subset hk t.sub
  have hc := card_insert_of_notMem hn
  rw [t.size] at hc
  have j := G.join_at hk hf (G.star_sub hu a.step)
  have hb := j.bound
  rw [t.count] at hb
  have hm := card_le_card (G.marks_mono (subset_insert (G.other u f) P))
  rw [t.mass] at hm
  have hl := G.tiny h hU (by omega) (by omega) (.inl (by omega))
  have hx := a.one
  unfold x at hx
  have hg := j.grow
  rw [t.value, hx] at hg
  have hpot : G.pot (G.edges (insert (G.other u f) P)) = 9 := by omega
  have hall : ∀ i ∈ G.star (G.other u f), G.w i ≤ 1 := by
    intro i hi
    by_cases hei : i = f
    · exact hei.symm ▸ a.cheap
    have hh := G.weights_le hi hf hei
    omega
  have hj := G.join_tight j (by rw [t.value, hx, hpot])
    (fun i hi => hall i (mem_inter.mp hi).1)
  have hc' := j.count
  rw [hj, card_singleton, t.count] at hc'
  have hm' := G.pot_marks (insert (G.other u f) P)
  exact ⟨hU, hn, hc, by omega, hpot, by omega, hj⟩

/-- The four vertices realizing an extension saturate the six-bit bound. -/
private structure Quad (P A : Finset ℕ) : Prop where
  sub : A ⊆ G.vs
  inc : P ⊆ A
  size : A.card = 4
  value : G.pot (G.edges A) = 11
  mass : (G.marks A).card = 7
  cost_eq : G.cost A = 6

private structure Path (P : Finset ℕ) (k z f g : ℕ) : Prop where
  quad : G.Quad P (insert z (insert k P))
  new_k : k ∉ P
  new_z : z ∉ insert k P
  first : G.star k ∩ G.edges P = {f}
  second : G.star z ∩ G.edges (insert k P) = {g}
  last : g ∈ G.star k
  diff : g ≠ f

private lemma fourth (h : G.Cuts ψ) {P : Finset ℕ} {k f g : ℕ} (t : G.Three P k f)
    (hg : g ∈ G.star k) (hne : g ≠ f) (hx : G.x k g = 2) :
    G.Path P k (G.other k g) f g := by
  have hmem : k ∈ insert k P := mem_insert_self _ _
  have hk := t.sub hmem
  have hz := G.adj k hk g hg
  have hn : G.other k g ∉ insert k P := by
    intro hin
    rcases mem_insert.mp hin with h1 | h1
    · exact G.ne k hk g hg h1
    apply hne
    apply mem_singleton.mp
    rw [← t.link]
    exact mem_inter.mpr ⟨hg, G.star_sub h1 (G.flip k hk g hg)⟩
  have hU := insert_subset hz t.sub
  have hc := card_insert_of_notMem hn
  rw [t.size] at hc
  have j := G.join_at hz (G.flip k hk g hg) (G.star_sub hmem hg)
  have hb := j.bound
  rw [t.count] at hb
  have hm := card_le_card (G.marks_mono (subset_insert (G.other k g) (insert k P)))
  rw [t.mass] at hm
  unfold x at hx
  have htop := j.grow
  rw [t.value, hx] at htop
  have he : (G.edges (insert (G.other k g) (insert k P))).card = 9 := by
    by_contra he
    have hl := G.tiny h hU (by omega) (by omega) (.inl (by omega))
    omega
  have hj := G.join_full j (by rw [t.count, he])
  have hv := j.balance
  rw [hj, t.value] at hv
  have hsing : G.pot {g} = 2 - G.w g := sum_singleton _ _
  rw [hsing] at hv
  have hw : G.w g ≤ 2 := G.two g
  have hm' := G.pot_marks (insert (G.other k g) (insert k P))
  refine ⟨?_, t.fresh, hn, t.link, hj, hg, hne⟩
  exact ⟨hU, Subset.trans (subset_insert k P) (subset_insert _ _),
    hc, by omega, by omega, by unfold cost; omega⟩

private lemma extension_path (h : G.Cuts ψ) {P : Finset ℕ} {e u f g : ℕ}
    (t : G.Tight P e) (a : G.Ext e u f g) :
    G.Path P (G.other u f) (G.other (G.other u f) g) f g :=
  G.fourth h (G.third h t a) a.last a.fresh a.two

private lemma quad_cut (h : G.Cuts ψ) {P A : Finset ℕ} (a : G.Quad P A) :
    HasCut ψ (G.marks A) 6 := by
  rw [← a.cost_eq]
  exact h.cut A a.sub

/-- Two paths extending one pair have four common marks. The seven-mark
overlap condition therefore makes their entire mark sets equal. -/
private lemma common_marks (h : G.Cuts ψ) {P A B : Finset ℕ} {e : ℕ}
    (t : G.Tight P e) (a : G.Quad P A) (b : G.Quad P B) : G.marks A = G.marks B := by
  have hsub := subset_inter (G.marks_mono a.inc) (G.marks_mono b.inc)
  apply h.strong.overlap _ _ a.mass b.mass (G.quad_cut h a) (G.quad_cut h b)
  rw [← t.mass]
  exact card_le_card hsub

/-- For a proper intersection with at least the starting pair, the
potential covers three units per vertex. With three vertices and at
most seven marks this also holds for a disconnected intersection. -/
private lemma common_lower (h : G.Cuts ψ) {P A I : Finset ℕ} {e : ℕ}
    (t : G.Tight P e) (a : G.Quad P A) (hP : P ⊆ I) (hA : I ⊆ A) (hi : I.card < 4) :
    3 * I.card ≤ G.pot (G.edges I) := by
  have hlo := card_le_card hP
  rw [t.size] at hlo
  by_cases h2 : I.card = 2
  · have heq := eq_of_subset_of_card_le hP (by rw [t.size, h2])
    rw [← heq, t.size, t.value]
  have hmax := card_le_card (G.marks_mono hA)
  rw [a.mass] at hmax
  have hmin := card_le_card (G.marks_mono hP)
  rw [t.mass] at hmin
  have hs := G.pot_marks I
  by_contra hlt
  have hh := G.tiny h (Subset.trans hA a.sub) (by omega) (by omega) (.inl (by omega))
  exact hlt hh

/-- Distinct four-vertex sets cannot realize the same seven marks. For the
union the potential can fall short by only one unit, whereas each of the
two paths contributes a deficit of one. -/
private lemma common_set (h : G.Cuts ψ) {P A B : Finset ℕ} {e : ℕ}
    (t : G.Tight P e) (a : G.Quad P A) (b : G.Quad P B) : A = B := by
  by_cases hi : (A ∩ B).card < 4
  · have hlow := G.common_lower h t a (subset_inter a.inc b.inc) inter_subset_left hi
    have heq := G.common_marks h t a b
    have hmarks : G.marks (A ∪ B) = G.marks A ∪ G.marks B := by
      unfold marks edges
      rw [union_biUnion, union_biUnion]
    rw [heq, union_idempotent] at hmarks
    have hu := G.pot_marks (A ∪ B)
    rw [hmarks, b.mass] at hu
    have hc := h.strong.small _ _ (h.cut (A ∪ B) (union_subset a.sub b.sub))
    rw [hmarks, b.mass] at hc
    unfold cost at hc
    have hsub := G.pot_submodular A B
    rw [a.value, b.value] at hsub
    have hcard := card_union_add_card_inter A B
    rw [a.size, b.size] at hcard
    omega
  · have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by rw [a.size]; omega)
    have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by rw [b.size]; omega)
    exact h1.symm.trans h2

/-- The only new vertex with an edge to the pair is the first one.
The singleton intersections then determine both edge indices. -/
private lemma recover (h : G.Cuts ψ) {P : Finset ℕ} {e k z f g k' z' f' g' : ℕ}
    (t : G.Tight P e) (a : G.Path P k z f g) (b : G.Path P k' z' f' g') :
    k = k' ∧ f = f' ∧ g = g' := by
  have heq := G.common_set h t a.quad b.quad
  have hh : k' ∈ insert z (insert k P) := by rw [heq]; simp
  have hkk : k' = k := by
    rcases mem_insert.mp hh with h1 | h1
    · have hf : f' ∈ G.star z ∩ G.edges P := by rw [← h1, b.first]; simp
      have hu := G.edges_mono (subset_insert k P) (mem_inter.mp hf).2
      have hw : f' ∈ G.star z ∩ G.edges (insert k P) :=
        mem_inter.mpr ⟨(mem_inter.mp hf).1, hu⟩
      rw [a.second, mem_singleton] at hw
      have hg : g ∈ G.star k ∩ G.edges P :=
        mem_inter.mpr ⟨a.last, hw ▸ (mem_inter.mp hf).2⟩
      rw [a.first, mem_singleton] at hg
      exact (a.diff hg).elim
    exact (mem_insert.mp h1).resolve_right b.new_k
  subst k'
  have hz : z ∈ insert z' (insert k P) := by rw [← heq]; simp
  have hzz := (mem_insert.mp hz).resolve_right a.new_z
  subst z'
  exact ⟨rfl, singleton_inj.mp (a.first.symm.trans b.first),
    singleton_inj.mp (a.second.symm.trans b.second)⟩

theorem rules_of_cuts (h : G.Cuts ψ) : G.Rules where
  single _ hv := G.load_single h hv
  pair _ hv _ he := G.load_pair h hv he
  triple _ hv _ he _ hf hne := G.load_triple h hv he hf hne
  unique v hv e he hs hw hx u f g u' f' g' a b := by
    have t := G.tight_pair h hv he hs hw hx
    obtain ⟨hk, hf, hg⟩ := G.recover h t (G.extension_path h t a) (G.extension_path h t b)
    refine ⟨?_, hf, hg⟩
    calc
      u = G.other (G.other u f) f := (G.rev u a.mem f a.step).symm
      _ = G.other (G.other u' f') f' := by rw [hk, hf]
      _ = u' := G.rev u' b.mem f' b.step

end Golay.Core
