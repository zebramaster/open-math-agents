-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.ChargeFlow

/-! The load-two cases. The uniqueness rule is used only for an active B. -/

namespace Golay.Core.Charge

open scoped Classical
variable {G : Core} {v e f g : ℕ}

private lemma zero_edge (hv : v ∈ G.vs) (he : e ∈ G.star v)
    (hs : G.s v = 2) (hw : G.w e = 0) (hx : G.x v e ≤ 2) :
    -1 ≤ net G v e ∧ (G.x v e ≤ 1 → 7 ≤ net G v e) := by
  have hr := remote hv he
  have hb := fee_bounds G (G.other v e) e
  simp [net, pay, G.rev v hv e he, hs, hw]
  split_ifs <;> omega

/-- With weights 2,0,0 at least one zero edge pays seven or more. -/
private lemma double_edge (h : G.Rules) (hv : v ∈ G.vs) (hs : G.s v = 2)
    (he : e ∈ G.star v) (hw : G.w e = 2) :
    3 ≤ ∑ i ∈ G.star v, net G v i := by
  obtain ⟨f,g,P⟩ := ports hv he
  rw [P.sum]
  have hl := P.load
  have hfg := h.triple v hv f P.vf g P.vg P.fg
  have pf := h.pair v hv f P.vf
  have pg := h.pair v hv g P.vg
  have nf := zero_edge hv P.vf hs (by omega) (by omega)
  have ng := zero_edge hv P.vg hs (by omega) (by omega)
  have ne : net G v e = 0 := by simp [net, pay, hs, hw]
  omega

private lemma inactive_port (h : G.Rules) (hv : v ∈ G.vs) (he : e ∈ G.star v)
    (hs : G.s v = 2) (hw : G.w e ≤ 1) (ha : ¬ tight G v) :
    7 - 9 * (G.w e : ℤ) ≤ net G v e := by
  have hp := h.pair v hv e he
  have hn : G.x v e ≠ 2 := fun hx => ha ⟨e, he, hx⟩
  have hx : G.x v e ≤ 1 := by omega
  by_cases hz : G.w e = 0
  · have hb := (zero_edge hv he hs hz (by omega)).2 hx
    omega
  · have hr := remote hv he
    have ho : G.w e = 1 := by omega
    simp [net, pay, G.rev v hv e he, hs, ho, ha]
    split_ifs <;> omega

private lemma inactive (h : G.Rules) (hv : v ∈ G.vs) (hs : G.s v = 2)
    (hw : ∀ i ∈ G.star v, G.w i ≤ 1) (ha : ¬ tight G v) :
    3 ≤ ∑ i ∈ G.star v, net G v i := by
  obtain ⟨e,f,g,P⟩ := some_ports hv
  rw [P.sum]
  have hl := P.load
  have ne := inactive_port h hv P.ve hs (hw e P.ve) ha
  have nf := inactive_port h hv P.vf hs (hw f P.vf) ha
  have ng := inactive_port h hv P.vg hs (hw g P.vg) ha
  omega

private structure Active (G : Core) (v e : ℕ) : Prop where
  mem : v ∈ G.vs
  start : e ∈ G.star v
  load : G.s v = 2
  small : ∀ i ∈ G.star v, G.w i ≤ 1
  high : G.x v e = 2

private lemma Active.unique (A : Active G v e) (h : G.Rules) {u u' f' g' : ℕ}
    (a : G.Ext e u f g) (b : G.Ext e u' f' g') : u = u' ∧ f = f' ∧ g = g' :=
  h.unique v A.mem e A.start A.load A.small A.high u f g u' f' g' a b

/-- If a paired B has an extension it pays the extra unit and receives none.
A tight edge of weight one always costs ten. -/
private lemma Active.main (A : Active G v e) (h : G.Rules) :
    -1 - 9 * (G.w e : ℤ) ≤ net G v e ∧
    (claim G v e → 1 - 11 * (G.w e : ℤ) ≤ net G v e) := by
  have hr := remote A.mem A.start
  have hx := A.high
  have hw := A.small e A.start
  by_cases hz : G.w e = 0
  · have hu : G.s (G.other v e) = 2 := by omega
    refine ⟨?_, ?_⟩
    · have hb := (zero_edge A.mem A.start A.load hz (by omega)).1
      omega
    · intro hc
      have hn : ¬ claim G (G.other v e) e := by
        obtain ⟨f,g,a⟩ := hc
        rintro ⟨f',g',b⟩
        exact G.ne v A.mem e A.start (A.unique h b a).1
      simp [net, pay, G.rev v A.mem e A.start, A.load, hz, hu, hc, hn]
  · have ho : G.w e = 1 := by omega
    have hu : G.s (G.other v e) = 3 := by omega
    simp [net, pay, A.load, ho, hu]


/-- A discount on a non-tight port witnesses an extension. A discount of
six at a load-one neighbor would witness two, so the discount is at most two. -/
private lemma Active.side (A : Active G v e) (h : G.Rules)
    (hf : f ∈ G.star v) (hne : f ≠ e) :
    11 - 11 * (G.w f : ℤ) ≤ net G v f ∧
    (13 - 11 * (G.w f : ℤ) ≤ net G v f ∨ ∃ g, G.Ext e v f g) := by
  have hl := A.load
  have hx := A.high
  have hw := A.small f hf
  have hr := remote A.mem hf
  have hp := h.triple v A.mem e A.start f hf hne.symm
  have hlo : G.x v f ≤ 1 := by omega
  have ext : G.x v f = 1 → ∀ g ∈ G.star (G.other v f), g ≠ f →
      G.x (G.other v f) g = 2 → G.Ext e v f g :=
    fun h1 g hg hn h2 => ⟨A.mem, A.start, hf, hne, hw, h1, hg, hn, h2⟩
  by_cases hz : G.w f = 0
  · have hu : G.s (G.other v f) ≤ 1 := by omega
    have hne2 : G.s (G.other v f) ≠ 2 := by omega
    have hne3 : G.s (G.other v f) ≠ 3 := by omega
    have hn : net G v f = fee G (G.other v f) f := by
      simp [net, pay, hl, hz, hu, hne2, hne3]
    rw [hn]
    by_cases h1 : G.s (G.other v f) = 1
    · have make := ext (by omega)
      have notTwo : ¬ twice G (G.other v f) f := by
        rintro ⟨i,hi,ni,xi,j,hj,nj,xj,ne⟩
        exact ne (A.unique h (make i hi ni xi) (make j hj nj xj)).2.2
      by_cases hb : beyond G (G.other v f) f
      · have hf11 : fee G (G.other v f) f = 11 := by simp [fee,h1,notTwo,hb]
        obtain ⟨i,hi,ni,xi⟩ := hb
        exact ⟨by omega, Or.inr ⟨i,make i hi ni xi⟩⟩
      · have hf13 : fee G (G.other v f) f = 13 := by simp [fee,h1,notTwo,hb]
        exact ⟨by omega, Or.inl (by omega)⟩
    · have hf13 : fee G (G.other v f) f = 13 := by simp [fee,h1]
      exact ⟨by omega, Or.inl (by omega)⟩
  · have ho : G.w f = 1 := by omega
    have ht : tight G v := ⟨e,A.start,hx⟩
    have hu : G.s (G.other v f) ≤ 2 := by omega
    have hne3 : G.s (G.other v f) ≠ 3 := by omega
    have hn : net G v f =
        if G.s (G.other v f) = 2 ∧ tight G (G.other v f) then 0 else 2 := by
      by_cases h2 : G.s (G.other v f) = 2
      · by_cases k : tight G (G.other v f) <;>
          simp [net, pay, G.rev v A.mem f hf, hl, ho, h2, k, ht]
      · simp [net, pay, hl, ho, hu, h2, hne3, ht]
    rw [hn]
    split
    · rename_i hh
      obtain ⟨h2,i,hi,xi⟩ := hh
      have ni : i ≠ f := by
        intro hni
        subst i
        unfold x at xi
        rw [G.rev v A.mem f hf, hl, ho] at xi
        omega
      exact ⟨by omega, Or.inr ⟨i,ext (by omega) i hi ni xi⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩

private lemma Active.bound (A : Active G v e) (h : G.Rules) :
    3 ≤ ∑ i ∈ G.star v, net G v i := by
  obtain ⟨f,g,P⟩ := ports A.mem A.start
  rw [P.sum]
  have hl := A.load
  have hw := P.load
  obtain ⟨me,ce⟩ := A.main h
  obtain ⟨mf,cf⟩ := A.side h P.vf P.ef.symm
  obtain ⟨mg,cg⟩ := A.side h P.vg P.eg.symm
  rcases cf with pf | ⟨i,hi⟩ <;> rcases cg with pg | ⟨j,hj⟩
  · omega
  · have hc := ce ⟨g,j,hj⟩
    omega
  · have hc := ce ⟨f,i,hi⟩
    omega
  · exact False.elim (P.fg (A.unique h hi hj).2.1)

lemma load_two (h : G.Rules) (hv : v ∈ G.vs) (hs : G.s v = 2) :
    3 ≤ ∑ i ∈ G.star v, net G v i := by
  by_cases hw : ∀ i ∈ G.star v, G.w i ≤ 1
  · by_cases ht : tight G v
    · obtain ⟨e,he,hx⟩ := ht
      exact Active.bound ⟨hv,he,hs,hw,hx⟩ h
    · exact inactive h hv hs hw ht
  · push Not at hw
    obtain ⟨e,he,hl⟩ := hw
    have hu : G.w e ≤ 2 := G.two e
    exact double_edge h hv hs he (by omega)

end Golay.Core.Charge
