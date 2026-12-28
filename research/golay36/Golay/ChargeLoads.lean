-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.ChargeFlow

/-! Lower bounds at vertices of loads zero, one and three. -/

namespace Golay.Core.Charge

variable {G : Core} {v e f g : ℕ}

private lemma zero_port (hv : v ∈ G.vs) (he : e ∈ G.star v)
    (hs : G.s v = 0) (hw : G.w e = 0) :
    -20 ≤ net G v e ∧ (G.x v e ≠ 3 → -13 ≤ net G v e) := by
  have hr := remote hv he
  have hb := fee_bounds G v e
  simp [net, pay, G.rev v hv e he, hs, hw]
  split_ifs <;> omega

lemma load_zero (h : G.Rules) (hv : v ∈ G.vs) (hs : G.s v = 0) :
    -51 ≤ ∑ i ∈ G.star v, net G v i := by
  obtain ⟨e,f,g,P⟩ := some_ports hv
  rw [P.sum]
  have hl := P.load
  have he := zero_port hv P.ve hs (by omega)
  have hf := zero_port hv P.vf hs (by omega)
  have hg := zero_port hv P.vg hs (by omega)
  have hef := h.triple v hv e P.ve f P.vf P.ef
  have heg := h.triple v hv e P.ve g P.vg P.eg
  have hfg := h.triple v hv f P.vf g P.vg P.fg
  omega

private lemma one_marked (hv : v ∈ G.vs) (he : e ∈ G.star v)
    (hs : G.s v = 1) (hw : G.w e = 1) :
    -10 ≤ net G v e ∧ (G.x v e ≠ 2 → -2 ≤ net G v e) := by
  have hr := remote hv he
  simp [net, pay, G.rev v hv e he, hs, hw]
  split_ifs <;> omega

private lemma one_empty (hv : v ∈ G.vs) (he : e ∈ G.star v)
    (hs : G.s v = 1) (hw : G.w e = 0) :
    -20 ≤ net G v e ∧ (G.x v e ≤ 1 → 0 ≤ net G v e) ∧
    (G.x v e ≤ 2 → -fee G v e ≤ net G v e) := by
  have hr := remote hv he
  have hb := fee_bounds G v e
  simp [net, pay, G.rev v hv e he, hs, hw]
  split_ifs <;> omega

lemma load_one (h : G.Rules) (hv : v ∈ G.vs) (hs : G.s v = 1) :
    -24 ≤ ∑ i ∈ G.star v, net G v i := by
  have hex : ∃ i ∈ G.star v, G.w i ≠ 0 := by
    by_contra! hn
    have hz : G.s v = 0 := Finset.sum_eq_zero hn
    omega
  obtain ⟨e,he,hw⟩ := hex
  obtain ⟨f,g,P⟩ := ports hv he
  rw [P.sum]
  have hl := P.load
  have me := one_marked hv he hs (by omega)
  have mf := one_empty hv P.vf hs (by omega)
  have mg := one_empty hv P.vg hs (by omega)
  have hef := h.triple v hv e he f P.vf P.ef
  have heg := h.triple v hv e he g P.vg P.eg
  have hfg := h.triple v hv f P.vf g P.vg P.fg
  by_cases high : 3 ≤ G.x v f ∨ 3 ≤ G.x v g
  · omega
  by_cases pair : G.x v f = 2 ∧ G.x v g = 2
  · obtain ⟨hf,hg⟩ := pair
    by_cases heavy : G.x v e = 2
    · have qf : twice G v f := ⟨e, he, P.ef, heavy, g, P.vg, P.fg.symm, hg, P.eg⟩
      have qg : twice G v g := ⟨e, he, P.eg, heavy, f, P.vf, P.fg, hf, P.ef⟩
      have af := fee_two hs qf
      have ag := fee_two hs qg
      omega
    · have af := fee_one hs (show beyond G v f from ⟨g,P.vg,P.fg.symm,hg⟩)
      have ag := fee_one hs (show beyond G v g from ⟨f,P.vf,P.fg,hf⟩)
      omega
  · have af := fee_bounds G v f
    have ag := fee_bounds G v g
    omega

private lemma three_port (h : G.Rules) (hv : v ∈ G.vs) (he : e ∈ G.star v)
    (hs : G.s v = 3) : net G v e = 20 - 10 * (G.w e : ℤ) := by
  have hr := remote hv he
  have hp := h.pair v hv e he
  have hw : G.w e ≤ 2 := G.two e
  simp [net, pay, G.rev v hv e he, hs]
  omega

lemma load_three (h : G.Rules) (hv : v ∈ G.vs) (hs : G.s v = 3) :
    30 ≤ ∑ i ∈ G.star v, net G v i := by
  obtain ⟨e,f,g,P⟩ := some_ports hv
  rw [P.sum, three_port h hv P.ve hs, three_port h hv P.vf hs, three_port h hv P.vg hs]
  have hl := P.load
  omega

end Golay.Core.Charge
