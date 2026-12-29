import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1

-- Proof of step metric-tsp-subtour-lp-integrality-gap.R1.H2.R1.H2.R1.H2
-- Credit: @zebramaster

/-!
Tight detecting cut for extreme points of the metric TSP subtour-elimination polytope

Given an extreme point `x` of the subtour-elimination polytope on `K_n` (`n ≥ 3`) and a nonzero
degree-preserving perturbation `d` supported strictly on fractional edges `0 < x e < 1`, if every
tight subtour cut `S` (`x(δ(S)) = 2`) satisfied `d(δ(S)) = 0`, then `x ± ε • d` would remain
feasible for a sufficiently small `ε > 0`, contradicting extremality of `x`.

Hence some nontrivial cut `S` satisfies `x(δ(S)) = 2` and `d(δ(S)) ≠ 0`. Since `d` is supported
on fractional edges, `δ(S)` contains a fractional edge and `fractional_mass` gives `2 ≤ |F(δ(S))|`.
By `incidence`, `S` and `Sᶜ` each satisfy `2 * x(I(S)) + x(δ(S)) = 2 * |S|` and
`2 * d(I(S)) + d(δ(S)) = 0`. Thus `d(δ(S)) ≠ 0` rules out `|S| = 1` (by degree balance) and
`|S| = 2` (since `x(I(S)) = 1` forces the unique internal edge to have `x e = 1` and `d e = 0`),
giving `3 ≤ |S|` and `3 ≤ |Sᶜ|`. Finally `d(I(S)) ≠ 0` ensures `F(I(S))` is nonempty with integral
total weight `x(I(S)) = |S| - 1`, so `fractional_mass` yields `2 ≤ |F(I(S))|` and symmetrically
`2 ≤ |F(I(Sᶜ))|`.
-/

open Finset OMA.S_metric_tsp_subtour_lp_integrality_gap
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1 (edge_upper)
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1 (fractional_mass endpoints incidence)

namespace OMA.Proof_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H2

private lemma exists_pos_le_all {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ)
    (hg : ∀ a ∈ s, 0 < g a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε ≤ g a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨ε, hε, hle⟩ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    have hga : 0 < g a := hg a (Finset.mem_insert_self a s)
    refine ⟨min ε (g a), lt_min hε hga, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle b hbs)

private lemma cut_compl {n : ℕ} (S : Finset (Fin n)) : cut n Sᶜ = cut n S := by
  ext e
  simp only [cut, Finset.mem_filter]
  constructor <;> rintro ⟨he, hc⟩ <;> refine ⟨he, ?_⟩
  · have h2 : (univ.filter fun v : Fin n => v ∈ e).card = 2 := endpoints he
    have hdisj : Disjoint (S.filter fun v => v ∈ e) (Sᶜ.filter fun v => v ∈ e) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hv2).1) (Finset.mem_filter.mp hv1).1
    have hunion : (S.filter fun v => v ∈ e) ∪ (Sᶜ.filter fun v => v ∈ e) =
        univ.filter fun v => v ∈ e := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      by_cases hv : v ∈ S <;> simp [hv]
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, h2] at hadd
    omega
  · have h2 : (univ.filter fun v : Fin n => v ∈ e).card = 2 := endpoints he
    have hdisj : Disjoint (S.filter fun v => v ∈ e) (Sᶜ.filter fun v => v ∈ e) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hv2).1) (Finset.mem_filter.mp hv1).1
    have hunion : (S.filter fun v => v ∈ e) ∪ (Sᶜ.filter fun v => v ∈ e) =
        univ.filter fun v => v ∈ e := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      by_cases hv : v ∈ S <;> simp [hv]
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, h2] at hadd
    omega

private lemma incidence_split {n : ℕ} (S : Finset (Fin n)) (z : Sym2 (Fin n) → ℝ) :
    (∑ v ∈ S, ∑ e ∈ cut n {v}, z e) =
      2 * (∑ e ∈ (completeEdges n).filter (fun e => (S.filter fun v => v ∈ e).card = 2), z e) +
        ∑ e ∈ cut n S, z e := by
  rw [incidence S z]
  have hpt : ∀ e ∈ completeEdges n,
      ((S.filter fun v => v ∈ e).card : ℝ) * z e =
        (if (S.filter fun v => v ∈ e).card = 2 then 2 * z e else 0) +
        (if (S.filter fun v => v ∈ e).card = 1 then z e else 0) := by
    intro e he
    have hle : (S.filter fun v => v ∈ e).card ≤ 2 := by
      calc (S.filter fun v => v ∈ e).card
          ≤ (univ.filter fun v => v ∈ e).card :=
            Finset.card_le_card fun v hv =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        _ = 2 := endpoints he
    have hcases : (S.filter fun v => v ∈ e).card = 0 ∨
        (S.filter fun v => v ∈ e).card = 1 ∨
        (S.filter fun v => v ∈ e).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  calc ∑ e ∈ completeEdges n, ((S.filter fun v => v ∈ e).card : ℝ) * z e
      = ∑ e ∈ completeEdges n,
          ((if (S.filter fun v => v ∈ e).card = 2 then 2 * z e else 0) +
           (if (S.filter fun v => v ∈ e).card = 1 then z e else 0)) :=
        Finset.sum_congr rfl hpt
    _ = (∑ e ∈ completeEdges n, if (S.filter fun v => v ∈ e).card = 2 then 2 * z e else 0) +
        (∑ e ∈ completeEdges n, if (S.filter fun v => v ∈ e).card = 1 then z e else 0) :=
        Finset.sum_add_distrib
    _ = (∑ e ∈ (completeEdges n).filter (fun e => (S.filter fun v => v ∈ e).card = 2), 2 * z e) +
        ∑ e ∈ cut n S, z e := by
        unfold cut
        rw [Finset.sum_filter, Finset.sum_filter]
    _ = 2 * (∑ e ∈ (completeEdges n).filter (fun e => (S.filter fun v => v ∈ e).card = 2), z e) +
        ∑ e ∈ cut n S, z e := by
        rw [Finset.mul_sum]

private lemma extreme_point_tight_cut :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H2 := by
  classical
  intro n hn x hx_ext d hd_ne hd_supp hd_bal
  dsimp only
  let P : Set (Sym2 (Fin n) → ℝ) :=
    {y : Sym2 (Fin n) → ℝ | IsSubtourFeasible n y ∧ ∀ e ∉ completeEdges n, y e = 0}
  have hxP : x ∈ P := hx_ext.1
  have hx_feas : IsSubtourFeasible n x := hxP.1
  have hx_zero : ∀ e ∉ completeEdges n, x e = 0 := hxP.2
  have hbounds : ∀ e ∈ completeEdges n, 0 ≤ x e ∧ x e ≤ 1 := fun e he =>
    ⟨hx_feas.2.2 e he, edge_upper hn hx_feas e he⟩
  have htight_ex : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ univ ∧
      (∑ e ∈ cut n S, x e) = 2 ∧ (∑ e ∈ cut n S, d e) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    let M : ℝ := 1 + ∑ e ∈ completeEdges n, |d e|
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ e ∈ completeEdges n, |d e| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hM_cut : ∀ S : Finset (Fin n), |∑ e ∈ cut n S, d e| ≤ M := by
      intro S
      calc |∑ e ∈ cut n S, d e|
          ≤ ∑ e ∈ cut n S, |d e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ completeEdges n, |d e| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => abs_nonneg _
        _ ≤ M := by linarith
    obtain ⟨ε₁, hε₁, hle₁⟩ := exists_pos_le_all (completeEdges n)
      (fun e => if d e = 0 then 1 else x e / |d e|) (by
        intro e _
        split_ifs with h0
        · exact zero_lt_one
        · exact div_pos (hd_supp e h0).2.1 (abs_pos.mpr h0))
    obtain ⟨ε₂, hε₂, hle₂⟩ := exists_pos_le_all (univ : Finset (Finset (Fin n)))
      (fun S => if 2 < ∑ e ∈ cut n S, x e then ((∑ e ∈ cut n S, x e) - 2) / M else 1) (by
        intro S _
        split_ifs with hgt
        · exact div_pos (by linarith) hM_pos
        · exact zero_lt_one)
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hpert : ∀ s : ℝ, s = 1 ∨ s = -1 → (x + (s * ε) • d) ∈ P := by
      intro s hs
      have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx_feas.1 v, hd_bal v, mul_zero, add_zero]
      · intro S hSne hSuniv
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have hge2 : 2 ≤ ∑ e ∈ cut n S, x e := hx_feas.2.1 S hSne hSuniv
        rcases eq_or_lt_of_le hge2 with heq2 | hgt2
        · have hd0 : ∑ e ∈ cut n S, d e = 0 := hnone S hSne hSuniv heq2.symm
          rw [← heq2, hd0, mul_zero, add_zero]
        · have hε_le : ε ≤ ((∑ e ∈ cut n S, x e) - 2) / M := by
            have h := hle₂ S (Finset.mem_univ S)
            rw [if_pos hgt2] at h
            exact (min_le_right _ _).trans h
          have hεM : ε * M ≤ (∑ e ∈ cut n S, x e) - 2 := (le_div_iff₀ hM_pos).mp hε_le
          have hbound : |(s * ε) * ∑ e ∈ cut n S, d e| ≤ (∑ e ∈ cut n S, x e) - 2 := by
            calc |(s * ε) * ∑ e ∈ cut n S, d e|
                = |s| * |ε| * |∑ e ∈ cut n S, d e| := by rw [abs_mul, abs_mul]
              _ = ε * |∑ e ∈ cut n S, d e| := by rw [habs_s, one_mul, abs_of_pos hε]
              _ ≤ ε * M := mul_le_mul_of_nonneg_left (hM_cut S) hε.le
              _ ≤ (∑ e ∈ cut n S, x e) - 2 := hεM
          linarith [(abs_le.mp hbound).1]
      · intro e he
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases h0 : d e = 0
        · rw [h0, mul_zero, add_zero]
          exact hx_feas.2.2 e he
        · have hε_le : ε ≤ x e / |d e| := by
            have h := hle₁ e he
            rw [if_neg h0] at h
            exact (min_le_left _ _).trans h
          have hεd : ε * |d e| ≤ x e := (le_div_iff₀ (abs_pos.mpr h0)).mp hε_le
          have hbound : |(s * ε) * d e| ≤ x e := by
            calc |(s * ε) * d e|
                = |s| * |ε| * |d e| := by rw [abs_mul, abs_mul]
              _ = ε * |d e| := by rw [habs_s, one_mul, abs_of_pos hε]
              _ ≤ x e := hεd
          linarith [(abs_le.mp hbound).1]
      · intro e he
        have hd0 : d e = 0 := by
          by_contra hne
          exact he (hd_supp e hne).1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx_zero e he, hd0, mul_zero, add_zero]
    have hy1 : x + (1 * ε) • d ∈ P := hpert 1 (Or.inl rfl)
    have hy2 : x + (-1 * ε) • d ∈ P := hpert (-1) (Or.inr rfl)
    have hseg : x ∈ openSegment ℝ (x + (1 * ε) • d) (x + (-1 * ε) • d) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have heq : x + (1 * ε) • d = x := hx_ext.2 hy1 hy2 hseg
    apply hd_ne
    ext e
    have he := congrFun heq e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at he
    have hmul0 : ε * d e = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hε.ne'
  obtain ⟨S, hSne, hSuniv, hx_cut, hd_cut⟩ := htight_ex
  let F : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) :=
    fun A => A.filter fun e => 0 < x e ∧ x e < 1
  let I : Finset (Fin n) → Finset (Sym2 (Fin n)) :=
    fun T => (completeEdges n).filter fun e => (T.filter fun v => v ∈ e).card = 2
  have hF_cut : 2 ≤ (F (cut n S)).card := by
    have hne : (F (cut n S)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hd_cut
      refine Finset.sum_eq_zero fun e he => ?_
      by_contra hde
      have hmem : e ∈ F (cut n S) := Finset.mem_filter.mpr ⟨he, (hd_supp e hde).2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    have hfm := fractional_mass (cut n S)
      (fun e he => hbounds e (Finset.mem_filter.mp he).1) 2 (by simpa using hx_cut) hne
    exact hfm.1
  have hside : ∀ T : Finset (Fin n), T.Nonempty → T ≠ univ →
      (∑ e ∈ cut n T, x e) = 2 → (∑ e ∈ cut n T, d e) ≠ 0 →
      3 ≤ T.card ∧ 2 ≤ (F (I T)).card := by
    intro T hTne _ hTx hTd
    have hinc_d := incidence_split T d
    have hbal_T : (∑ v ∈ T, ∑ e ∈ cut n {v}, d e) = 0 :=
      Finset.sum_eq_zero fun v _ => hd_bal v
    have hd_I_ne : (∑ e ∈ I T, d e) ≠ 0 := by
      intro h0
      apply hTd
      change (∑ v ∈ T, ∑ e ∈ cut n {v}, d e) = 2 * (∑ e ∈ I T, d e) + ∑ e ∈ cut n T, d e at hinc_d
      linarith
    have hinc_x := incidence_split T x
    have hdeg_T : (∑ v ∈ T, ∑ e ∈ cut n {v}, x e) = 2 * (T.card : ℝ) := by
      calc ∑ v ∈ T, ∑ e ∈ cut n {v}, x e
          = ∑ _v ∈ T, (2 : ℝ) := Finset.sum_congr rfl fun v _ => hx_feas.1 v
        _ = 2 * (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hx_I : (∑ e ∈ I T, x e) = ((T.card : ℤ) - 1 : ℤ) := by
      change (∑ v ∈ T, ∑ e ∈ cut n {v}, x e) = 2 * (∑ e ∈ I T, x e) + ∑ e ∈ cut n T, x e at hinc_x
      push_cast
      linarith
    have hF_I_ne : (F (I T)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hd_I_ne
      refine Finset.sum_eq_zero fun e he => ?_
      by_contra hde
      have hmem : e ∈ F (I T) := Finset.mem_filter.mpr ⟨he, (hd_supp e hde).2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    have hF_I : 2 ≤ (F (I T)).card := by
      have hfm := fractional_mass (I T)
        (fun e he => hbounds e (Finset.mem_filter.mp he).1) ((T.card : ℤ) - 1) hx_I hF_I_ne
      exact hfm.1
    have hI_ge2 : 2 ≤ (I T).card := hF_I.trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hT_ge3 : 3 ≤ T.card := by
      by_contra hlt3
      have hcases : T.card = 1 ∨ T.card = 2 := by
        have hpos := hTne.card_pos
        omega
      rcases hcases with h1 | h2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        exact hTd (hd_bal v)
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
        have hI_sub : I {u, v} ⊆ {s(u, v)} := by
          intro e he
          have he1 := Finset.mem_filter.mp he
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hab : a ≠ b := (SimpleGraph.top_adj a b).mp (SimpleGraph.mem_edgeFinset.mp he1.1)
            have hsub : ({u, v} : Finset (Fin n)).filter (fun w => w ∈ s(a, b)) = {u, v} :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (by rw [he1.2, Finset.card_pair huv])
            have hu_mem : u ∈ s(a, b) := by
              have hu' : u ∈ ({u, v} : Finset (Fin n)).filter (fun w => w ∈ s(a, b)) := by
                rw [hsub]; exact Finset.mem_insert_self u {v}
              exact (Finset.mem_filter.mp hu').2
            have hv_mem : v ∈ s(a, b) := by
              have hv' : v ∈ ({u, v} : Finset (Fin n)).filter (fun w => w ∈ s(a, b)) := by
                rw [hsub]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
              exact (Finset.mem_filter.mp hv').2
            rw [Finset.mem_singleton]
            simp only [Sym2.mem_iff] at hu_mem hv_mem
            rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
            · exact absurd rfl huv
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl huv
        have hle1 : (I {u, v}).card ≤ 1 := (Finset.card_le_card hI_sub).trans (by simp)
        omega
    exact ⟨hT_ge3, hF_I⟩
  have hSc_ne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hSuniv
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_contra hv
    have hv' : v ∈ Sᶜ := Finset.mem_compl.mpr hv
    rw [h0] at hv'
    exact Finset.notMem_empty _ hv'
  have hSc_univ : Sᶜ ≠ univ := by
    intro hEq
    obtain ⟨v, hv⟩ := hSne
    have hv' : v ∈ Sᶜ := by rw [hEq]; exact Finset.mem_univ v
    exact (Finset.mem_compl.mp hv') hv
  obtain ⟨hS_ge3, hFI_S⟩ := hside S hSne hSuniv hx_cut hd_cut
  obtain ⟨hSc_ge3, hFI_Sc⟩ := hside Sᶜ hSc_ne hSc_univ
    (by rw [cut_compl]; exact hx_cut) (by rw [cut_compl]; exact hd_cut)
  exact ⟨S, hS_ge3, hSc_ge3, hx_cut, hd_cut, hFI_S, hF_cut, hFI_Sc⟩

end OMA.Proof_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H2 :=
  OMA.Proof_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H2.extreme_point_tight_cut
