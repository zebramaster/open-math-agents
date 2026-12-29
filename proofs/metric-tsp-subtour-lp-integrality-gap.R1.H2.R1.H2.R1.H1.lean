import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1

-- Proof of step metric-tsp-subtour-lp-integrality-gap.R1.H2.R1.H2.R1.H1
-- Credit: @zebramaster

/-!
Degree-preserving fractional direction from a non-half-integral edge

Given `n ≥ 3`, a subtour-feasible vector `x`, and an edge `e₀ = s(u₀, v₀)` with `∀ k : ℕ, 2 * x e₀ ≠ k`,
we have `0 < x e₀ < 1` and `2 * x e₀ ≠ 1`. Form the simple graph `G` of all strictly fractional edges
(`0 < x e < 1`) and let `(K, EK)` be the connected component of `u₀` in `G`.

By `fractional_mass`, every vertex in `K` has degree at least `2` in `G`, so `K.card ≤ EK.card` by
handshaking. If `K.card < EK.card`, the incidence linear map `(EK → ℝ) →ₗ[ℝ] (K → ℝ)` has a nonzero
kernel vector by `Module.finrank` comparison, giving the desired balanced direction `d`. Otherwise
`K.card = EK.card`, so every vertex of `K` has degree exactly `2` in `G`; tracing the unique
non-backtracking walk from `(u₀, v₀)` yields a simple cycle `step 0, ..., step (m - 1)` of length
`m ≥ 3` containing `e₀`. If `m` is odd, alternating `x e_i + x e_{i+1} = 1` around the cycle forces
`2 * x e₀ = 1`, a contradiction; if `m` is even, alternating `(-1)^i` along the cycle edges yields a
nonzero balanced direction supported on `EK`.
-/

open Finset OMA.S_metric_tsp_subtour_lp_integrality_gap
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1 (edge_upper)
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1 (fractional_mass endpoints)

namespace OMA.Proof_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H1

private lemma mem_cut_singleton_iff {n : ℕ} {v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ cut n {v} ↔ e ∈ completeEdges n ∧ v ∈ e := by
  simp only [cut, Finset.mem_filter, Finset.filter_singleton]
  constructor
  · rintro ⟨he, hcard⟩
    refine ⟨he, ?_⟩
    by_contra hv
    simp [hv] at hcard
  · rintro ⟨he, hv⟩
    exact ⟨he, by simp [hv]⟩

private lemma non_half_integral_direction :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn x hx ⟨e₀, he₀_mem, he₀_nhalf⟩
  have hbounds : ∀ e ∈ completeEdges n, 0 ≤ x e ∧ x e ≤ 1 := fun e he =>
    ⟨hx.2.2 e he, edge_upper hn hx e he⟩
  have he₀_frac : 0 < x e₀ ∧ x e₀ < 1 := by
    have hb := hbounds e₀ he₀_mem
    have h0 : x e₀ ≠ 0 := by
      intro h
      have h2 := he₀_nhalf 0
      simp [h] at h2
    have h1 : x e₀ ≠ 1 := by
      intro h
      have h2 := he₀_nhalf 2
      norm_num [h] at h2
    exact ⟨lt_of_le_of_ne hb.1 h0.symm, lt_of_le_of_ne hb.2 h1⟩
  have he₀_ne_half : 2 * x e₀ ≠ 1 := by
    simpa using he₀_nhalf 1
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ 0 < x s(u, v) ∧ x s(u, v) < 1
      symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2.1,
        by simpa [Sym2.eq_swap] using h.2.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hG_edge_iff : ∀ e : Sym2 (Fin n),
      e ∈ G.edgeFinset ↔ e ∈ completeEdges n ∧ 0 < x e ∧ x e < 1 := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, completeEdges,
        SimpleGraph.top_adj, G]
  have he₀_G : e₀ ∈ G.edgeFinset := (hG_edge_iff e₀).mpr ⟨he₀_mem, he₀_frac⟩
  obtain ⟨u₀, v₀, he₀_eq⟩ : ∃ u₀ v₀ : Fin n, e₀ = s(u₀, v₀) := by
    induction e₀ using Sym2.inductionOn with
    | _ u v => exact ⟨u, v, rfl⟩
  have hu₀v₀ : G.Adj u₀ v₀ := by
    rw [he₀_eq] at he₀_G
    exact SimpleGraph.mem_edgeFinset.mp he₀_G
  let K : Finset (Fin n) := univ.filter fun v => G.Reachable u₀ v
  let EK : Finset (Sym2 (Fin n)) := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ K
  have hu₀K : u₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u₀⟩
  have hv₀K : v₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀v₀.reachable⟩
  have hK_closed : ∀ {u v : Fin n}, u ∈ K → G.Adj u v → v ∈ K := by
    intro u v hu huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hu).2.trans huv.reachable⟩
  have hEK_of_mem : ∀ {e : Sym2 (Fin n)} {v : Fin n},
      e ∈ G.edgeFinset → v ∈ e → v ∈ K → e ∈ EK := by
    intro e v he hv hvK
    refine Finset.mem_filter.mpr ⟨he, fun w hw => ?_⟩
    by_cases hvw : w = v
    · exact hvw ▸ hvK
    · induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        simp only [Sym2.mem_iff] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · exact hvK
        · exact hK_closed hvK hab
        · exact hK_closed hvK hab.symm
        · exact hvK
  have hdeg_eq_frac : ∀ v : Fin n,
      G.degree v = ((cut n {v}).filter fun e => 0 < x e ∧ x e < 1).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      refine Finset.mem_filter.mpr ⟨mem_cut_singleton_iff.mpr ⟨?_, Sym2.mem_mk_left v w⟩, hvw.2⟩
      exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.top_adj v w).mpr hvw.1)
    · intro w₁ _ w₂ _ hEq
      have h := Sym2.eq_iff.mp hEq
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    · intro e he
      have he1 := Finset.mem_filter.mp he
      have he2 := mem_cut_singleton_iff.mp he1.1
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : a ≠ b := (SimpleGraph.top_adj a b).mp (SimpleGraph.mem_edgeFinset.mp he2.1)
        simp only [Sym2.mem_iff] at he2
        rcases he2.2 with hveq | hveq
        · rw [hveq]
          exact ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr ⟨hab, he1.2⟩, rfl⟩
        · rw [hveq]
          refine ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr ⟨hab.symm, ?_⟩, Sym2.eq_swap⟩
          simpa [Sym2.eq_swap] using he1.2
  have hK_deg : ∀ v ∈ K,
      2 ≤ G.degree v ∧
        (G.degree v = 2 →
          ∑ e ∈ (cut n {v}).filter (fun e => 0 < x e ∧ x e < 1), x e = 1) := by
    intro v hvK
    have hF_ne : ((cut n {v}).filter fun e => 0 < x e ∧ x e < 1).Nonempty := by
      have hreach := (Finset.mem_filter.mp hvK).2
      by_cases hvu : v = u₀
      · rw [hvu]
        refine ⟨e₀, Finset.mem_filter.mpr ⟨mem_cut_singleton_iff.mpr ⟨he₀_mem, ?_⟩, he₀_frac⟩⟩
        rw [he₀_eq]
        exact Sym2.mem_mk_left u₀ v₀
      · obtain ⟨p⟩ := hreach
        cases hr : p.reverse with
        | nil => exact absurd rfl hvu
        | cons hvw _ =>
          refine ⟨s(v, _), Finset.mem_filter.mpr ⟨mem_cut_singleton_iff.mpr ⟨?_, Sym2.mem_mk_left v _⟩, hvw.2⟩⟩
          exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.top_adj v _).mpr hvw.1)
    have hfm := fractional_mass (cut n {v})
      (fun e he => hbounds e (mem_cut_singleton_iff.mp he).1) 2
      (by simpa using hx.1 v) hF_ne
    rw [hdeg_eq_frac v]
    exact hfm
  have hhandshake : ∑ v ∈ K, G.degree v = 2 * EK.card := by
    have hdeg_EK : ∀ v ∈ K, G.degree v = (EK.filter fun e => v ∈ e).card := by
      intro v hvK
      rw [hdeg_eq_frac v]
      congr 1
      ext e
      simp only [Finset.mem_filter, mem_cut_singleton_iff, EK, hG_edge_iff]
      constructor
      · rintro ⟨⟨he, hv⟩, hfrac⟩
        have heG : e ∈ G.edgeFinset := (hG_edge_iff e).mpr ⟨he, hfrac⟩
        exact ⟨⟨⟨he, hfrac⟩, (Finset.mem_filter.mp (hEK_of_mem heG hv hvK)).2⟩, hv⟩
      · rintro ⟨⟨⟨he, hfrac⟩, _⟩, hv⟩
        exact ⟨⟨he, hv⟩, hfrac⟩
    calc ∑ v ∈ K, G.degree v
        = ∑ v ∈ K, (EK.filter fun e => v ∈ e).card := Finset.sum_congr rfl hdeg_EK
      _ = ∑ v ∈ K, ∑ e ∈ EK, if v ∈ e then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ e ∈ EK, ∑ v ∈ K, if v ∈ e then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ e ∈ EK, (K.filter fun v => v ∈ e).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ _e ∈ EK, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have heG := (Finset.mem_filter.mp he).1
          have heK := (Finset.mem_filter.mp he).2
          have hsub : K.filter (fun v => v ∈ e) = univ.filter (fun v => v ∈ e) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨heK v h, h⟩⟩
          rw [hsub]
          exact endpoints ((hG_edge_iff e).mp heG).1
      _ = 2 * EK.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_le : K.card ≤ EK.card := by
    have hsum_ge : 2 * K.card ≤ ∑ v ∈ K, G.degree v := by
      calc 2 * K.card
          = ∑ _v ∈ K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ K, G.degree v := Finset.sum_le_sum fun v hv => (hK_deg v hv).1
    omega
  by_cases hlt : K.card < EK.card
  · let L : (EK → ℝ) →ₗ[ℝ] (K → ℝ) :=
      { toFun := fun f v => ∑ e : EK, if v.val ∈ e.val then f e else 0
        map_add' := fun f g => by
          ext v
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        map_smul' := fun r f => by
          ext v
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring }
    have hnot_inj : ¬ Function.Injective L := by
      intro hinj
      have hfin := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hfin
      omega
    obtain ⟨f₁, f₂, hLeq, hne⟩ := Function.not_injective_iff.mp hnot_inj
    let f : EK → ℝ := f₁ - f₂
    have hf_ne : f ≠ 0 := sub_ne_zero.mpr hne
    have hLf : L f = 0 := by
      dsimp [f]
      rw [map_sub, hLeq, sub_self]
    let d : Sym2 (Fin n) → ℝ := fun e => if h : e ∈ EK then f ⟨e, h⟩ else 0
    refine ⟨d, ?_, ?_, ?_⟩
    · intro hd0
      apply hf_ne
      ext e
      have := congrFun hd0 e.val
      simpa [d, e.property] using this
    · intro e hde
      by_cases he : e ∈ EK
      · exact (hG_edge_iff e).mp (Finset.mem_filter.mp he).1
      · simp [d, he] at hde
    · intro v
      by_cases hvK : v ∈ K
      · have h0 : L f ⟨v, hvK⟩ = 0 := congrFun hLf ⟨v, hvK⟩
        dsimp [L] at h0
        rw [← h0]
        calc ∑ e ∈ cut n {v}, d e
            = ∑ e ∈ (cut n {v}).filter (fun e => e ∈ EK), d e := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
              have hnot : e ∉ EK := fun h => he (Finset.mem_filter.mpr ⟨‹_›, h⟩)
              simp [d, hnot]
          _ = ∑ e ∈ EK.filter (fun e => v ∈ e), d e := by
              congr 1
              ext e
              simp only [Finset.mem_filter, mem_cut_singleton_iff]
              constructor
              · rintro ⟨⟨_, hv⟩, heEK⟩
                exact ⟨heEK, hv⟩
              · rintro ⟨heEK, hv⟩
                exact ⟨⟨((hG_edge_iff e).mp (Finset.mem_filter.mp heEK).1).1, hv⟩, heEK⟩
          _ = ∑ e ∈ EK, if v ∈ e then d e else 0 := Finset.sum_filter _ _
          _ = ∑ e : EK, if v ∈ e.val then f e else 0 := by
              rw [← Finset.sum_coe_sort EK]
              refine Finset.sum_congr rfl fun e _ => ?_
              simp [d, e.property]
      · refine Finset.sum_eq_zero fun e he => ?_
        have hv : v ∈ e := (mem_cut_singleton_iff.mp he).2
        have hnot : e ∉ EK := fun hEK => hvK ((Finset.mem_filter.mp hEK).2 v hv)
        simp [d, hnot]
  · have hcard_eq : K.card = EK.card := le_antisymm hcard_le (not_lt.mp hlt)
    have hdeg2 : ∀ v ∈ K, G.degree v = 2 := by
      have hsum_eq : ∑ v ∈ K, (2 : ℕ) = ∑ v ∈ K, G.degree v := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hhandshake, hcard_eq]
      intro v hv
      exact ((Finset.sum_eq_sum_iff_of_le (fun w hw => (hK_deg w hw).1)).mp hsum_eq v hv).symm
    have hother_exists : ∀ (v u : Fin n), v ∈ K → G.Adj v u →
        ∃! w : Fin n, G.Adj v w ∧ w ≠ u := by
      intro v u hvK hvu
      have hcard_erase : ((G.neighborFinset v).erase u).card = 1 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v u).mpr hvu),
          SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v hvK]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_erase
      refine ⟨w, ?_, ?_⟩
      · have hw_mem : w ∈ (G.neighborFinset v).erase u := by rw [hw_eq]; exact Finset.mem_singleton_self w
        have h1 := Finset.mem_erase.mp hw_mem
        exact ⟨(SimpleGraph.mem_neighborFinset G v w).mp h1.2, h1.1⟩
      · intro w' ⟨hw'adj, hw'ne⟩
        have hw'_mem : w' ∈ (G.neighborFinset v).erase u :=
          Finset.mem_erase.mpr ⟨hw'ne, (SimpleGraph.mem_neighborFinset G v w').mpr hw'adj⟩
        rw [hw_eq] at hw'_mem
        exact Finset.mem_singleton.mp hw'_mem
    let nextV : Fin n → Fin n → Fin n := fun v u =>
      if h : v ∈ K ∧ G.Adj v u then (hother_exists v u h.1 h.2).choose else v
    have hnext_spec : ∀ {v u : Fin n} (hv : v ∈ K) (hvu : G.Adj v u),
        G.Adj v (nextV v u) ∧ nextV v u ≠ u := by
      intro v u hv hvu
      have h : v ∈ K ∧ G.Adj v u := ⟨hv, hvu⟩
      simp only [nextV, dif_pos h]
      exact (hother_exists v u hv hvu).choose_spec.1
    have hnext_uniq : ∀ {v u w : Fin n} (hv : v ∈ K) (hvu : G.Adj v u),
        G.Adj v w → w ≠ u → w = nextV v u := by
      intro v u w hv hvu hvw hwu
      have h : v ∈ K ∧ G.Adj v u := ⟨hv, hvu⟩
      simp only [nextV, dif_pos h]
      exact (hother_exists v u hv hvu).choose_spec.2 w ⟨hvw, hwu⟩
    let walk : ℕ → Fin n × Fin n :=
      Nat.rec (u₀, v₀) (fun _ p => (p.2, nextV p.2 p.1))
    let step : ℕ → Fin n := fun i => (walk i).1
    have hwalk_inv : ∀ i : ℕ, (walk i).1 ∈ K ∧ (walk i).2 ∈ K ∧ G.Adj (walk i).1 (walk i).2 := by
      intro i
      induction i with
      | zero => exact ⟨hu₀K, hv₀K, hu₀v₀⟩
      | succ i ih =>
        obtain ⟨_, h2, hadj⟩ := ih
        have hns := hnext_spec h2 hadj.symm
        exact ⟨h2, hK_closed h2 hns.1, hns.1⟩
    have hwalk_step : ∀ i : ℕ, (walk i).2 = step (i + 1) := fun _ => rfl
    have hstep_adj : ∀ i : ℕ, G.Adj (step i) (step (i + 1)) := fun i => (hwalk_inv i).2.2
    have hstep_K : ∀ i : ℕ, step i ∈ K := fun i => (hwalk_inv i).1
    have hstep_no_back : ∀ i : ℕ, step (i + 2) ≠ step i := by
      intro i
      exact (hnext_spec (hwalk_inv i).2.1 (hwalk_inv i).2.2.symm).2
    have hwalk_inj_step : ∀ {i j : ℕ}, walk (i + 1) = walk (j + 1) → walk i = walk j := by
      intro i j hEq
      have h1 : (walk i).2 = (walk j).2 := congrArg Prod.fst hEq
      have h2 : nextV (walk i).2 (walk i).1 = nextV (walk j).2 (walk j).1 := congrArg Prod.snd hEq
      have hi := hwalk_inv i
      have hj := hwalk_inv j
      have hns_i := hnext_spec hi.2.1 hi.2.2.symm
      have hprev_i : (walk i).1 = nextV (walk i).2 (nextV (walk i).2 (walk i).1) :=
        hnext_uniq hi.2.1 hns_i.1 hi.2.2.symm hns_i.2.symm
      have hns_j := hnext_spec hj.2.1 hj.2.2.symm
      have hprev_j : (walk j).1 = nextV (walk j).2 (nextV (walk j).2 (walk j).1) :=
        hnext_uniq hj.2.1 hns_j.1 hj.2.2.symm hns_j.2.symm
      apply Prod.ext
      · rw [hprev_i, hprev_j, h2, h1]
      · exact h1
    have hwalk_shift : ∀ {a b : ℕ}, walk a = walk b → ∀ t : ℕ, walk (a + t) = walk (b + t) := by
      intro a b hEq t
      induction t with
      | zero => simpa using hEq
      | succ t ih =>
        change ((walk (a + t)).2, nextV (walk (a + t)).2 (walk (a + t)).1) =
          ((walk (b + t)).2, nextV (walk (b + t)).2 (walk (b + t)).1)
        rw [ih]
    have hwalk_back : ∀ {a b : ℕ}, a ≤ b → walk a = walk b → walk 0 = walk (b - a) := by
      intro a
      induction a with
      | zero => intro b _ h; simpa using h
      | succ a ih =>
        intro b hab hEq
        have hb1 : b = (b - 1) + 1 := by omega
        rw [hb1] at hEq
        have hprev := hwalk_inj_step hEq
        have hres := ih (b := b - 1) (by omega) hprev
        have hsub : b - 1 - a = b - (a + 1) := by omega
        rwa [hsub] at hres
    have hex_per : ∃ m : ℕ, 0 < m ∧ walk m = walk 0 := by
      have hcard_lt : Fintype.card (Fin n × Fin n) < Fintype.card (Fin (n * n + 1)) := by
        simp
      obtain ⟨a, b, hab, hweq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n * n + 1) => walk i.val) hcard_lt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hlt'
      · exact ⟨b.val - a.val, by omega, (hwalk_back hlt'.le hweq).symm⟩
      · exact ⟨a.val - b.val, by omega, (hwalk_back hlt'.le hweq.symm).symm⟩
    have : DecidablePred (fun k : ℕ => 0 < k ∧ walk k = walk 0) := Classical.decPred _
    let m : ℕ := Nat.find hex_per
    have hm_pos : 0 < m := (Nat.find_spec hex_per).1
    have hm_per : walk m = walk 0 := (Nat.find_spec hex_per).2
    have hm_min : ∀ k : ℕ, 0 < k → k < m → walk k ≠ walk 0 := fun k hk1 hk2 => by
      intro hEq
      exact Nat.find_min hex_per hk2 ⟨hk1, hEq⟩
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt3
      have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with hm1 | hm2
      · have h := congrArg Prod.fst (hm1 ▸ hm_per)
        exact hu₀v₀.ne' h
      · have h := congrArg Prod.fst (hm2 ▸ hm_per)
        exact hstep_no_back 0 h
    have hstep_per : ∀ t : ℕ, step (m + t) = step t := by
      intro t
      have h : walk (m + t) = walk (0 + t) := hwalk_shift (a := m) (b := 0) hm_per t
      simpa only [zero_add] using congrArg Prod.fst h
    have hstep_inj : ∀ i j : ℕ, i < m → j < m → step i = step j → i = j := by
      intro i j hi hj hEq
      by_contra hne
      suffices hcontra : ∀ a b : ℕ, a < b → b < m → step a = step b → False by
        rcases lt_or_gt_of_ne hne with h | h
        · exact hcontra i j h hj hEq
        · exact hcontra j i h hi hEq.symm
      intro a b hab hbm hstep_ab
      have hnb_b : G.Adj (step b) (step (b - 1)) ∧ G.Adj (step b) (step (b + 1)) := by
        have hb1 : (b - 1) + 1 = b := by omega
        exact ⟨by simpa [hb1] using (hstep_adj (b - 1)).symm, hstep_adj b⟩
      have hnb_a : G.Adj (step a) (step (a + 1)) := hstep_adj a
      have hcase : step (b + 1) = step (a + 1) ∨ step (b - 1) = step (a + 1) := by
        have hb2 : (b - 1) + 2 = b + 1 := by omega
        have hne_bn : step (b + 1) ≠ step (b - 1) := by
          simpa [hb2] using hstep_no_back (b - 1)
        by_cases h1 : step (a + 1) = step (b - 1)
        · exact Or.inr h1.symm
        · left
          have hu := hnext_uniq (hstep_K b) hnb_b.1 (hstep_ab ▸ hnb_a) h1
          have hu2 := hnext_uniq (hstep_K b) hnb_b.1 hnb_b.2 hne_bn
          exact hu2.trans hu.symm
      rcases hcase with hfwd | hrev
      · have hw_ab : walk a = walk b := Prod.ext hstep_ab hfwd.symm
        have h0 := hwalk_back hab.le hw_ab
        exact hm_min (b - a) (by omega) (by omega) h0.symm
      · have hmirror : ∀ t : ℕ, t ≤ b - a →
            step (a + t) = step (b - t) ∧
            (t < b - a → step (a + t + 1) = step (b - t - 1)) := by
          intro t
          induction t with
          | zero =>
            intro _
            refine ⟨by simpa using hstep_ab, fun _ => ?_⟩
            simpa using hrev.symm
          | succ t ih =>
            intro ht
            have ih' := ih (by omega)
            have hcur : step (a + (t + 1)) = step (b - (t + 1)) := by
              have h1 := ih'.2 (by omega)
              have h2 : a + t + 1 = a + (t + 1) := by omega
              have h3 : b - t - 1 = b - (t + 1) := by omega
              rwa [h2, h3] at h1
            refine ⟨hcur, fun hlt' => ?_⟩
            have hprev_eq : step (a + t) = step (b - t) := ih'.1
            have hidx1 : (b - (t + 1)) + 1 = b - t := by omega
            have hidx2 : (b - (t + 1) - 1) + 1 = b - (t + 1) := by omega
            have hidx3 : (b - (t + 1) - 1) + 2 = b - t := by omega
            have hadj_next : G.Adj (step (b - (t + 1))) (step (a + (t + 1) + 1)) := by
              rw [← hcur]
              exact hstep_adj (a + (t + 1))
            have hne_next : step (a + (t + 1) + 1) ≠ step (b - t) := by
              rw [← hprev_eq]
              exact hstep_no_back (a + t)
            have hadj_prev : G.Adj (step (b - (t + 1))) (step (b - t)) := by
              simpa [hidx1] using hstep_adj (b - (t + 1))
            have hadj_back : G.Adj (step (b - (t + 1))) (step (b - (t + 1) - 1)) := by
              simpa [hidx2] using (hstep_adj (b - (t + 1) - 1)).symm
            have hne_back : step (b - (t + 1) - 1) ≠ step (b - t) := by
              intro hc
              exact hstep_no_back (b - (t + 1) - 1) (by simpa [hidx3] using hc.symm)
            have hu1 := hnext_uniq (hstep_K (b - (t + 1))) hadj_prev hadj_next hne_next
            have hu2 := hnext_uniq (hstep_K (b - (t + 1))) hadj_prev hadj_back hne_back
            exact hu1.trans hu2.symm
        let t := (b - a) / 2
        by_cases hpar : (b - a) % 2 = 0
        · have ht_pos : 1 ≤ t := by omega
          have h1 := (hmirror (t - 1) (by omega)).1
          have h2 := (hmirror (t - 1) (by omega)).2 (by omega)
          have h3 : b - (t - 1) = a + (t - 1) + 2 := by omega
          rw [h3] at h1
          exact hstep_no_back (a + (t - 1)) h1.symm
        · have h1 := (hmirror t (by omega)).1
          have h2 : b - t = a + t + 1 := by omega
          rw [h2] at h1
          exact (hstep_adj (a + t)).ne h1
    rcases Nat.even_or_odd m with hm_even | hm_odd
    · have hedge_inj : ∀ i j : ℕ, i < m → j < m →
          s(step i, step (i + 1)) = s(step j, step (j + 1)) → i = j := by
        intro i j hi hj hEq
        have hstep_mod : ∀ k : ℕ, k < m → (k + 1) % m < m ∧ step (k + 1) = step ((k + 1) % m) := by
          intro k hk
          refine ⟨Nat.mod_lt _ hm_pos, ?_⟩
          by_cases hkm : k + 1 < m
          · rw [Nat.mod_eq_of_lt hkm]
          · have hk1 : k + 1 = m := by omega
            rw [hk1, Nat.mod_self, ← hstep_per 0, add_zero]
        have hsym := Sym2.eq_iff.mp hEq
        rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hstep_inj i j hi hj h1
        · exfalso
          have h1' : step i = step ((j + 1) % m) := by rw [h1, (hstep_mod j hj).2]
          have h2' : step ((i + 1) % m) = step j := by rw [← (hstep_mod i hi).2, h2]
          have hi_eq : i = (j + 1) % m := hstep_inj i ((j + 1) % m) hi (hstep_mod j hj).1 h1'
          have hj_eq : (i + 1) % m = j := hstep_inj ((i + 1) % m) j (hstep_mod i hi).1 hj h2'
          by_cases hi1 : i + 1 < m <;> by_cases hj1 : j + 1 < m
          · rw [Nat.mod_eq_of_lt hi1] at hj_eq
            rw [Nat.mod_eq_of_lt hj1] at hi_eq
            omega
          · have hjm1 : j + 1 = m := by omega
            rw [hjm1, Nat.mod_self] at hi_eq
            rw [Nat.mod_eq_of_lt hi1] at hj_eq
            omega
          · have him1 : i + 1 = m := by omega
            rw [him1, Nat.mod_self] at hj_eq
            rw [Nat.mod_eq_of_lt hj1] at hi_eq
            omega
          · have him1 : i + 1 = m := by omega
            have hjm1 : j + 1 = m := by omega
            rw [him1, Nat.mod_self] at hj_eq
            rw [hjm1, Nat.mod_self] at hi_eq
            omega
      let d : Sym2 (Fin n) → ℝ := fun e =>
        ∑ i ∈ Finset.range m, if e = s(step i, step (i + 1)) then (-1 : ℝ) ^ i else 0
      refine ⟨d, ?_, ?_, ?_⟩
      · intro hd0
        have hval := congrFun hd0 e₀
        dsimp [d] at hval
        rw [Finset.sum_eq_single 0] at hval
        · have h0eq : e₀ = s(step 0, step (0 + 1)) := he₀_eq
          rw [if_pos h0eq] at hval
          norm_num at hval
        · intro i hi hne0
          have him : i < m := Finset.mem_range.mp hi
          rw [if_neg]
          intro hEq
          have := hedge_inj 0 i hm_pos him (he₀_eq.symm.trans hEq)
          exact hne0 this.symm
        · intro h0
          exact absurd (Finset.mem_range.mpr hm_pos) h0
      · intro e hde
        by_contra hnot
        apply hde
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]
        intro hEq
        apply hnot
        rw [hEq]
        exact (hG_edge_iff _).mp (SimpleGraph.mem_edgeFinset.mpr (hstep_adj i))
      · intro v
        have hswap : ∑ e ∈ cut n {v}, d e =
            ∑ i ∈ Finset.range m,
              if s(step i, step (i + 1)) ∈ cut n {v} then (-1 : ℝ) ^ i else 0 := by
          dsimp [d]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq']
        rw [hswap]
        by_cases hv : ∃ j < m, step j = v
        · obtain ⟨j, hjm, rfl⟩ := hv
          let j' : ℕ := if j = 0 then m - 1 else j - 1
          have hj'm : j' < m := by dsimp [j']; split_ifs <;> omega
          have hjj' : j ≠ j' := by dsimp [j']; split_ifs <;> omega
          have hj'_succ : step (j' + 1) = step j := by
            dsimp [j']
            split_ifs with hj0
            · subst hj0
              have hm1 : m - 1 + 1 = m := by omega
              rw [hm1]
              exact congrArg Prod.fst hm_per
            · have : j - 1 + 1 = j := by omega
              rw [this]
          have hmem_iff : ∀ i < m, s(step i, step (i + 1)) ∈ cut n {step j} ↔ i = j ∨ i = j' := by
            intro i him
            rw [mem_cut_singleton_iff]
            have hce : s(step i, step (i + 1)) ∈ completeEdges n :=
              SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.top_adj _ _).mpr (hstep_adj i).ne)
            simp only [hce, true_and, Sym2.mem_iff]
            constructor
            · rintro (h | h)
              · left; exact hstep_inj i j him hjm h.symm
              · right
                by_cases hi1 : i + 1 < m
                · have hij : i + 1 = j := hstep_inj (i + 1) j hi1 hjm h.symm
                  dsimp [j']
                  split_ifs <;> omega
                · have him1 : i + 1 = m := by omega
                  have hs0 : step 0 = step j := by
                    rw [← hstep_per 0, add_zero, ← him1]
                    exact h.symm
                  have hj0 : j = 0 := (hstep_inj 0 j hm_pos hjm hs0).symm
                  dsimp [j']
                  rw [if_pos hj0]
                  omega
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr hj'_succ.symm
          have hsum_pair : (∑ i ∈ Finset.range m,
              if s(step i, step (i + 1)) ∈ cut n {step j} then (-1 : ℝ) ^ i else 0) =
              (-1 : ℝ) ^ j + (-1 : ℝ) ^ j' := by
            have hsub : (Finset.range m).filter (fun i => s(step i, step (i + 1)) ∈ cut n {step j}) =
                {j, j'} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨him, hmem⟩
                exact (hmem_iff i him).mp hmem
              · rintro (hi | hi)
                · rw [hi]; exact ⟨hjm, (hmem_iff j hjm).mpr (Or.inl rfl)⟩
                · rw [hi]; exact ⟨hj'm, (hmem_iff j' hj'm).mpr (Or.inr rfl)⟩
            rw [← Finset.sum_filter, hsub, Finset.sum_pair hjj']
          rw [hsum_pair]
          obtain ⟨r, hr⟩ := hm_even
          dsimp [j']
          split_ifs with hj0
          · subst hj0
            have hodd : Odd (m - 1) := ⟨r - 1, by omega⟩
            rw [pow_zero, hodd.neg_one_pow]
            ring
          · let k : ℕ := j - 1
            have h1 : j = k + 1 := by omega
            have hpow : (-1 : ℝ) ^ (k + 1) + (-1 : ℝ) ^ k = 0 := by
              rw [pow_succ]
              ring
            change (-1 : ℝ) ^ j + (-1 : ℝ) ^ k = 0
            rw [h1]
            exact hpow
        · refine Finset.sum_eq_zero fun i hi => ?_
          have him : i < m := Finset.mem_range.mp hi
          rw [if_neg]
          intro hmem
          have hvin := (mem_cut_singleton_iff.mp hmem).2
          rw [Sym2.mem_iff] at hvin
          rcases hvin with h1 | h1
          · exact hv ⟨i, him, h1.symm⟩
          · by_cases hi1 : i + 1 < m
            · exact hv ⟨i + 1, hi1, h1.symm⟩
            · have him1 : i + 1 = m := by omega
              have hsm : step m = step 0 := congrArg Prod.fst hm_per
              rw [him1, hsm] at h1
              exact hv ⟨0, hm_pos, h1.symm⟩
    · have hpair_sum : ∀ i : ℕ,
          x s(step i, step (i + 1)) + x s(step (i + 1), step (i + 2)) = 1 := by
        intro i
        have hvK := hstep_K (i + 1)
        have h1 := (hK_deg (step (i + 1)) hvK).2 (hdeg2 _ hvK)
        let e1 := s(step i, step (i + 1))
        let e2 := s(step (i + 1), step (i + 2))
        have he12 : e1 ≠ e2 := by
          intro hEq
          have h := Sym2.eq_iff.mp hEq
          rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact (hstep_adj i).ne h1'
          · exact hstep_no_back i h1'.symm
        have he1_mem : e1 ∈ (cut n {step (i + 1)}).filter (fun e => 0 < x e ∧ x e < 1) := by
          refine Finset.mem_filter.mpr ⟨mem_cut_singleton_iff.mpr ⟨?_, Sym2.mem_mk_right _ _⟩,
            (hstep_adj i).2⟩
          exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.top_adj _ _).mpr (hstep_adj i).ne)
        have he2_mem : e2 ∈ (cut n {step (i + 1)}).filter (fun e => 0 < x e ∧ x e < 1) := by
          refine Finset.mem_filter.mpr ⟨mem_cut_singleton_iff.mpr ⟨?_, Sym2.mem_mk_left _ _⟩,
            (hstep_adj (i + 1)).2⟩
          exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.top_adj _ _).mpr (hstep_adj (i + 1)).ne)
        have hF_eq : ((cut n {step (i + 1)}).filter fun e => 0 < x e ∧ x e < 1) = {e1, e2} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact he1_mem
            · exact he2_mem
          · rw [← hdeg_eq_frac (step (i + 1)), hdeg2 _ hvK, Finset.card_pair he12]
        rw [hF_eq, Finset.sum_pair he12] at h1
        exact h1
      have halt : ∀ i : ℕ, x s(step i, step (i + 1)) = if Even i then x e₀ else 1 - x e₀ := by
        intro i
        induction i with
        | zero =>
          have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
          rw [if_pos h0]
          change x s(u₀, v₀) = x e₀
          rw [he₀_eq]
        | succ i ih =>
          have hps := hpair_sum i
          by_cases hev : Even i
          · have hodd : ¬ Even (i + 1) := by
              rw [Nat.even_add_one]
              exact not_not.mpr hev
            rw [if_pos hev] at ih
            rw [if_neg hodd]
            linarith
          · have hev' : Even (i + 1) := by
              rw [Nat.even_add_one]
              exact hev
            rw [if_neg hev] at ih
            rw [if_pos hev']
            linarith
      have hm_eq : x s(step m, step (m + 1)) = x e₀ := by
        have h1 : step m = u₀ := congrArg Prod.fst hm_per
        have h2 : step (m + 1) = v₀ := congrArg Prod.snd hm_per
        rw [h1, h2, ← he₀_eq]
      have hodd_not_even : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
      have hfinal := halt m
      rw [if_neg hodd_not_even, hm_eq] at hfinal
      exfalso
      exact he₀_ne_half (by linarith)

end OMA.Proof_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H1 :=
  OMA.Proof_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H1.non_half_integral_direction
