import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1

/-!
Proof of `wp-hodge-conjecture.R2.H3.R1.H2.R3.H1.R1.H2`.

We form the `(m + 1) × (m + 1)` matrix of homogeneous linear polynomials in `t : ι → ℂ`
representing `(T t) ∘ D`, take its determinant `P`, normalize its support coefficients to
unit sup-norm, and bound `|P(t)|` via Cramer's rule (`Matrix.adjugate_mul`) and compactness.
-/

namespace OMA.P_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H2

open MvPolynomial Matrix Finset

private lemma degree_of_mem_support_sum {ι α R : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset α) (f : α → MvPolynomial ι R) (k : ℕ)
    (hf : ∀ a ∈ s, ∀ d ∈ (f a).support, d.degree = k)
    {d : ι →₀ ℕ} (hd : d ∈ (∑ a ∈ s, f a).support) :
    d.degree = k := by
  have hmem := MvPolynomial.support_sum hd
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨a, ha, hda⟩
  exact hf a ha d hda

private lemma degree_of_mem_support_mul {ι R : Type*} [CommRing R] [DecidableEq ι]
    {p q : MvPolynomial ι R} {k₁ k₂ : ℕ}
    (hp : ∀ d ∈ p.support, d.degree = k₁)
    (hq : ∀ d ∈ q.support, d.degree = k₂)
    {d : ι →₀ ℕ} (hd : d ∈ (p * q).support) :
    d.degree = k₁ + k₂ := by
  have hmem := MvPolynomial.support_mul p q hd
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨a, ha, b, hb, rfl⟩
  rw [map_add Finsupp.degree a b, hp a ha, hq b hb]

private lemma degree_of_mem_support_prod {ι α R : Type*} [CommRing R] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (f : α → MvPolynomial ι R)
    (hf : ∀ a ∈ s, ∀ d ∈ (f a).support, d.degree = 1)
    {d : ι →₀ ℕ} (hd : d ∈ (∏ a ∈ s, f a).support) :
    d.degree = s.card := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty] at hd ⊢
    have h1 : (1 : MvPolynomial ι R) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hd
    have hsub := MvPolynomial.support_monomial_subset hd
    rw [Finset.mem_singleton] at hsub
    subst hsub
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rw [Finset.card_insert_of_notMem ha, Nat.add_comm]
    refine degree_of_mem_support_mul (k₁ := 1) (k₂ := s.card) ?_ ?_ hd
    · exact hf a (Finset.mem_insert_self a s)
    · intro d' hd'
      exact ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) hd'

private lemma degree_of_mem_support_C_mul_X {ι R : Type*} [CommRing R] [DecidableEq ι]
    (c : R) (i : ι) {d : ι →₀ ℕ} (hd : d ∈ (MvPolynomial.C c * MvPolynomial.X i).support) :
    d.degree = 1 := by
  have hEq : MvPolynomial.C c * MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) c := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  rw [hEq] at hd
  have hsub := MvPolynomial.support_monomial_subset hd
  rw [Finset.mem_singleton] at hsub
  subst hsub
  simp [Finsupp.degree_single]

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℂ) :
    t = ∑ i : ι, t i • Pi.single i (1 : ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma norm_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    ‖M.mulVec z‖ ≤ (∑ r : Fin n, ∑ c : Fin n, ‖M r c‖) * ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  calc
    ‖M.mulVec z r‖ = ‖∑ c : Fin n, M r c * z c‖ := rfl
    _ ≤ ∑ c : Fin n, ‖M r c * z c‖ := norm_sum_le _ _
    _ = ∑ c : Fin n, ‖M r c‖ * ‖z c‖ := by
      refine Finset.sum_congr rfl fun c _ => norm_mul _ _
    _ ≤ ∑ c : Fin n, ‖M r c‖ * ‖z‖ := by
      refine Finset.sum_le_sum fun c _ => ?_
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z c) (norm_nonneg _)
    _ = (∑ c : Fin n, ‖M r c‖) * ‖z‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ r' : Fin n, ∑ c : Fin n, ‖M r' c‖) * ‖z‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Finset.single_le_sum
        (fun r' _ => Finset.sum_nonneg fun c _ => norm_nonneg _) (Finset.mem_univ r)

private theorem solve_H2 :
    OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1.H2 := by
  intro ι _ _ m E _ _ _ D T ⟨L, hL⟩
  let A : (ι → ℂ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun t r c => ((T t) (D (Pi.single c (1 : ℂ)))) r
  let Mpoly : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial ι ℂ) :=
    fun r c => ∑ i : ι, MvPolynomial.C (((T (Pi.single i (1 : ℂ))) (D (Pi.single c (1 : ℂ)))) r) *
      MvPolynomial.X i
  have hA_expand : ∀ t r c, A t r c =
      ∑ i : ι, t i * ((T (Pi.single i (1 : ℂ))) (D (Pi.single c (1 : ℂ)))) r := by
    intro t r c
    change ((T t) (D (Pi.single c (1 : ℂ)))) r = _
    conv_lhs => rw [pi_eq_sum_single t]
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
  have hMpoly_eval : ∀ t, (MvPolynomial.eval t).mapMatrix Mpoly = A t := by
    intro t
    ext r c
    change MvPolynomial.eval t (Mpoly r c) = A t r c
    simp only [Mpoly, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, hA_expand]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hA_mulVec : ∀ t u, (A t).mulVec u = T t (D u) := by
    intro t u
    ext r
    conv_rhs => rw [pi_eq_sum_single u]
    rw [map_sum, map_sum]
    simp only [Matrix.mulVec, dotProduct, A, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hAL : A L = 1 := by
    ext r c
    have hLc : (T L) (D (Pi.single c (1 : ℂ))) = Pi.single c (1 : ℂ) :=
      LinearMap.congr_fun hL (Pi.single c (1 : ℂ))
    simp only [A, hLc, Pi.single_apply, Matrix.one_apply]
  let P : MvPolynomial ι ℂ := Mpoly.det
  have hP_eval : ∀ t, MvPolynomial.eval t P = (A t).det := by
    intro t
    change MvPolynomial.eval t Mpoly.det = (A t).det
    rw [RingHom.map_det, hMpoly_eval t]
  have hP_deg : ∀ d ∈ P.support, d.degree = m + 1 := by
    intro d hd
    change d ∈ Mpoly.det.support at hd
    rw [Matrix.det_apply] at hd
    refine degree_of_mem_support_sum Finset.univ _ (m + 1) ?_ hd
    intro σ _ d' hd'
    have hd'' : d' ∈ (∏ r : Fin (m + 1), Mpoly (σ r) r).support := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul] at hd'
        exact hd'
      · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul,
          MvPolynomial.support_neg] at hd'
        exact hd'
    have hprod := degree_of_mem_support_prod Finset.univ (fun r : Fin (m + 1) => Mpoly (σ r) r)
      (fun r _ d₂ hd₂ => degree_of_mem_support_sum Finset.univ _ 1
        (fun i _ d₃ hd₃ => degree_of_mem_support_C_mul_X _ i hd₃) hd₂) hd''
    simpa [Fintype.card_fin] using hprod
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.eval L P = 0 := by rw [h0, map_zero]
    rw [hP_eval L, hAL, Matrix.det_one] at h1
    exact one_ne_zero h1
  let S : Finset (ι →₀ ℕ) := P.support
  let v₀ : ↥S → ℂ := fun d => P.coeff d.val
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hP_ne
    have hc : v₀ ⟨d, hd⟩ = 0 := congrFun h0 ⟨d, hd⟩
    exact (MvPolynomial.mem_support_iff.mp hd) hc
  let cnorm : ℝ := ‖v₀‖
  have hcnorm_pos : 0 < cnorm := norm_pos_iff.mpr hv₀_ne
  let v : ↥S → ℂ := cnorm⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hcnorm_pos, cnorm]
    exact inv_mul_cancel₀ hcnorm_pos.ne'
  have hv_sum : (∑ d : ↥S, MvPolynomial.monomial d.val (v d)) =
      MvPolynomial.C ((cnorm⁻¹ : ℝ) : ℂ) * P := by
    have hterm : ∀ d : ↥S, MvPolynomial.monomial d.val (v d) =
        MvPolynomial.C ((cnorm⁻¹ : ℝ) : ℂ) * MvPolynomial.monomial d.val (P.coeff d.val) := by
      intro d
      rw [MvPolynomial.C_mul_monomial]
      rfl
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_coe_sort S (fun d => MvPolynomial.monomial d (P.coeff d))]
    exact P.as_sum.symm
  refine ⟨S, v, hP_deg, hv_norm, ?_⟩
  intro K hK
  let Ti : ι → (E →L[ℂ] (Fin (m + 1) → ℂ)) :=
    fun i => (T (Pi.single i (1 : ℂ))).toContinuousLinearMap
  have hT_bound : ∀ t w, ‖T t w‖ ≤ (∑ i : ι, ‖t i‖ * ‖Ti i‖) * ‖w‖ := by
    intro t w
    have hTw : T t w = ∑ i : ι, t i • Ti i w := by
      conv_lhs => rw [pi_eq_sum_single t]
      rw [map_sum]
      simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rfl
    rw [hTw]
    calc
      ‖∑ i : ι, t i • Ti i w‖ ≤ ∑ i : ι, ‖t i • Ti i w‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖t i‖ * ‖Ti i w‖ := by
        refine Finset.sum_congr rfl fun i _ => norm_smul _ _
      _ ≤ ∑ i : ι, ‖t i‖ * (‖Ti i‖ * ‖w‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left ((Ti i).le_opNorm w) (norm_nonneg _)
      _ = (∑ i : ι, ‖t i‖ * ‖Ti i‖) * ‖w‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hA_cont : Continuous A := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    simp_rw [hA_expand]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).mul continuous_const
  have hadj_cont : Continuous (fun t => (A t).adjugate) := hA_cont.matrix_adjugate
  let g : (ι → ℂ) → ℝ :=
    fun t => cnorm⁻¹ * (∑ r : Fin (m + 1), ∑ c : Fin (m + 1), ‖(A t).adjugate r c‖) *
      (∑ i : ι, ‖t i‖ * ‖Ti i‖)
  have hg_cont : Continuous g := by
    refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
    · refine continuous_finsetSum Finset.univ fun r _ => ?_
      refine continuous_finsetSum Finset.univ fun c _ => ?_
      exact ((continuous_apply c).comp ((continuous_apply r).comp hadj_cont)).norm
    · refine continuous_finsetSum Finset.univ fun i _ => ?_
      exact (continuous_apply i).norm.mul continuous_const
  obtain ⟨MK, hMK⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max MK 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht u hu w hTw
  have hcramer : (A t).det • u = (A t).adjugate.mulVec (T t w) := by
    calc
      (A t).det • u = ((A t).det • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).mulVec u := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((A t).adjugate * A t).mulVec u := by rw [Matrix.adjugate_mul]
      _ = (A t).adjugate.mulVec ((A t).mulVec u) := by rw [Matrix.mulVec_mulVec]
      _ = (A t).adjugate.mulVec (T t (D u)) := by rw [hA_mulVec]
      _ = (A t).adjugate.mulVec (T t w) := by rw [hTw]
  have hdet_le : ‖(A t).det‖ ≤
      (∑ r : Fin (m + 1), ∑ c : Fin (m + 1), ‖(A t).adjugate r c‖) *
        (∑ i : ι, ‖t i‖ * ‖Ti i‖) * ‖w‖ := by
    calc
      ‖(A t).det‖ = ‖(A t).det‖ * ‖u‖ := by rw [hu, mul_one]
      _ = ‖(A t).det • u‖ := (norm_smul _ _).symm
      _ = ‖(A t).adjugate.mulVec (T t w)‖ := by rw [hcramer]
      _ ≤ (∑ r : Fin (m + 1), ∑ c : Fin (m + 1), ‖(A t).adjugate r c‖) * ‖T t w‖ :=
        norm_mulVec_le _ _
      _ ≤ (∑ r : Fin (m + 1), ∑ c : Fin (m + 1), ‖(A t).adjugate r c‖) *
            ((∑ i : ι, ‖t i‖ * ‖Ti i‖) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hT_bound t w)
          (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hg_nonneg : 0 ≤ g t := by
    unfold g
    refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hcnorm_pos.le) ?_) ?_
    · exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg _
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hg_le : g t ≤ max MK 1 :=
    le_trans (le_trans (le_abs_self (g t)) (hMK t ht)) (le_max_left _ _)
  rw [hv_sum, map_mul, MvPolynomial.eval_C, hP_eval t, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hcnorm_pos]
  calc
    cnorm⁻¹ * ‖(A t).det‖ ≤
        cnorm⁻¹ * ((∑ r : Fin (m + 1), ∑ c : Fin (m + 1), ‖(A t).adjugate r c‖) *
          (∑ i : ι, ‖t i‖ * ‖Ti i‖) * ‖w‖) :=
      mul_le_mul_of_nonneg_left hdet_le (inv_nonneg.mpr hcnorm_pos.le)
    _ = g t * ‖w‖ := by
      unfold g
      ring
    _ ≤ max MK 1 * ‖w‖ := mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)

end OMA.P_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H2

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1.H2 :=
  OMA.P_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H2.solve_H2
