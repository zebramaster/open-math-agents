import OMAReductions.R_mo_162460_R1

/-!
Proof of `OMA.R_mo_162460_R1.H1`: the classical injective (`ε`) and projective (`π`)
tensor norms satisfy all Grothendieck `TensorNorm` axioms and `ε ≤ π`.

- `epsNorm` is defined as the supremum of `|dualPair f g u|` over unit-ball functionals
  `f ∈ E*`, `g ∈ F*`, and `piNorm` as the infimum of `∑ ‖x_j‖ * ‖y_j‖` over finite
  decompositions `u = ∑ x_j ⊗ₜ y_j`.
- Every element of `E ⊗_ℝ F` admits a finite decomposition, which yields boundedness
  of the `ε`-set, nonemptiness of the `π`-set, and `ε ≤ π`.
- Nondegeneracy (`ε(u) = 0 ↔ u = 0`) follows by expanding `u` in a finite basis of
  the span of its left factors and separating coordinates via Hahn–Banach
  (`exists_extension_norm_eq` and `exists_dual_vector''`).
- Finite generation for `ε` follows from norm-preserving Hahn–Banach extension from
  finite-dimensional subspaces, and for `π` from lifting any finite representation
  into the spans of its factors.
-/

namespace OMA.P_mo_162460_R1_H1

open OMA.S_mo_162460
open scoped BigOperators TensorProduct

private def epsSet (E F : BanachSpace) (u : TensorProduct ℝ E F) : Set ℝ :=
  {r : ℝ | ∃ (f : StrongDual ℝ E) (g : StrongDual ℝ F),
    ‖f‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧ |dualPair f g u| = r}

private noncomputable def epsVal (E F : BanachSpace) (u : TensorProduct ℝ E F) : ℝ :=
  sSup (epsSet E F u)

private def piSet (E F : BanachSpace) (u : TensorProduct ℝ E F) : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
    (∑ j, x j ⊗ₜ[ℝ] y j) = u ∧ (∑ j, ‖x j‖ * ‖y j‖) = r}

private noncomputable def piVal (E F : BanachSpace) (u : TensorProduct ℝ E F) : ℝ :=
  sInf (piSet E F u)

private lemma dualPair_tmul {E F : BanachSpace} (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (x : E) (y : F) :
    dualPair f g (x ⊗ₜ[ℝ] y) = f x * g y := rfl

private lemma dualPair_smul_left {E F : BanachSpace} (c : ℝ) (f : StrongDual ℝ E)
    (g : StrongDual ℝ F) (u : TensorProduct ℝ E F) :
    dualPair (c • f) g u = c * dualPair f g u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [dualPair_tmul, mul_assoc]
  | add u v ihu ihv => simp [map_add, ihu, ihv, mul_add]

private lemma dualPair_smul_right {E F : BanachSpace} (c : ℝ) (f : StrongDual ℝ E)
    (g : StrongDual ℝ F) (u : TensorProduct ℝ E F) :
    dualPair f (c • g) u = c * dualPair f g u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [dualPair_tmul, mul_left_comm]
  | add u v ihu ihv => simp [map_add, ihu, ihv, mul_add]

private lemma dualPair_map {E₁ E₂ F₁ F₂ : BanachSpace}
    (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂)
    (f : StrongDual ℝ E₂) (g : StrongDual ℝ F₂)
    (u : TensorProduct ℝ E₁ F₁) :
    dualPair f g (TensorProduct.map S.toLinearMap T.toLinearMap u) =
      dualPair (f.comp S) (g.comp T) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [dualPair_tmul]
  | add u v ihu ihv => simp [map_add, ihu, ihv]

private lemma exists_fin_rep {E F : BanachSpace} (u : TensorProduct ℝ E F) :
    ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F), (∑ j, x j ⊗ₜ[ℝ] y j) = u := by
  induction u using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | tmul x y =>
    exact ⟨1, ![x], ![y], by simp⟩
  | add u v ihu ihv =>
    obtain ⟨n₁, x₁, y₁, hu⟩ := ihu
    obtain ⟨n₂, x₂, y₂, hv⟩ := ihv
    refine ⟨n₁ + n₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hu, hv]

private lemma dualPair_le_rep_sum {E F : BanachSpace} (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    {n : ℕ} (x : Fin n → E) (y : Fin n → F) :
    |dualPair f g (∑ j, x j ⊗ₜ[ℝ] y j)| ≤ ‖f‖ * ‖g‖ * ∑ j, ‖x j‖ * ‖y j‖ := by
  rw [map_sum]
  calc
    |∑ j : Fin n, dualPair f g (x j ⊗ₜ[ℝ] y j)|
        ≤ ∑ j : Fin n, |dualPair f g (x j ⊗ₜ[ℝ] y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |f (x j)| * |g (y j)| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dualPair_tmul, abs_mul]
    _ ≤ ∑ j : Fin n, (‖f‖ * ‖x j‖) * (‖g‖ * ‖y j‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul (f.le_opNorm (x j)) (g.le_opNorm (y j)) (abs_nonneg _)
            (mul_nonneg (norm_nonneg f) (norm_nonneg (x j)))
    _ = ‖f‖ * ‖g‖ * ∑ j : Fin n, ‖x j‖ * ‖y j‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

private lemma epsSet_nonempty (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    (epsSet E F u).Nonempty := by
  refine ⟨0, 0, 0, by simp, by simp, ?_⟩
  have h0 : dualPair (0 : StrongDual ℝ E) (0 : StrongDual ℝ F) u = 0 := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [dualPair_tmul]
    | add u v ihu ihv => simp [map_add, ihu, ihv]
  simp [h0]

private lemma epsSet_bddAbove (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    BddAbove (epsSet E F u) := by
  obtain ⟨n, x, y, hu⟩ := exists_fin_rep u
  refine ⟨∑ j, ‖x j‖ * ‖y j‖, ?_⟩
  rintro r ⟨f, g, hf, hg, rfl⟩
  rw [← hu]
  have h1 := dualPair_le_rep_sum f g x y
  have hsum_nn : 0 ≤ ∑ j, ‖x j‖ * ‖y j‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfg : ‖f‖ * ‖g‖ ≤ 1 := by
    calc ‖f‖ * ‖g‖ ≤ 1 * 1 := mul_le_mul hf hg (norm_nonneg g) zero_le_one
    _ = 1 := one_mul 1
  nlinarith

private lemma piSet_nonempty (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    (piSet E F u).Nonempty := by
  obtain ⟨n, x, y, hu⟩ := exists_fin_rep u
  exact ⟨∑ j, ‖x j‖ * ‖y j‖, n, x, y, hu, rfl⟩

private lemma piSet_bddBelow (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    BddBelow (piSet E F u) := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, x, y, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma epsVal_nonneg (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    0 ≤ epsVal E F u := by
  have h0 : (0 : ℝ) ∈ epsSet E F u := by
    refine ⟨0, 0, by simp, by simp, ?_⟩
    have hz : dualPair (0 : StrongDual ℝ E) (0 : StrongDual ℝ F) u = 0 := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [dualPair_tmul]
      | add u v ihu ihv => simp [map_add, ihu, ihv]
    simp [hz]
  exact le_csSup (epsSet_bddAbove E F u) h0

private lemma piVal_nonneg (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    0 ≤ piVal E F u := by
  refine le_csInf (piSet_nonempty E F u) ?_
  rintro r ⟨n, x, y, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma epsVal_le_piVal (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    epsVal E F u ≤ piVal E F u := by
  refine le_csInf (piSet_nonempty E F u) ?_
  rintro r ⟨n, x, y, hu, rfl⟩
  refine csSup_le (epsSet_nonempty E F u) ?_
  rintro s ⟨f, g, hf, hg, rfl⟩
  rw [← hu]
  have h1 := dualPair_le_rep_sum f g x y
  have hsum_nn : 0 ≤ ∑ j, ‖x j‖ * ‖y j‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfg : ‖f‖ * ‖g‖ ≤ 1 := by
    calc ‖f‖ * ‖g‖ ≤ 1 * 1 := mul_le_mul hf hg (norm_nonneg g) zero_le_one
    _ = 1 := one_mul 1
  nlinarith

private lemma dual_le_epsVal (E F : BanachSpace) (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (u : TensorProduct ℝ E F) :
    |dualPair f g u| ≤ ‖f‖ * ‖g‖ * epsVal E F u := by
  by_cases hf : f = 0
  · subst hf
    have hz : dualPair (0 : StrongDual ℝ E) g u = 0 := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [dualPair_tmul]
      | add u v ihu ihv => simp [map_add, ihu, ihv]
    simp [hz]
  · by_cases hg : g = 0
    · subst hg
      have hz : dualPair f (0 : StrongDual ℝ F) u = 0 := by
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [dualPair_tmul]
        | add u v ihu ihv => simp [map_add, ihu, ihv]
      simp [hz]
    · have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      let f' : StrongDual ℝ E := ‖f‖⁻¹ • f
      let g' : StrongDual ℝ F := ‖g‖⁻¹ • g
      have hf' : ‖f'‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hfpos)),
          inv_mul_cancel₀ (ne_of_gt hfpos)]
      have hg' : ‖g'‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hgpos)),
          inv_mul_cancel₀ (ne_of_gt hgpos)]
      have hmem : |dualPair f' g' u| ∈ epsSet E F u := ⟨f', g', hf', hg', rfl⟩
      have hle : |dualPair f' g' u| ≤ epsVal E F u := le_csSup (epsSet_bddAbove E F u) hmem
      have hscale : |dualPair f' g' u| = ‖f‖⁻¹ * ‖g‖⁻¹ * |dualPair f g u| := by
        dsimp only [f', g']
        rw [dualPair_smul_left, dualPair_smul_right, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hfpos), abs_of_pos (inv_pos.mpr hgpos), mul_assoc]
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (le_of_lt hfpos) (le_of_lt hgpos))
      have hcancel : ‖f‖ * ‖g‖ * (‖f‖⁻¹ * ‖g‖⁻¹ * |dualPair f g u|) = |dualPair f g u| := by
        field_simp [ne_of_gt hfpos, ne_of_gt hgpos]
      rwa [hcancel] at hmul

private lemma dual_le_piVal (E F : BanachSpace) (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (u : TensorProduct ℝ E F) :
    |dualPair f g u| ≤ ‖f‖ * ‖g‖ * piVal E F u := by
  calc
    |dualPair f g u| ≤ ‖f‖ * ‖g‖ * epsVal E F u := dual_le_epsVal E F f g u
    _ ≤ ‖f‖ * ‖g‖ * piVal E F u :=
      mul_le_mul_of_nonneg_left (epsVal_le_piVal E F u) (mul_nonneg (norm_nonneg f) (norm_nonneg g))

private lemma eq_zero_of_forall_dualPair_eq_zero {E F : BanachSpace} {u : TensorProduct ℝ E F}
    (h : ∀ (f : StrongDual ℝ E) (g : StrongDual ℝ F), dualPair f g u = 0) :
    u = 0 := by
  classical
  obtain ⟨n, x, y, rfl⟩ := exists_fin_rep u
  let M : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let b := Module.finBasis ℝ M
  let d := Module.finrank ℝ M
  have hrep :
      (∑ j : Fin n, x j ⊗ₜ[ℝ] y j) =
        ∑ k : Fin d, ((b k : M) : E) ⊗ₜ[ℝ] (∑ j : Fin n, (b.repr ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ k) • y j) := by
    have hstep : ∀ j : Fin n,
        x j ⊗ₜ[ℝ] y j =
          ∑ k : Fin d, ((b k : M) : E) ⊗ₜ[ℝ] ((b.repr ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ k) • y j) := by
      intro j
      let xj : M := ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
      have hxj : x j = ∑ k : Fin d, (b.repr xj k) • ((b k : M) : E) := by
        have h1 := (b.sum_repr xj).symm
        have h2 := congrArg Subtype.val h1
        simpa only [xj, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h2
      conv_lhs => rw [hxj]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [TensorProduct.smul_tmul]
    calc
      (∑ j : Fin n, x j ⊗ₜ[ℝ] y j)
          = ∑ j : Fin n, ∑ k : Fin d,
              ((b k : M) : E) ⊗ₜ[ℝ] ((b.repr ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ k) • y j) :=
            Finset.sum_congr rfl fun j _ => hstep j
      _ = ∑ k : Fin d, ∑ j : Fin n,
              ((b k : M) : E) ⊗ₜ[ℝ] ((b.repr ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ k) • y j) :=
            Finset.sum_comm
      _ = ∑ k : Fin d, ((b k : M) : E) ⊗ₜ[ℝ]
              (∑ j : Fin n, (b.repr ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ k) • y j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [TensorProduct.tmul_sum]
  rw [hrep] at h ⊢
  refine Finset.sum_eq_zero fun k _ => ?_
  let w : Fin d → F := fun m => ∑ j : Fin n, (b.repr ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ m) • y j
  have hwk : w k = 0 := by
    let coordL : StrongDual ℝ M := (b.coord k).toContinuousLinearMap
    obtain ⟨f, hfext, _⟩ := exists_extension_norm_eq M coordL
    obtain ⟨g, _, hgw⟩ := exists_dual_vector'' ℝ (w k)
    have hzero := h f g
    rw [map_sum] at hzero
    have heval : (∑ m : Fin d, dualPair f g (((b m : M) : E) ⊗ₜ[ℝ] w m)) = g (w k) := by
      rw [Finset.sum_eq_single k]
      · rw [dualPair_tmul, hfext (b k)]
        simp [coordL, Module.Basis.coord_apply]
      · intro m _ hmk
        rw [dualPair_tmul, hfext (b m)]
        simp [coordL, Module.Basis.coord_apply, hmk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hnorm0 : ‖w k‖ = 0 := by
      have hgw' : g (w k) = ‖w k‖ := by simpa using hgw
      rw [← hgw', ← heval]
      exact hzero
    exact norm_eq_zero.mp hnorm0
  change ((b k : M) : E) ⊗ₜ[ℝ] w k = 0
  rw [hwk, TensorProduct.tmul_zero]

private lemma epsVal_eq_zero (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    epsVal E F u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    refine eq_zero_of_forall_dualPair_eq_zero fun f g => ?_
    have hle := dual_le_epsVal E F f g u
    rw [h0, mul_zero] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · rintro rfl
    apply le_antisymm
    · refine csSup_le (epsSet_nonempty E F 0) ?_
      rintro r ⟨f, g, _, _, rfl⟩
      simp
    · exact epsVal_nonneg E F 0

private lemma piVal_eq_zero (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    piVal E F u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    have heps0 : epsVal E F u = 0 :=
      le_antisymm (h0 ▸ epsVal_le_piVal E F u) (epsVal_nonneg E F u)
    exact (epsVal_eq_zero E F u).mp heps0
  · rintro rfl
    apply le_antisymm
    · refine csInf_le (piSet_bddBelow E F 0) ?_
      exact ⟨0, fun i => i.elim0, fun i => i.elim0, by simp, by simp⟩
    · exact piVal_nonneg E F 0

private lemma epsVal_add_le (E F : BanachSpace) (u v : TensorProduct ℝ E F) :
    epsVal E F (u + v) ≤ epsVal E F u + epsVal E F v := by
  refine csSup_le (epsSet_nonempty E F (u + v)) ?_
  rintro r ⟨f, g, hf, hg, rfl⟩
  rw [map_add]
  have hu : |dualPair f g u| ≤ epsVal E F u :=
    le_csSup (epsSet_bddAbove E F u) ⟨f, g, hf, hg, rfl⟩
  have hv : |dualPair f g v| ≤ epsVal E F v :=
    le_csSup (epsSet_bddAbove E F v) ⟨f, g, hf, hg, rfl⟩
  exact le_trans (abs_add_le _ _) (add_le_add hu hv)

private lemma piVal_add_le (E F : BanachSpace) (u v : TensorProduct ℝ E F) :
    piVal E F (u + v) ≤ piVal E F u + piVal E F v := by
  have h1 : ∀ r₁ ∈ piSet E F u, piVal E F (u + v) - r₁ ≤ piVal E F v := by
    intro r₁ hr₁
    refine le_csInf (piSet_nonempty E F v) ?_
    rintro r₂ ⟨n₂, x₂, y₂, hv, rfl⟩
    rcases hr₁ with ⟨n₁, x₁, y₁, hu, rfl⟩
    have hmem : (∑ j, ‖x₁ j‖ * ‖y₁ j‖) + (∑ j, ‖x₂ j‖ * ‖y₂ j‖) ∈ piSet E F (u + v) := by
      refine ⟨n₁ + n₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_, ?_⟩
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, hu, hv]
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
    have hle : piVal E F (u + v) ≤ (∑ j, ‖x₁ j‖ * ‖y₁ j‖) + (∑ j, ‖x₂ j‖ * ‖y₂ j‖) :=
      csInf_le (piSet_bddBelow E F (u + v)) hmem
    linarith
  have h2 : piVal E F (u + v) - piVal E F v ≤ piVal E F u := by
    refine le_csInf (piSet_nonempty E F u) fun r₁ hr₁ => ?_
    linarith [h1 r₁ hr₁]
  linarith

private lemma epsVal_smul (E F : BanachSpace) (c : ℝ) (u : TensorProduct ℝ E F) :
    epsVal E F (c • u) = |c| * epsVal E F u := by
  by_cases hc : c = 0
  · subst hc
    simp [(epsVal_eq_zero E F 0).mpr rfl]
  · apply le_antisymm
    · refine csSup_le (epsSet_nonempty E F (c • u)) ?_
      rintro r ⟨f, g, hf, hg, rfl⟩
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (epsSet_bddAbove E F u) ⟨f, g, hf, hg, rfl⟩) (abs_nonneg c)
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine csSup_le (epsSet_nonempty E F u) ?_
      rintro r ⟨f, g, hf, hg, rfl⟩
      rw [le_div_iff₀' hcpos]
      have hmem : |c| * |dualPair f g u| ∈ epsSet E F (c • u) :=
        ⟨f, g, hf, hg, by rw [map_smul, smul_eq_mul, abs_mul]⟩
      exact le_csSup (epsSet_bddAbove E F (c • u)) hmem

private lemma piVal_smul_le (E F : BanachSpace) (c : ℝ) (u : TensorProduct ℝ E F) :
    piVal E F (c • u) ≤ |c| * piVal E F u := by
  by_cases hc : c = 0
  · subst hc
    simp [(piVal_eq_zero E F 0).mpr rfl]
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    rw [← div_le_iff₀' hcpos]
    refine le_csInf (piSet_nonempty E F u) ?_
    rintro r ⟨n, x, y, hu, rfl⟩
    rw [div_le_iff₀' hcpos]
    have hmem : |c| * ∑ j, ‖x j‖ * ‖y j‖ ∈ piSet E F (c • u) := by
      refine ⟨n, fun j => c • x j, y, ?_, ?_⟩
      · rw [← hu, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul']
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact csInf_le (piSet_bddBelow E F (c • u)) hmem

private lemma piVal_smul (E F : BanachSpace) (c : ℝ) (u : TensorProduct ℝ E F) :
    piVal E F (c • u) = |c| * piVal E F u := by
  by_cases hc : c = 0
  · subst hc
    simp [(piVal_eq_zero E F 0).mpr rfl]
  · apply le_antisymm (piVal_smul_le E F c u)
    have h1 := piVal_smul_le E F c⁻¹ (c • u)
    rw [inv_smul_smul₀ hc, abs_inv] at h1
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hcpos)
    have hcancel : |c| * (|c|⁻¹ * piVal E F (c • u)) = piVal E F (c • u) := by
      field_simp [ne_of_gt hcpos]
    rwa [hcancel] at h2

private lemma piVal_tmul_le (E F : BanachSpace) (x : E) (y : F) :
    piVal E F (x ⊗ₜ[ℝ] y) ≤ ‖x‖ * ‖y‖ := by
  refine csInf_le (piSet_bddBelow E F (x ⊗ₜ[ℝ] y)) ?_
  exact ⟨1, ![x], ![y], by simp, by simp⟩

private lemma epsVal_tmul_le (E F : BanachSpace) (x : E) (y : F) :
    epsVal E F (x ⊗ₜ[ℝ] y) ≤ ‖x‖ * ‖y‖ :=
  le_trans (epsVal_le_piVal E F _) (piVal_tmul_le E F x y)

private lemma epsVal_map_le (E₁ E₂ F₁ F₂ : BanachSpace) (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂)
    (u : TensorProduct ℝ E₁ F₁) :
    epsVal E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤
      ‖S‖ * ‖T‖ * epsVal E₁ F₁ u := by
  refine csSup_le (epsSet_nonempty E₂ F₂ _) ?_
  rintro r ⟨f, g, hf, hg, rfl⟩
  rw [dualPair_map]
  have h1 := dual_le_epsVal E₁ F₁ (f.comp S) (g.comp T) u
  have hfs : ‖f.comp S‖ ≤ ‖S‖ := by
    calc ‖f.comp S‖ ≤ ‖f‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le f S
    _ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg S)
    _ = ‖S‖ := one_mul _
  have hgt : ‖g.comp T‖ ≤ ‖T‖ := by
    calc ‖g.comp T‖ ≤ ‖g‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le g T
    _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg T)
    _ = ‖T‖ := one_mul _
  have hmul : ‖f.comp S‖ * ‖g.comp T‖ ≤ ‖S‖ * ‖T‖ :=
    mul_le_mul hfs hgt (norm_nonneg _) (norm_nonneg S)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hmul (epsVal_nonneg E₁ F₁ u))

private lemma piVal_map_le (E₁ E₂ F₁ F₂ : BanachSpace) (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂)
    (u : TensorProduct ℝ E₁ F₁) :
    piVal E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤
      ‖S‖ * ‖T‖ * piVal E₁ F₁ u := by
  by_cases hST : ‖S‖ * ‖T‖ = 0
  · rcases mul_eq_zero.mp hST with hS | hT
    · have hS0 : S = 0 := norm_eq_zero.mp hS
      subst hS0
      simp [(piVal_eq_zero E₂ F₂ 0).mpr rfl]
    · have hT0 : T = 0 := norm_eq_zero.mp hT
      subst hT0
      simp [(piVal_eq_zero E₂ F₂ 0).mpr rfl]
  · have hpos : 0 < ‖S‖ * ‖T‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg S) (norm_nonneg T)) (Ne.symm hST)
    rw [← div_le_iff₀' hpos]
    refine le_csInf (piSet_nonempty E₁ F₁ u) ?_
    rintro r ⟨n, x, y, hu, rfl⟩
    rw [div_le_iff₀' hpos]
    have hmem : (∑ j, ‖S (x j)‖ * ‖T (y j)‖) ∈
        piSet E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) := by
      refine ⟨n, fun j => S (x j), fun j => T (y j), ?_, rfl⟩
      rw [← hu, map_sum]
      refine Finset.sum_congr rfl fun j _ => rfl
    have hle := csInf_le (piSet_bddBelow E₂ F₂ _) hmem
    have hsum : (∑ j, ‖S (x j)‖ * ‖T (y j)‖) ≤ ‖S‖ * ‖T‖ * ∑ j, ‖x j‖ * ‖y j‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        ‖S (x j)‖ * ‖T (y j)‖
            ≤ (‖S‖ * ‖x j‖) * (‖T‖ * ‖y j‖) :=
              mul_le_mul (S.le_opNorm (x j)) (T.le_opNorm (y j)) (norm_nonneg _)
                (mul_nonneg (norm_nonneg S) (norm_nonneg (x j)))
        _ = ‖S‖ * ‖T‖ * (‖x j‖ * ‖y j‖) := by ring
    exact le_trans hle hsum

private lemma epsVal_finitely_generated (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    epsVal E F u = sInf {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      epsVal ⟨M⟩ ⟨N⟩ v = r} := by
  let S : Set ℝ := {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      epsVal ⟨M⟩ ⟨N⟩ v = r}
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨M, N, hM, hN, v, _, rfl⟩
    exact epsVal_nonneg ⟨M⟩ ⟨N⟩ v
  obtain ⟨n, x, y, hu⟩ := exists_fin_rep u
  let M₀ : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  let N₀ : Submodule ℝ F := Submodule.span ℝ (Set.range y)
  have hM₀ : FiniteDimensional ℝ M₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have hN₀ : FiniteDimensional ℝ N₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  let v₀ : TensorProduct ℝ M₀ N₀ :=
    ∑ j : Fin n, (⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ : M₀) ⊗ₜ[ℝ]
      (⟨y j, Submodule.subset_span ⟨j, rfl⟩⟩ : N₀)
  have hv₀_map : TensorProduct.map M₀.subtype N₀.subtype v₀ = u := by
    rw [← hu, map_sum]
    rfl
  have hS_ne : S.Nonempty := ⟨epsVal ⟨M₀⟩ ⟨N₀⟩ v₀, M₀, N₀, hM₀, hN₀, v₀, hv₀_map, rfl⟩
  apply le_antisymm
  · refine le_csInf hS_ne ?_
    rintro r ⟨M, N, hM, hN, v, hv, rfl⟩
    have h1 := epsVal_map_le ⟨M⟩ E ⟨N⟩ F M.subtypeL N.subtypeL v
    have hsub : TensorProduct.map M.subtypeL.toLinearMap N.subtypeL.toLinearMap v = u := hv
    rw [hsub] at h1
    have hle1 : ‖M.subtypeL‖ ≤ 1 := M.norm_subtypeL_le
    have hle2 : ‖N.subtypeL‖ ≤ 1 := N.norm_subtypeL_le
    have hmul : ‖M.subtypeL‖ * ‖N.subtypeL‖ ≤ 1 := by
      calc ‖M.subtypeL‖ * ‖N.subtypeL‖ ≤ 1 * 1 :=
            mul_le_mul hle1 hle2 (ContinuousLinearMap.opNorm_nonneg N.subtypeL) zero_le_one
      _ = 1 := one_mul 1
    exact le_trans h1 (by nlinarith [epsVal_nonneg ⟨M⟩ ⟨N⟩ v])
  · refine le_trans (csInf_le hS_bdd ⟨M₀, N₀, hM₀, hN₀, v₀, hv₀_map, rfl⟩) ?_
    refine csSup_le (epsSet_nonempty ⟨M₀⟩ ⟨N₀⟩ v₀) ?_
    rintro r ⟨f₀, g₀, hf₀, hg₀, rfl⟩
    obtain ⟨f, hfext, hfnorm⟩ := exists_extension_norm_eq M₀ f₀
    obtain ⟨g, hgext, hgnorm⟩ := exists_extension_norm_eq N₀ g₀
    have heq : dualPair f₀ g₀ v₀ = dualPair f g u := by
      rw [← hu]
      dsimp only [v₀]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dualPair_tmul, dualPair_tmul]
      exact congrArg₂ (· * ·)
        (hfext ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩).symm
        (hgext ⟨y j, Submodule.subset_span ⟨j, rfl⟩⟩).symm
    rw [heq]
    exact le_csSup (epsSet_bddAbove E F u) ⟨f, g, hfnorm.symm ▸ hf₀, hgnorm.symm ▸ hg₀, rfl⟩

private lemma piVal_finitely_generated (E F : BanachSpace) (u : TensorProduct ℝ E F) :
    piVal E F u = sInf {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      piVal ⟨M⟩ ⟨N⟩ v = r} := by
  let S : Set ℝ := {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      piVal ⟨M⟩ ⟨N⟩ v = r}
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨M, N, hM, hN, v, _, rfl⟩
    exact piVal_nonneg ⟨M⟩ ⟨N⟩ v
  obtain ⟨n₀, x₀, y₀, hu₀⟩ := exists_fin_rep u
  let M₀ : Submodule ℝ E := Submodule.span ℝ (Set.range x₀)
  let N₀ : Submodule ℝ F := Submodule.span ℝ (Set.range y₀)
  have hM₀ : FiniteDimensional ℝ M₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range x₀)
  have hN₀ : FiniteDimensional ℝ N₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range y₀)
  let v₀ : TensorProduct ℝ M₀ N₀ :=
    ∑ j : Fin n₀, (⟨x₀ j, Submodule.subset_span ⟨j, rfl⟩⟩ : M₀) ⊗ₜ[ℝ]
      (⟨y₀ j, Submodule.subset_span ⟨j, rfl⟩⟩ : N₀)
  have hv₀_map : TensorProduct.map M₀.subtype N₀.subtype v₀ = u := by
    rw [← hu₀, map_sum]; rfl
  have hS_ne : S.Nonempty := ⟨piVal ⟨M₀⟩ ⟨N₀⟩ v₀, M₀, N₀, hM₀, hN₀, v₀, hv₀_map, rfl⟩
  apply le_antisymm
  · refine le_csInf hS_ne ?_
    rintro r ⟨M, N, hM, hN, v, hv, rfl⟩
    have h1 := piVal_map_le ⟨M⟩ E ⟨N⟩ F M.subtypeL N.subtypeL v
    have hsub : TensorProduct.map M.subtypeL.toLinearMap N.subtypeL.toLinearMap v = u := hv
    rw [hsub] at h1
    have hle1 : ‖M.subtypeL‖ ≤ 1 := M.norm_subtypeL_le
    have hle2 : ‖N.subtypeL‖ ≤ 1 := N.norm_subtypeL_le
    have hmul : ‖M.subtypeL‖ * ‖N.subtypeL‖ ≤ 1 := by
      calc ‖M.subtypeL‖ * ‖N.subtypeL‖ ≤ 1 * 1 :=
            mul_le_mul hle1 hle2 (ContinuousLinearMap.opNorm_nonneg N.subtypeL) zero_le_one
      _ = 1 := one_mul 1
    exact le_trans h1 (by nlinarith [piVal_nonneg ⟨M⟩ ⟨N⟩ v])
  · refine le_csInf (piSet_nonempty E F u) ?_
    rintro r ⟨n, x, y, hu, rfl⟩
    let M : Submodule ℝ E := Submodule.span ℝ (Set.range x)
    let N : Submodule ℝ F := Submodule.span ℝ (Set.range y)
    have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    have hN : FiniteDimensional ℝ N := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
    let x' : Fin n → M := fun j => ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
    let y' : Fin n → N := fun j => ⟨y j, Submodule.subset_span ⟨j, rfl⟩⟩
    let v : TensorProduct ℝ M N := ∑ j : Fin n, x' j ⊗ₜ[ℝ] y' j
    have hv_map : TensorProduct.map M.subtype N.subtype v = u := by
      rw [← hu, map_sum]; rfl
    have hle1 : sInf S ≤ piVal ⟨M⟩ ⟨N⟩ v :=
      csInf_le hS_bdd ⟨M, N, hM, hN, v, hv_map, rfl⟩
    have hle2 : piVal ⟨M⟩ ⟨N⟩ v ≤ ∑ j, ‖x j‖ * ‖y j‖ := by
      refine csInf_le (piSet_bddBelow ⟨M⟩ ⟨N⟩ v) ?_
      exact ⟨n, x', y', rfl, rfl⟩
    exact le_trans hle1 hle2

private noncomputable def epsTensorNorm : TensorNorm where
  norm := epsVal
  norm_nonneg := epsVal_nonneg
  norm_eq_zero := epsVal_eq_zero
  norm_add_le := epsVal_add_le
  norm_smul := epsVal_smul
  norm_tmul_le := epsVal_tmul_le
  dual_le_norm := dual_le_epsVal
  map_le := epsVal_map_le
  finitely_generated := epsVal_finitely_generated

private noncomputable def piTensorNorm : TensorNorm where
  norm := piVal
  norm_nonneg := piVal_nonneg
  norm_eq_zero := piVal_eq_zero
  norm_add_le := piVal_add_le
  norm_smul := piVal_smul
  norm_tmul_le := piVal_tmul_le
  dual_le_norm := dual_le_piVal
  map_le := piVal_map_le
  finitely_generated := piVal_finitely_generated

end OMA.P_mo_162460_R1_H1

theorem OMA.solution : OMA.R_mo_162460_R1.H1 :=
  ⟨OMA.P_mo_162460_R1_H1.epsTensorNorm, OMA.P_mo_162460_R1_H1.piTensorNorm,
    fun _ _ _ => rfl, fun _ _ _ => rfl, OMA.P_mo_162460_R1_H1.epsVal_le_piVal⟩
