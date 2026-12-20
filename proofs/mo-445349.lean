import OMAStatements.S_mo_445349
import Mathlib

/-!
Source: https://mathoverflow.net/questions/445349
The linear kernel interpretation follows Jeffrey Case's comment.
The obstruction comes from comparing two positive constant conformal factors.
-/

open MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff
open OMA.S_mo_445349

namespace OMA.S_mo_445349_Proof

private lemma sigma_const_pos {n k : ℕ} (hkn : k ≤ n)
    {t : ℝ} (ht : 0 < t) :
    0 < sigma k (fun _ : Fin n => t) := by
  classical
  have hcard :
      0 < ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  unfold sigma
  apply Finset.sum_pos
  · intro s _
    exact Finset.prod_pos (fun _ _ => ht)
  · exact Finset.card_pos.mp hcard

private lemma sigma_const_mono {n k : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    sigma k (fun _ : Fin n => s) ≤
      sigma k (fun _ : Fin n => t) := by
  classical
  unfold sigma
  apply Finset.sum_le_sum
  intro u _
  exact Finset.prod_le_prod (fun _ _ => hs) (fun _ _ => hst)

private lemma gamma_const {n k : ℕ} (hkn : k ≤ n)
    {t : ℝ} (ht : 0 < t) :
    (fun _ : Fin n => t) ∈ gamma n k := by
  let F : ℝ → Fin n → ℝ := fun r _ => r
  let U : Set (Fin n → ℝ) := F '' Set.Ioi (0 : ℝ)
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    exact continuous_id
  have hU : IsPreconnected U := by
    exact isPreconnected_Ioi.image F hF.continuousOn
  have hsub : U ⊆ {l : Fin n → ℝ | 0 < sigma k l} := by
    rintro _ ⟨r, hr, rfl⟩
    exact sigma_const_pos hkn (show 0 < r from hr)
  have hone : (fun _ : Fin n => (1 : ℝ)) ∈ U := by
    exact ⟨1, Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1), rfl⟩
  have htU : (fun _ : Fin n => t) ∈ U := by
    exact ⟨t, ht, rfl⟩
  unfold gamma
  have hcomp :
      U ⊆ connectedComponentIn
        {l : Fin n → ℝ | 0 < sigma k l} (fun _ => 1) := by
    exact hU.subset_connectedComponentIn hone hsub

  exact hcomp htU

private lemma sphere_ne_zero {n : ℕ} (p : Sphere n) :
    (p : Ambient n) ≠ 0 := by
  have hp : ‖(p : Ambient n)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  intro hz
  rw [hz, norm_zero] at hp
  exact zero_ne_one hp

private lemma tangent_finrank {n : ℕ} (p : Sphere n) :
    Module.finrank ℝ (Tangent p) = n := by
  have hp := sphere_ne_zero p
  have hline :
      Module.finrank ℝ (ℝ ∙ (p : Ambient n)) = 1 := by
    exact finrank_span_singleton hp
  have hamb : Module.finrank ℝ (Ambient n) = n + 1 := by
    simp [Ambient, finrank_euclideanSpace]
  have hdim :=
    (ℝ ∙ (p : Ambient n)).finrank_add_finrank_orthogonal
  change Module.finrank ℝ (ℝ ∙ (p : Ambient n)) +
    Module.finrank ℝ (Tangent p) =
      Module.finrank ℝ (Ambient n) at hdim
  rw [hline, hamb] at hdim
  omega

private noncomputable def tangentBasis {n : ℕ} (p : Sphere n) :
    OrthonormalBasis (Fin n) ℝ (Tangent p) :=
  (stdOrthonormalBasis ℝ (Tangent p)).reindex
    (finCongr (tangent_finrank p))

private lemma schouten_const {n : ℕ} (c : ℝ) (p : Sphere n)
    (a b : Tangent p) :
    schouten (fun _ : Ambient n => c) p a b =
      inner ℝ a b / 2 := by
  have hd :
      fderiv ℝ (fun _ : Ambient n => c) =
        (fun _ : Ambient n => (0 : Ambient n →L[ℝ] ℝ)) := by
    funext x
    simp
  have hdd :
      fderiv ℝ (fun _ : Ambient n => (0 : Ambient n →L[ℝ] ℝ))
        (p : Ambient n) = 0 := by
    simp
  unfold schouten
  dsimp only
  simp [ContinuousLinearMap.opNorm_zero]

private noncomputable def eigenvalue (n : ℕ) (c : ℝ) : ℝ :=
  1 / (2 * metricScale n c)

private noncomputable def curvature (n k : ℕ) (c : ℝ) : ℝ :=
  sigma k (fun _ : Fin n => eigenvalue n c)

private lemma scale_pos (n : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < metricScale n c := by
  unfold metricScale
  exact Real.rpow_pos_of_pos hc _

private lemma eigenvalue_pos (n : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < eigenvalue n c := by
  unfold eigenvalue
  exact div_pos zero_lt_one (mul_pos (by norm_num) (scale_pos n hc))

private lemma curvature_pos {n k : ℕ} (hkn : k ≤ n)
    {c : ℝ} (hc : 0 < c) :
    0 < curvature n k c := by
  exact sigma_const_pos hkn (eigenvalue_pos n hc)

private lemma scale_mul_eigenvalue (n : ℕ) {c : ℝ}
    (hc : 0 < c) :
    metricScale n c * eigenvalue n c = 1 / 2 := by
  have hscale : metricScale n c ≠ 0 := (scale_pos n hc).ne'
  unfold eigenvalue
  field_simp

private lemma constant_solves {n k : ℕ} (hkn : k ≤ n)
    {c : ℝ} (hc : 0 < c) :
    Solves k (fun _ : Sphere n => curvature n k c)
      (fun _ : Sphere n => c) := by
  refine ⟨fun _ => hc, fun _ : Ambient n => c,
    contDiff_const, fun _ => rfl, ?_⟩
  intro p
  refine ⟨tangentBasis p, fun _ => eigenvalue n c, ?_, ?_, rfl⟩
  · intro i j
    rw [schouten_const, scale_mul_eigenvalue n hc]
    ring
  · exact gamma_const hkn (eigenvalue_pos n hc)

private lemma scale_one (n : ℕ) :
    metricScale n 1 = 1 := by
  simp [metricScale]

private lemma scale_two_ge_one {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ metricScale n 2 := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hm : 0 < (n : ℝ) - 2 := by
    linarith
  unfold metricScale
  apply Real.one_le_rpow
  · norm_num
  · exact div_nonneg (by norm_num) hm.le

private lemma eigenvalue_two_le_one {n : ℕ} (hn : 3 ≤ n) :
    eigenvalue n 2 ≤ eigenvalue n 1 := by
  unfold eigenvalue
  rw [scale_one]
  apply one_div_le_one_div_of_le
  · norm_num
  · exact mul_le_mul_of_nonneg_left
      (scale_two_ge_one hn) (by norm_num)

private lemma curvature_two_le_one {n k : ℕ} (hn : 3 ≤ n) :
    curvature n k 2 ≤ curvature n k 1 := by
  unfold curvature
  exact sigma_const_mono
    (eigenvalue_pos n (show (0 : ℝ) < 2 by norm_num)).le
    (eigenvalue_two_le_one hn)

private lemma sphere_nonempty (n : ℕ) :
    Nonempty (Sphere n) := by
  let i : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let x : Ambient n := EuclideanSpace.single i (1 : ℝ)
  have hx : ‖x‖ = 1 := by
    simp [x]
  exact ⟨⟨x, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hx⟩⟩

private lemma incompatible_constants {a b I : ℝ}
    (ha : 0 < a) (hba : b ≤ a)
    (h₁ : 1 = I * a) (h₂ : 2 = I * b) :
    False := by
  have hI : 0 < I := by
    by_contra h
    have hnonpos : I * a ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) ha.le
    linarith
  have hle : I * b ≤ I * a :=
    mul_le_mul_of_nonneg_left hba hI.le
  linarith

end OMA.S_mo_445349_Proof

open OMA.S_mo_445349_Proof

theorem OMA.solution : type_of% @OMA.S_mo_445349.main := by
  intro n k hn _hk hkn μ
  rintro ⟨G, hG⟩
  obtain ⟨x⟩ := sphere_nonempty n
  have hs₁ :
      Solves k (fun _ : Sphere n => curvature n k 1)
        (fun _ : Sphere n => 1) :=
    constant_solves hkn zero_lt_one
  have hs₂ :
      Solves k (fun _ : Sphere n => curvature n k 2)
        (fun _ : Sphere n => 2) :=
    constant_solves hkn (by norm_num)
  have h₁ :
      (1 : ℝ) = ∫ y, G x y * curvature n k 1 ∂μ :=
    (hG _ _ hs₁ x).2
  have h₂ :
      (2 : ℝ) = ∫ y, G x y * curvature n k 2 ∂μ :=
    (hG _ _ hs₂ x).2
  rw [integral_mul_const] at h₁ h₂
  exact incompatible_constants
    (curvature_pos hkn zero_lt_one)
    (curvature_two_le_one hn) h₁ h₂
