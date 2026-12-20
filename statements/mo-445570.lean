import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Positivity
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Group.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Functional CLT rates for martingale triangular arrays

Source: https://mathoverflow.net/questions/445570
Question by Aurelien. Credit: @zebramaster (Lean formalization and proof)

The question asks how rates in a functional invariance principle can
be obtained for triangular arrays. We give a finite-row estimate, uniform
over arbitrary rows and deterministic meshes, for the weak error on
continuous paths tested by bounded smooth Lipschitz functionals. These
can depend on the whole path. This is a smooth test metric result.
For earlier quantitative results in the Prokhorov metric see E. Haeusler
(1984), https://doi.org/10.1007/BF00531837. The replacement method is
related to S. Chatterjee (2006), https://arxiv.org/abs/math/0508519.

Use a joint space with the row and a fresh Brownian motion. Test the
first two conditional moments against bounded continuous functions of
the earlier row increments and the later Brownian increments. For a
martingale difference row independent of W, the usual conditional
moment identities with predictable variance V imply these hypotheses.

The first bound needs just second moments of the increments. It uses
the smaller of a cubic remainder and a linear plus quadratic bound.
The second bound uses the reflection symmetry of Brownian bridges to
improve the interpolation cost from L times E[R] to C₂ times E[R²].
Here R bounds the largest path oscillation on a single mesh interval.
On a uniform mesh, the expected fourth power of this maximum is at most
the sum of the n fourth moments, each of order n^(-2) by Brownian scaling.
The last conclusion spells out the resulting n^(-1/2) rate under explicit
moment bounds. Neither identical distributions nor nesting of rows are
required.
-/

open MeasureTheory Finset ProbabilityTheory
noncomputable section
namespace OMA.S_mo_445570

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Path := C(Time, ℝ)
def step (t : ℕ → Time) (i : ℕ) : ℝ := (t (i+1) : ℝ) - (t i : ℝ)
def ramp (t : ℕ → Time) (i : ℕ) : Path :=
  ⟨fun s => max 0 (min 1 (((s : ℝ) - (t i : ℝ)) / step t i)), by fun_prop⟩

/-- Polygonal path of cumulative sums, parameterized by a deterministic mesh. -/
def polygon (n : ℕ) (t : ℕ → Time) (z : ℕ → ℝ) : Path :=
  ∑ i ∈ range n, z i • ramp t i

variable {Ω : Type*} [MeasurableSpace Ω]

def Y (t : ℕ → Time) (W : Ω → Path) (i : ℕ) (ω : Ω) : ℝ :=
  W ω (t (i+1)) - W ω (t i)

/-- Coordinates of the row before i and of the comparison row after i. -/
def others (n i : ℕ) (X Z : ℕ → Ω → ℝ) (ω : Ω) (j : ℕ) : ℝ :=
  if j < i then X j ω else if i < j ∧ j < n then Z j ω else 0

/-- Conditional mean zero and conditional second moment V, in weak form. -/
def Moments (μ : Measure Ω) (D : Ω → ℕ → ℝ) (U V : Ω → ℝ) : Prop :=
  Integrable U μ ∧ Integrable (fun ω => U ω ^ 2) μ ∧
  ∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∃ c, ∀ x, |f x| ≤ c) →
    (∫ ω, f (D ω) * U ω ∂μ) = 0 ∧
    (∫ ω, f (D ω) * U ω ^ 2 ∂μ) = ∫ ω, f (D ω) * V ω ∂μ

/-- The linear and quadratic Taylor coefficients need only be controlled
in directions of norm at most one. The quadratic coefficient includes 1/2. -/
structure SmoothTest (h : Path → ℝ) (L C₂ C₃ : ℝ) : Prop where
  cont : Continuous h
  bounded : ∃ c, ∀ w, |h w| ≤ c
  nonneg : 0 ≤ L
  nonneg₂ : 0 ≤ C₂
  nonneg₃ : 0 ≤ C₃
  lip : ∀ u v, |h u - h v| ≤ L * ‖u - v‖
  taylor : ∀ r : Path, ‖r‖ ≤ 1 →
    ∃ a b : Path → ℝ, Continuous a ∧ Continuous b ∧
      (∀ w, |a w| ≤ L) ∧ (∀ w, |b w| ≤ C₂) ∧
      ∀ w : Path, ∀ s : ℝ,
        |h (w + s • r) - h w - a w * s - b w * s ^ 2| ≤ C₃ * |s| ^ 3

/-- Assumptions on one row of arbitrary length and its comparison process.
The Brownian conditions make the reference law explicit even though the
comparison itself uses only the displayed moments and oscillations. -/
structure Row (μ : Measure Ω) (n : ℕ) (t : ℕ → Time)
    (X V : ℕ → Ω → ℝ) (W : Ω → Path) (R : Ω → ℝ) : Prop where
  start : (t 0 : ℝ) = 0
  finish : (t n : ℝ) = 1
  inc : ∀ i < n, t i < t (i+1)
  sample : StronglyMeasurable W
  zero : ∀ᵐ ω ∂μ, W ω (t 0) = 0
  independent : HasIndepIncrements (fun s ω => W ω s) μ
  normal : ∀ s u : Time, s ≤ u →
    HasLaw (fun ω => W ω u - W ω s) (gaussianReal 0 ((u : ℝ) - (s : ℝ)).toNNReal) μ
  xmeas : ∀ i < n, Measurable (X i)
  ymeas : ∀ i < n, Measurable (Y t W i)
  vint : ∀ i < n, Integrable (V i) μ
  xmom : ∀ i < n, Moments μ (others n i X (Y t W)) (X i) (V i)
  ymom : ∀ i < n, Moments μ (others n i X (Y t W)) (Y t W i) (fun _ => step t i)
  rint : Integrable R μ
  osc : ∀ᵐ ω ∂μ, 0 ≤ R ω ∧ ∀ i < n, ∀ s u : Time,
    s ∈ Set.Icc (t i) (t (i+1)) → u ∈ Set.Icc (t i) (t (i+1)) →
    |W ω s - W ω u| ≤ R ω

/-- A truncated remainder requiring only the second moment. -/
def d (L C₂ C₃ z : ℝ) : ℝ :=
  min (C₃ * |z| ^ 3) (2 * L * |z| + C₂ * z ^ 2)


/-- The comparison process reflected in the polygon through its mesh values
has its original law. This is an additional input for the improved bound. -/
def BridgeSymmetry (μ : Measure Ω) (n : ℕ) (t : ℕ → Time) (W : Ω → Path) : Prop :=
  letI : MeasurableSpace Path := borel Path
  IdentDistrib (fun ω =>
    let p := polygon n t (fun i => Y t W i ω)
    p - (W ω - p)) W μ μ

/-- Truncated replacement, bridge improvement, and an explicit inverse square
root rate. The extra moment assumptions for the last conclusion are uniform
per-step bounds on the variance error and the absolute third moments. -/
theorem main :
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (t : ℕ → Time)
    (X V : ℕ → Ω → ℝ) (W : Ω → Path) (R : Ω → ℝ),
    Row μ n t X V W R →
    ∀ (h : Path → ℝ) (L C₂ C₃ : ℝ), SmoothTest h L C₂ C₃ →
    let gap := |(∫ ω, h (polygon n t (fun i => X i ω)) ∂μ) - ∫ ω, h (W ω) ∂μ|
    let err := ∑ i ∈ range n, (C₂ * (∫ ω, |V i ω - step t i| ∂μ) +
      ((∫ ω, d L C₂ C₃ (X i ω) ∂μ) + ∫ ω, d L C₂ C₃ (Y t W i ω) ∂μ))
    gap ≤ err + L * (∫ ω, R ω ∂μ) ∧
    (BridgeSymmetry μ n t W → Integrable (fun ω => R ω ^ 2) μ →
      gap ≤ err + C₂ * (∫ ω, R ω ^ 2 ∂μ) ∧
      ∀ A B K : ℝ, 0 ≤ K → Integrable (fun ω => R ω ^ 4) μ →
        (n : ℝ) * (∫ ω, R ω ^ 4 ∂μ) ≤ K ^ 2 →
        (∀ i < n,
          Integrable (fun ω => |X i ω| ^ 3) μ ∧
          Integrable (fun ω => |Y t W i ω| ^ 3) μ ∧
          (n : ℝ) * Real.sqrt n * (∫ ω, |V i ω - step t i| ∂μ) ≤ A ∧
          (n : ℝ) * Real.sqrt n *
            ((∫ ω, |X i ω| ^ 3 ∂μ) + ∫ ω, |Y t W i ω| ^ 3 ∂μ) ≤ B) →
        gap ≤ (C₂ * (A + K) + C₃ * B) / Real.sqrt n) := by
  sorry

end OMA.S_mo_445570
