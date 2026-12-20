import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Geodesic regression in tangent coordinates

Source: https://mathoverflow.net/questions/200298
Credit: @zebramaster (formalization)
Question by AB_IM (MathOverflow), based on P. Thomas Fletcher, Geodesic Regression on
Riemannian Manifolds, Section 3.1, equation (4) and page 79.
https://www-sop.inria.fr/asclepios/events/MFCA11/Proceedings/MFCA11_3_1

The question asks for a derivation of the two displayed gradients and for a
way to incorporate constraints. Fletcher's energy (4) includes the factor 1/2.

Use orthonormal tangent coordinates, separately at each fitted point. The
base and velocity parameters use the horizontal (parallel transport) and
vertical splitting of the tangent bundle. The two blocks A i and B i are
the differential of Exp at (p, x i • v), before differentiating x i • v.

Write z for the fitted point in its chart. Locally decode i (z + h) is the
exponential at the fitted point applied to h. The hypotheses below are the
metric facts needed from this chart: radial distances are bounded by path
length, and r i points along a minimizing geodesic to y i with length equal
to its distance. Assume differentiability of squared distance at the fitted
point, as holds off the cut locus. No formula for its derivative is assumed.

Each expMap i represents the same exponential map in the output chart
chosen for observation i. For instance, on the real line we can use
decode i = id, expMap i (q,u) = q + u, and r i = y i - (p + x i * v).
Both differential blocks are then the identity.

The theorem first derives the single-observation gradient and then both
regression gradients. It includes arbitrary differentiable parameterizations
(a,b), a feasible descent criterion and first-order necessary conditions,
including one-sided conditions for additional set constraints.
-/

namespace OMA.S_mo_200298

open Filter Topology

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Y : Type} [MetricSpace Y] {n : ℕ}

def energy (x : Fin n → ℝ) (y : Fin n → Y) (decode : Fin n → E → Y)
    (expMap : Fin n → E × E → E) (p v : E) : ℝ :=
  ∑ i, dist (decode i (expMap i (p, x i • v))) (y i) ^ 2 / 2

def gp (A : Fin n → E →L[ℝ] E) (r : Fin n → E) : E :=
  -∑ i, (A i).adjoint (r i)

def gv (x : Fin n → ℝ) (B : Fin n → E →L[ℝ] E) (r : Fin n → E) : E :=
  -∑ i, x i • (B i).adjoint (r i)

def radialData (c : E → Y) (z r : E) (y : Y) : Prop :=
  DifferentiableAt ℝ (fun u => dist (c u) y ^ 2 / 2) z ∧
  ‖r‖ = dist (c z) y ∧
  (∀ h : E, ∀ᶠ t : ℝ in 𝓝[>] 0, dist (c (z + t • h)) (c z) ≤ t * ‖h‖) ∧
  (∀ᶠ t : ℝ in 𝓝[>] 0, dist (c (z + t • r)) y = (1 - t) * dist (c z) y)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (Y : Type) [MetricSpace Y] (n : ℕ) (x : Fin n → ℝ) (y : Fin n → Y)
      (decode : Fin n → E → Y) (expMap : Fin n → E × E → E)
      (p v : E) (A B : Fin n → E →L[ℝ] E) (r : Fin n → E),
    (∀ i, HasFDerivAt (expMap i) ((A i).coprod (B i)) (p, x i • v)) →
    (∀ i, radialData (decode i) (expMap i (p, x i • v)) (r i) (y i)) →
    (∀ i, HasGradientAt (fun z => dist (decode i z) (y i) ^ 2 / 2)
      (-r i) (expMap i (p, x i • v))) ∧
    HasGradientAt (fun q => energy x y decode expMap q v) (gp A r) p ∧
    HasGradientAt (fun u => energy x y decode expMap p u) (gv x B r) v ∧
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
       (a b : W → E) (w : W) (U V : W →L[ℝ] E),
    a w = p → b w = v → HasFDerivAt a U w → HasFDerivAt b V w →
    let F := fun s => energy x y decode expMap (a s) (b s)
    let G := U.adjoint (gp A r) + V.adjoint (gv x B r)
    HasGradientAt F G w ∧
    (IsLocalMin F w → G = 0) ∧
    (∀ S : Set W, w ∈ S → IsLocalMinOn F S w →
      ∀ d ∈ posTangentConeAt S w, 0 ≤ inner ℝ G d ∧
        (-d ∈ posTangentConeAt S w → inner ℝ G d = 0)) ∧
    (∀ (S : Set W) (d : W), (∀ᶠ t : ℝ in 𝓝[>] 0, w + t • d ∈ S) →
      inner ℝ G d < 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, w + t • d ∈ S ∧ F (w + t • d) < F w) := by
  sorry

end

end OMA.S_mo_200298
