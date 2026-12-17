import Mathlib

/-!
# Panel structure on epi F**
Source: https://math.stackexchange.com/questions/89895/panel-structure-on-epi-f (Nick Alger)
Credit: @zebramaster

A sufficient-conditions reading of the question. A panel is an exposed closed
convex hull of uniformly separated, affinely independent points. We ask for
a partition of the lower graph, with the full epigraph obtained by upward rays.
We make no assertion of genericity.
-/

namespace OMA.S_mse_89895

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def vertices (v : ℕ → E) : Prop :=
  AffineIndependent ℝ v ∧ ∃ d : ℝ, 0 < d ∧ ∀ i j, i ≠ j → d ≤ dist (v i) (v j)

def baseHull (v : ℕ → E) := closure (convexHull ℝ (range v))

def epi (D : Set E) (f : E → ℝ → ℝ) : Set (E × ℝ × ℝ) :=
  {z | z.1 ∈ D ∧ f z.1 z.2.1 ≤ z.2.2}

/-- Epigraph of the supremum of continuous affine minorants, taking f = +∞ off D × ℝ.
Every continuous linear form on E × ℝ splits into its two coordinate restrictions. -/
def biEpi (D : Set E) (f : E → ℝ → ℝ) : Set (E × ℝ × ℝ) :=
  {z | ∀ (L : E →L[ℝ] ℝ) (m b : ℝ),
    (∀ x ∈ D, ∀ t, L x + m*t + b ≤ f x t) → L z.1 + m*z.2.1 + b ≤ z.2.2}

def panels (v : ℕ → E) (φ : ℝ → ℝ) (a : ℝ) :=
  baseHull (fun i => (v i, a, φ a))

/-- A profile with a strict supporting line at each parameter, e.g. t ↦ t².
The data may be arbitrary above this profile away from the vertices. -/
theorem main : ∀ (v : ℕ → E) (D : Set E) (f : E → ℝ → ℝ) (φ m : ℝ → ℝ)
    (hv : vertices v) (hd : range v ⊆ D) (hk : D ⊆ baseHull v)
    (hs : ∀ a t, t ≠ a → φ a + m a * (t-a) < φ t)
    (hf : ∀ x ∈ D, ∀ t, φ t ≤ f x t) (he : ∀ i t, f (v i) t = φ t),
    biEpi D f = closure (convexHull ℝ (epi D f)) ∧
    (∀ z, z ∈ biEpi D f ↔ z.1 ∈ baseHull v ∧ φ z.2.1 ≤ z.2.2) ∧
    (∀ a, vertices (fun i => (v i, a, φ a)) ∧
      {z | z ∈ biEpi D f ∧ z.2.2 = φ a + m a * (z.2.1-a)} = panels v φ a) ∧
    (∀ z ∈ biEpi D f, ∃! a, (z.1, z.2.1, φ z.2.1) ∈ panels v φ a) := by
  sorry

end OMA.S_mse_89895
