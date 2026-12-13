import Mathlib

/-!
# Is the proposed derivation of the second law valid?
Source: https://math.stackexchange.com/questions/3477463 (More Anonymous)
Credit: @zebramaster

We answer the correctness question by testing the necessary limit inference
immediately before l'Hôpital's rule. Work in the (time, x) plane with the two
transverse components zero, c = 1 and both rest masses 1. Incoming and outgoing
branches are extended separately as straight lines through the event at 0.
Only the incoming half before 0 and the outgoing half after 0 are physical.
No differentiability of a joined worldline across the impact is presumed.
-/

namespace OMA.S_mse_3477463

open Filter Topology
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Branch := ℝ → Plane

/-- Proper-time derivative of position, with unit mass. -/
def mom (X : Branch) : Branch := deriv X

def free (X : Branch) : Prop :=
  ∀ s, DifferentiableAt ℝ X s ∧ 0 < (mom X s).1 ∧
    (mom X s).1 ^ 2 - (mom X s).2 ^ 2 = 1 ∧ HasDerivAt (mom X) 0 s

/-- The four branches have a common event, a unique encounter on each
side, conserved total momentum and a genuine exchange of distinct momenta. -/
def collision (A B C D : Branch) : Prop :=
  free A ∧ free B ∧ free C ∧ free D ∧
  A 0 = B 0 ∧ A 0 = C 0 ∧ B 0 = D 0 ∧
  (∀ s t, A s = B t ↔ s = 0 ∧ t = 0) ∧
  (∀ s t, C s = D t ↔ s = 0 ∧ t = 0) ∧
  (∀ s, mom A s + mom B s = mom C s + mom D s) ∧
  mom A 0 ≠ mom C 0 ∧ mom A = mom D ∧ mom B = mom C

/-- Match proper times by equality of coordinate time. The chain-rule
quotient is written as multiplication by the reciprocal of the denominator.
We require the denominator to be nonzero everywhere. -/
def test (A B J : Branch) (σ : ℝ → ℝ) : Prop :=
  σ 0 = 0 ∧ (∀ s t, (A s).1 = (J t).1 ↔ σ s = t) ∧
  (∀ s, DifferentiableAt ℝ σ s ∧ 0 < deriv σ s ∧ (deriv σ s)⁻¹ ≠ 0 ∧
    deriv (mom A) s + deriv (mom B) s = deriv (mom J ∘ σ) s ∧
    deriv (mom J ∘ σ) s = ((deriv σ s)⁻¹)⁻¹ • deriv (mom J) (σ s)) ∧
  Tendsto (fun s => deriv (mom J) (σ s)) (𝓝[>] 0) (𝓝 0) ∧
  (∃ q : Plane, Tendsto (deriv (mom J ∘ σ)) (𝓝[>] 0) (𝓝 q))

/-- The attempt fails even with a finite chain-rule quotient on both
branches. For every positive spatial momentum the inverse clock rate can
remain exactly one while the numerator tends to zero. -/
theorem main : ∀ p : ℝ, 0 < p →
    ∃ (A B C D : Branch) (σ : ℝ → ℝ),
      collision A B C D ∧ (mom A 0).2 = p ∧ (mom B 0).2 = -p ∧
      test A B D σ ∧ test B A C σ ∧
      (∀ s, (deriv σ s)⁻¹ = 1) ∧
      ¬ Tendsto (fun s => (deriv σ s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  sorry

end
end OMA.S_mse_3477463
