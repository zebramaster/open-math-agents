import Mathlib

/-!
# The rational-point heuristic in the original BSD product
Source: https://math.stackexchange.com/questions/5131524 (Fanxin Wu)
Credit: @zebramaster

This formalizes the final mathematical question about the gap in the heuristic.
For a fixed short Weierstrass equation, points with integral coordinates at p
reduce into the set already counted. We count the point at infinity separately.
The counting facts work even for singular cubics. No rank formula is assumed.
-/

namespace OMA.S_mse_5131524
open Filter
noncomputable section

abbrev Pr := {n : ℕ // n.Prime}
local instance (p : Pr) : Fact p.val.Prime := ⟨p.property⟩
abbrev F (p : Pr) := ZMod p.val

def large : Filter Pr := comap Subtype.val atTop

def curve (a b : ℚ) : Set (ℚ × ℚ) :=
  {P | P.2^2 = P.1^3 + a*P.1 + b}

def integralAt (p : Pr) (x : ℚ) : Prop := (x.den : F p) ≠ 0

def chart (p : Pr) (P : ℚ × ℚ) : Prop := integralAt p P.1 ∧ integralAt p P.2

/-- Coordinate casts are used for affine reduction only on the integral chart. -/
def red (p : Pr) (P : ℚ × ℚ) : F p × F p := (P.1, P.2)

def affine (a b : ℚ) (p : Pr) : Finset (F p × F p) :=
  Finset.univ.filter fun P => P.2^2 = P.1^3 + (a : F p)*P.1 + (b : F p)

def count (a b : ℚ) (p : Pr) := (affine a b p).card + 1

open Classical in
def marked (S : Finset (ℚ × ℚ)) (p : Pr) :=
  (S.filter (chart p)).image (red p)

/-- Count after explicitly including all marked reductions. -/
def recount (a b : ℚ) (S : Finset (ℚ × ℚ)) (p : Pr) :=
  (affine a b p ∪ marked S p).card + 1

def partialProduct (N : Pr → ℕ) (T : Finset Pr) : ℝ :=
  ∏ p ∈ T, (N p : ℝ) / p.val

open Classical in
/-- Any fixed finite list of distinct rational points eventually accounts for
exactly that many *existing* terms. If the rational locus is infinite there is
no uniform prime separating it. Marking points changes no local count or
partial product, whereas the proposed +1 operation strictly increases it. -/
theorem main : ∀ (a b : ℚ) (S : Finset (ℚ × ℚ)) (hS : (S : Set (ℚ × ℚ)) ⊆ curve a b),
    (∀ᶠ p in large, marked S p ⊆ affine a b p ∧
      (marked S p).card = S.card ∧
      count a b p = (affine a b p \ marked S p).card + 1 + S.card) ∧
    ((curve a b).Infinite → ∀ p : Pr, ∃ P ∈ curve a b, ∃ Q ∈ curve a b,
      P ≠ Q ∧ (if chart p P then some (red p P) else none) =
               (if chart p Q then some (red p Q) else none)) ∧
    (∀ T : Finset Pr, T.Nonempty → (∀ p ∈ T, integralAt p a ∧ integralAt p b) →
      partialProduct (recount a b S) T = partialProduct (count a b) T ∧
      partialProduct (count a b) T < partialProduct (fun p => count a b p + 1) T) := by
  sorry

end
end OMA.S_mse_5131524
