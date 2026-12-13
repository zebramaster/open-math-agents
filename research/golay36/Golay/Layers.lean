-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Program

noncomputable section
namespace Golay

/-- The elementary one-qubit Clifford generators in the computational basis. -/
inductive CliffordStep where
  | H (i : Wire)
  | S (i : Wire)

def CliffordStep.gate : CliffordStep → Gate
  | .H i => .one i fun x y =>
      (if x = 1 ∧ y = 1 then -1 else 1) / (Real.sqrt 2 : ℂ)
  | .S i => .one i fun x y =>
      if x = y then (if x = 0 then 1 else Complex.I) else 0

structure Pair where
  control : Wire
  target : Wire
  distinct : control ≠ target

def Pair.gate (p : Pair) : Gate := .cx p.control p.target p.distinct

/-- A list of local steps followed by a layer of pairwise disjoint CNOTs. -/
structure Layer where
  prior : List CliffordStep
  pairs : List Pair
  disjoint : (pairs.flatMap fun p => [p.control, p.target]).Nodup

def Layer.gates (l : Layer) : List Gate := l.prior.map CliffordStep.gate ++ l.pairs.map Pair.gate

structure Circuit where
  layers : List Layer
  finalSteps : List CliffordStep

def Circuit.gates (c : Circuit) : List Gate :=
  c.layers.flatMap Layer.gates ++ c.finalSteps.map CliffordStep.gate

def Circuit.size (c : Circuit) : ℕ := (c.layers.map fun l => l.pairs.length).sum

@[simp] theorem cnots_append (a b : List Gate) : cnots (a ++ b) = cnots a + cnots b := by
  induction a with
  | nil => simp [cnots]
  | cons g a ih => cases g <;> simp [cnots, ih, Nat.add_right_comm]

@[simp] theorem cnots_local (s : List CliffordStep) : cnots (s.map CliffordStep.gate) = 0 := by
  induction s with
  | nil => rfl
  | cons g s ih => cases g <;> simp [CliffordStep.gate, cnots, ih]

@[simp] theorem cnots_pairs (ps : List Pair) : cnots (ps.map Pair.gate) = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Pair.gate, cnots, ih]

theorem Circuit.count (c : Circuit) : cnots c.gates = c.size := by
  simp only [Circuit.gates, Circuit.size, cnots_append, cnots_local, Nat.add_zero]
  induction c.layers with
  | nil => rfl
  | cons l ls ih => simp [Layer.gates, ih]

/-- Specialization to disjoint CNOT layers interleaved with H and S lists.
The proof works for every layer count, in particular for at most five. -/
theorem layered_lower_bound (c : Circuit) (phase : ℂ) (unit : phase * star phase = 1)
    (out : ∀ x, run c.gates zeroState x =
      if generator.mulVec x = 0 then phase / (Real.sqrt 2048 : ℂ) else 0) :
    36 ≤ c.size := by
  rw [← c.count]
  exact logical_zero_lower_bound c.gates phase unit out

end Golay
