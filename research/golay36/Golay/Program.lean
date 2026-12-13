-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Bound
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Golay

/-- All one-wire complex matrices are allowed, including arbitrary unitaries. -/
inductive Gate where
  | one (i : Wire) (u : OneQ)
  | cx (i j : Wire) (ne : i ≠ j)

def run : List Gate → State → State
  | [], ψ => ψ
  | .one i u :: rest, ψ => run rest (localGate u i ψ)
  | .cx i j _ :: rest, ψ => run rest (cnot i j ψ)

def cnots : List Gate → ℕ
  | [] => 0
  | .one _ _ :: rest => cnots rest
  | .cx _ _ _ :: rest => cnots rest + 1

theorem built_run (gates : List Gate) {ψ : State} {m : ℕ} (h : Built ψ m) :
    Built (run gates ψ) (m + cnots gates) := by
  induction gates generalizing ψ m with
  | nil => exact h
  | cons g gs ih =>
    cases g with
    | one i u => exact ih (.localOp i u h)
    | cx i j ne =>
      have hh := ih (.control i j ne h)
      rw [show m + 1 + cnots gs = m + (cnots gs + 1) by omega] at hh
      exact hh

def zeroState (x : Bits) : ℂ := if x = 0 then 1 else 0

theorem built_zero : Built zeroState 0 := by
  have h : zeroState = input (fun _ b => if b = 0 then 1 else 0) := by
    funext x
    by_cases hx : x = 0
    · simp [zeroState, input, hx]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      simp only [zeroState, if_neg hx, input]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  rw [h]
  exact .start _

/-- Any sequence preparing logical zero up to global phase from the all-zero basis
state on 23 wires needs at least 36 CNOTs. There is no depth restriction. -/
theorem logical_zero_lower_bound (gates : List Gate) (phase : ℂ)
    (unit : phase * star phase = 1)
    (out : ∀ x, run gates zeroState x =
      if generator.mulVec x = 0 then phase / (Real.sqrt 2048 : ℂ) else 0) :
    36 ≤ cnots gates := by
  have hp : phase ≠ 0 := by
    intro h
    simp [h] at unit
  have hs : Real.sqrt 2048 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have nz := div_ne_zero hp (Complex.ofReal_ne_zero.mpr hs)
  have eq : run gates zeroState = target (phase / (Real.sqrt 2048 : ℂ)) := funext out
  have h := built_run gates built_zero
  rw [eq, zero_add] at h
  exact golay_lower_bound nz h

end Golay
