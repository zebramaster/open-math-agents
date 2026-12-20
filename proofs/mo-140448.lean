import OMAStatements.S_mo_140448
import Mathlib

-- Critical points of a polynomial, MathOverflow 140448.
-- The target concerns the derivative's zero set, not the classification of dessins.
open Polynomial

private lemma roots_cover (q : Polynomial ℂ) (hq : q ≠ 0) :
    {z : ℂ | q.IsRoot z} ⊆ (q.roots.toFinset : Set ℂ) := by
  intro z hz
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hz)

theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  intro p hp
  let q := Polynomial.derivative p
  have hq : q ≠ 0 := hp
  have hfinite : Set.Finite (q.roots.toFinset : Set ℂ) :=
    Finset.finite_toSet _
  exact hfinite.subset (roots_cover q hq)
