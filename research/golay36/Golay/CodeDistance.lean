-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Fin
import Golay.CodeCheck

noncomputable section
namespace Golay
open Matrix Module

abbrev Binary := ZMod 2
abbrev Message := Fin 12 → Binary

/-- Row j is the coefficient vector of x^j (1+x²+x⁴+x⁵+x⁶+x¹⁰+x¹¹). -/
def generator : Matrix (Fin 12) Wire Binary :=
  Matrix.of fun j i =>
    if i.val = j.val ∨ i.val = j.val+2 ∨ i.val = j.val+4 ∨ i.val = j.val+5 ∨
       i.val = j.val+6 ∨ i.val = j.val+10 ∨ i.val = j.val+11 then 1 else 0

/-- Logical zero with a common amplitude on the simultaneous parity checks. -/
def target (a : ℂ) (x : Bits) : ℂ :=
  if generator.mulVec x = 0 then a else 0

def sites (x : Bits) : Finset Wire := Finset.univ.filter (fun i => x i ≠ 0)

@[simp] theorem mem_sites {x : Bits} {i : Wire} : i ∈ sites x ↔ x i ≠ 0 := by
  simp [sites]

private def asBit (b : Bool) : Binary := if b then 1 else 0

private theorem asBit_xor : ∀ b c, asBit (b ^^ c) = asBit b + asBit c := by decide

private theorem asBit_inj : Function.Injective asBit := by
  intro b c
  cases b <;> cases c <;> decide

private def decode (x : Fin 4096) : Message := fun i => asBit (x.val.testBit i.val)

private theorem decode_onto : Function.Surjective decode := by
  suffices Function.Bijective decode from this.2
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 12
    · exact asBit_inj (congrFun h ⟨i, hi⟩)
    · have hp : 4096 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by decide) (show 12 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hp), Nat.testBit_lt_two_pow (y.isLt.trans_le hp)]
  · simp [Message, Binary, ZMod.card]

private theorem packed_coord (k x i : ℕ) :
    asBit ((packed k x).testBit i) =
    ∑ j : Fin k, asBit ((3189 * 2^j.val).testBit i) * asBit (x.testBit j.val) := by
  induction k with
  | zero => simp [packed, asBit]
  | succ k ih =>
    rw [packed, Nat.testBit_xor, asBit_xor, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_right_inj]
    cases hx : x.testBit k <;> simp [asBit]

private theorem packed_g : ∀ (i : Wire) (j : Fin 12),
    generator j i = asBit ((3189 * 2^j.val).testBit i.val) := by
  decide +kernel

private theorem packed_eq (x : Fin 4096) (i : Wire) :
    (generatorᵀ.mulVecLin (decode x)) i = asBit ((packed 12 x.val).testBit i.val) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, transpose_apply,
    packed_coord, packed_g, decode]

private theorem pop_eq (k x : ℕ) :
    pop k x = ∑ i : Fin k, if asBit (x.testBit i.val) ≠ 0 then 1 else 0 := by
  induction k with
  | zero => simp [pop]
  | succ k ih =>
    rw [pop, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_right_inj]
    exact (show ∀ b : Bool, b.toNat = if asBit b ≠ 0 then 1 else 0 by decide) _

theorem distance_C (u : Message) (hu : u ≠ 0) :
    7 ≤ (sites (generatorᵀ.mulVecLin u)).card := by
  obtain ⟨x, rfl⟩ := decode_onto u
  rcases checkPacked x with hx | hx
  · exact (hu (by ext i; simp [decode, hx, asBit])).elim
  · rw [pop_eq] at hx
    simpa only [sites, Finset.card_filter, packed_eq] using hx

theorem generator_injective : Function.Injective generatorᵀ.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  by_contra hn
  have := distance_C u hn
  rw [hu] at this
  simp [sites] at this

theorem rank_generator : generator.rank = 12 := by
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj generator_injective,
    Module.finrank_pi, Fintype.card_fin]

private theorem gram_entries : ∀ i j, (generator * generatorᵀ) i j = 1 := by
  decide +kernel

private theorem gram_bound : (generator * generatorᵀ).rank ≤ 1 := by
  have eq : generator * generatorᵀ = Matrix.vecMulVec (1 : Message) (1 : Message) := by
    ext i j
    rw [gram_entries]
    simp
  rw [eq]
  exact Matrix.rank_vecMulVec_le _ _

/-- The 11-dimensional dual lies in the original code because the Gram
matrix of the 12 independent shifts has rank at most one. -/
theorem dual_subset : LinearMap.ker generator.mulVecLin ≤
    LinearMap.range generatorᵀ.mulVecLin := by
  let P := LinearMap.ker (generator * generatorᵀ).mulVecLin
  have incl : P.map generatorᵀ.mulVecLin ≤ LinearMap.ker generator.mulVecLin := by
    unfold P
    rw [Matrix.mulVecLin_mul, LinearMap.ker_comp]
    exact Submodule.map_comap_le _ _
  have h1 := generator.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (generator * generatorᵀ).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, rank_generator, Module.finrank_pi, Fintype.card_fin] at h1
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at h2
  have eq : P.map generatorᵀ.mulVecLin = LinearMap.ker generator.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le incl ?_
    rw [← (Submodule.equivMapOfInjective _ generator_injective P).finrank_eq]
    change _ ≤ finrank Binary (LinearMap.ker (generator * generatorᵀ).mulVecLin)
    have := gram_bound
    omega
  rw [← eq]
  rintro x ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

private theorem weight_dot (x : Bits) : ((sites x).card : Binary) = x ⬝ᵥ x := by
  simp only [sites, ← Finset.sum_boole, dotProduct]
  exact Finset.sum_congr rfl fun i _ =>
    (show ∀ a : Binary, (if a ≠ 0 then (1 : Binary) else 0) = a*a by decide) (x i)

theorem distance_D (x : Bits) (hx : x ≠ 0) (hd : generator *ᵥ x = 0) :
    8 ≤ (sites x).card := by
  obtain ⟨u, hu⟩ := dual_subset (show x ∈ LinearMap.ker generator.mulVecLin from hd)
  have hn : u ≠ 0 := by
    rintro rfl
    exact hx (hu.symm.trans (map_zero _))
  have lower := distance_C u hn
  rw [hu] at lower
  have heven : ((sites x).card : Binary) = 0 := by
    rw [weight_dot]
    conv => lhs; arg 1; rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec, hd, dotProduct_zero]
  have hne : (sites x).card ≠ 7 := by
    intro h
    rw [h] at heven
    exact (by decide : (↑(7 : ℕ) : Binary) ≠ 0) heven
  omega

end Golay
