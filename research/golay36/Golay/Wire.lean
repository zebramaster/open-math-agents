-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Attach

namespace Golay.TN

variable {ψ : State} {V : Finset ℕ} {i j : Wire} {a b : List ℕ} {R : Graph} {x y : ℕ}

lemma cord_count (x v : ℕ) (a : List ℕ) (ha : a.length ≤ 1) :
    (cord x a).count v = a.count v + (if x = v then a.length else 0) := by
  cases a with
  | nil => simp [cord]
  | cons u t =>
    have h : t = [] := by simpa using ha
    subst t
    simp [cord, List.count_cons]

lemma after_deg (i j : Wire) (ha : a.length ≤ 1) (hb : b.length ≤ 1) (x y v : ℕ) (R : Graph) :
    deg (after i j a b x y R) v = deg (before i j a b R) v +
      (if x = v then 2 + a.length else 0) + (if y = v then 2 + b.length else 0) := by
  simp only [after,before,deg_cons,cord_count _ _ _ ha,cord_count _ _ _ hb,
    List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

theorem fresh_zero (old : Valid ψ V (before i j a b R)) (hx : x ∉ V) :
    deg (before i j a b R) x = 0 := by
  exact List.count_eq_zero.mpr (fun h => hx (old.ends _ h))

theorem after_fee (old : Valid ψ V (before i j a b R)) (hx : x ∉ V)
    (hy : y ∉ V) (hxy : x ≠ y) (ha : a.length ≤ 1) (hb : b.length ≤ 1) :
    fee (insert x (insert y V)) (after i j a b x y R) = fee V (before i j a b R) + 2 := by
  have simpOld : (∑ u ∈ V, (deg (after i j a b x y R) u - 2)) =
      ∑ u ∈ V, (deg (before i j a b R) u - 2) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have h1 : x ≠ u := by rintro rfl; contradiction
    have h2 : y ≠ u := by rintro rfl; contradiction
    rw [after_deg _ _ ha hb]; simp [h1,h2]
  unfold fee
  rw [Finset.sum_insert (by simp [hx,hxy]),Finset.sum_insert hy,simpOld,
    after_deg _ _ ha hb,after_deg _ _ ha hb,fresh_zero old hx,fresh_zero old hy]
  simp only [if_true, if_neg hxy, if_neg (Ne.symm hxy)]
  have m1 : mass (before i j a b R) = a.length + (b.length + mass R) := by simp [before]
  have m2 : mass (after i j a b x y R) = 1 + (1 + mass R) := by simp [after]
  rw [m1,m2]
  omega

theorem after_valid (old : Valid ψ V (before i j a b R)) (hx : x ∉ V)
    (hy : y ∉ V) (hxy : x ≠ y) (ha : a.length ≤ 1) (hb : b.length ≤ 1)
    (sound : ∀ c s n, Run (after i j a b x y R) c s n → HasCut (cnot i j ψ) s n) :
    Valid (cnot i j ψ) (insert x (insert y V)) (after i j a b x y R) := by
  refine ⟨?_,?_,?_,?_,?_,?_,sound⟩
  · intro u hu
    by_cases h1 : u = x
    · simp [h1]
    by_cases h2 : u = y
    · simp [h2]
    have hh : u ∈ pins (before i j a b R) := by
      simp [after,h1,h2,cord] at hu
      simp [before]
      tauto
    simp [old.ends u hh]
  · intro e he
    simp only [after, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | he
    · simp
    · simp
    · simp
    · simp [cord]; split <;> simp_all
    · simp [cord]; split <;> simp_all
    exact old.arity e (by simp [before,he])
  · intro e he
    simp only [after, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | he
    all_goals first | (solve | simp) | exact old.labels e (by simp [before,he])
  · intro e he
    simp only [after,List.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | he
    all_goals first | (solve | simp) | exact old.stub e (by simp [before,he])
  · intro u
    rw [after_deg _ _ ha hb]
    by_cases h1 : x = u
    · subst u; rw [fresh_zero old hx]; simp [Ne.symm hxy]; omega
    by_cases h2 : y = u
    · subst u; rw [fresh_zero old hy]; simp [hxy]; omega
    simpa [h1,h2] using old.deg3 u
  · intro k
    simpa [after,before] using old.cover k

lemma raw_after (h : Raw (before i j a b R)) (x y : ℕ) :
    Raw (after i j a b x y R) := by
  intro e he
  simp only [after,List.mem_cons] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | he
  all_goals first | (solve | simp) | exact h e (by simp [before,he])

end Golay.TN
