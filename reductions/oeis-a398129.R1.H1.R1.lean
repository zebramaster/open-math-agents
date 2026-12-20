import OMAReductions.R_oeis_a398129_R1

/-!
A finite search formulation. The ceiling B may depend on the level,
but must be uniform in the length of the search. No bound on all
children of a given prime is assumed. Conversely any branch supplies
such ceilings by taking its own values.
-/
namespace OMA.R_oeis_a398129_R1_H1_R1
open OMA.S_oeis_a398129

/-- Compactness of level-bounded walks with prescribed initial vertex. -/
def H1 : Prop :=
  ∀ (E : ℕ → ℕ → Prop) (B : ℕ → ℕ) (s : ℕ),
    (∀ n : ℕ, ∃ f : ∀ i, Fin (B i + 1), (f 0).val = s ∧
      ∀ i < n, E (f i).val (f (i+1)).val) →
    ∃ g : ℕ → ℕ, g 0 = s ∧ ∀ i, E (g i) (g (i+1))

/-- Finite searches for least Goldbach radii, using a common level envelope. -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, ∃ f : ∀ i, Fin (B i + 1), (f 0).val = 269 ∧
    ∀ i < n, let p := (f i).val; let q := (f (i+1)).val
             q.Prime ∧ p < q ∧ p.Prime ∧ (2*q-p).Prime ∧
             ∀ r : ℕ, p < r → r < q → r.Prime → ¬ (2*q-r).Prime

theorem main : H1 → H2 → OMA.R_oeis_a398129_R1.H1 := by
  rintro compact ⟨B, paths⟩
  apply compact (fun p q => q.Prime ∧ p < q ∧ parent q = p) B 269
  intro n
  obtain ⟨f, start, edges⟩ := paths n
  refine ⟨f, start, fun i hi => ?_⟩
  let p := (f i).val
  let q := (f (i+1)).val
  obtain ⟨hq, hpq, hp, ht, gap⟩ := edges i hi
  refine ⟨hq, hpq, ?_⟩
  change parent q = p
  have lt : p < q := hpq
  have pos : 0 < p := hp.pos
  let S := {d : ℕ | 0 < d ∧ d < q ∧ (q-d).Prime ∧ (q+d).Prime}
  have mem : q-p ∈ S := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rwa [show q-(q-p) = p by omega]
    · rw [show q+(q-p) = 2*q-p by omega]
      exact ht
  have low : q-p ≤ sInf S := by
    apply le_csInf ⟨_, mem⟩
    rintro d ⟨hd, hdq, hleft, hright⟩
    by_contra! h
    apply gap (q-d) (by omega) (by omega) hleft
    rw [show 2*q-(q-d) = q+d by omega]
    exact hright
  change q - sInf S = p
  rw [le_antisymm (Nat.sInf_le mem) low]
  omega

end OMA.R_oeis_a398129_R1_H1_R1
