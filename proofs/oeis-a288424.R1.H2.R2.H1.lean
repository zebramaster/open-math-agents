import OMAReductions.R_oeis_a288424_R1_H2_R2

open OMA.S_oeis_a288424

private lemma position (r j : ℕ) (hj : j ≤ r) :
    pos (r*(r+1)/2+j) = (r,j) := by
  have first (n : ℕ) : pos (n*(n+1)/2) = (n,0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have row (k : ℕ) (hk : k ≤ n) : pos (n*(n+1)/2+k) = (n,k) := by
        induction k with
        | zero => exact ih
        | succ k ik =>
          rw [← Nat.add_assoc, pos, ik (by omega)]
          simp [nextPos, show k < n by omega]
      have e : (n+1)*(n+1+1) = n*(n+1)+2*n+2 := by ring
      rw [e, show (n*(n+1)+2*n+2)/2 = n*(n+1)/2+n+1 by omega, pos, row n le_rfl]
      simp [nextPos]
  induction j with
  | zero => exact first _
  | succ j ih =>
    rw [← Nat.add_assoc, pos, ih (by omega)]
    simp [nextPos, show j < r by omega]

private lemma persists (i t : ℕ) (h : i < t) :
    ((pos i).1, (pos i).2, val i) ∈ st t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [st, List.mem_cons]
    by_cases e : i = t
    · subst i; exact .inl rfl
    exact .inr (ih (by omega))

theorem OMA.solution : OMA.R_oeis_a288424_R1_H2_R2.H1 := by
  intro r j hj hr
  have h : r*(r+1)+2*j+2 ≤ (r+j)*(r+j+1) := by
    nlinarith [Nat.mul_le_mul_left r hj, Nat.mul_le_mul_left j hj]
  have e := persists (r*(r+1)/2+j) ((r+j)*(r+j+1)/2) (by omega)
  rw [position r j hr] at e
  exact e
