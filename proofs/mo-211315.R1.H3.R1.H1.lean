import OMAReductions.R_mo_211315_R1_H3_R1

private lemma noTwin (a n : ℕ) (divs : List ℕ)
    (ok : ∀ i : Fin n, let q := a+i.val; let d := divs.getD i.val 0; 1 < d ∧ d < q-2 ∧ (d ∣ q ∨ d ∣ q-2)) :
    ∀ q : ℕ, a ≤ q → q < a+n → q.Prime → ¬ (q-2).Prime := by
  intro q lo hi prime
  have h := ok ⟨q-a, by omega⟩
  dsimp only at h
  rw [Nat.add_sub_of_le lo] at h
  obtain ⟨hd, small, dv | dv⟩ := h
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) prime).elim
  · exact Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_211315_R1_H3_R1.H1 := by
  intro D Q h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨by norm_num, ?_⟩
    exact noTwin 2000000 83
      [2,3,2,3,2,5,2,3,2,3,2,11,2,3,2,3,2,5,2,3,2,3,2,41,2,3,2,3,2,31,2,3,2,3,2,5,2,3,2,3,2,59,2,3,2,3,2,5,2,3,2,3,2,11,2,3,2,3,2,23,2,3,2,3,2,5,2,3,2,3,2,139,2,3,2,3,2,5,2,3,2,3,2]
      (by decide +kernel)
  · refine ⟨by norm_num, ?_⟩
    exact noTwin 20000000 161
      [2,3,2,3,2,5,2,3,2,3,2,61,2,3,2,3,2,5,2,3,2,3,2,233,2,3,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,17,2,3,2,3,2,5,2,3,2,3,2,29,2,3,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,109,2,3,2,3,2,23,2,3,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,43,2,3,2,3,2,5,2,3,2,3,2,61,2,3,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,13,2,3,2,3,2,5,2,3,2,3,2]
      (by decide +kernel)
