import OMAReductions.R_oeis_a230596_R2_H1_R1

-- The prime filters leave 32 inputs. The table below certifies a
-- triangular product for each of them, including the ordering constraints.
private lemma chunk0 (n : ℕ) (lo : 100 ≤ n) (hi : n < 142) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 124 ∨ n = 139 := by
  have test : ∀ i : Fin 42, let m := i.val+100; let d := ([5,3,3,29,3,3,5,3,3,7,3,3,11,3,3,5,3,3,31,3,3,5,3,3,0,3,3,7,3,3,5,3,3,23,3,3,5,3,3,0,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 124 ∨ m = 139) := by decide +kernel
  have h := test ⟨n-100,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk1 (n : ℕ) (lo : 142 ≤ n) (hi : n < 184) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 154 ∨ n = 163 := by
  have test : ∀ i : Fin 42, let m := i.val+142; let d := ([19,3,3,5,3,3,7,3,3,5,3,3,0,3,3,17,3,3,5,3,3,0,3,3,5,3,3,7,3,3,7,3,3,5,3,3,11,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 154 ∨ m = 163) := by decide +kernel
  have h := test ⟨n-142,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk2 (n : ℕ) (lo : 184 ≤ n) (hi : n < 226) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 217 := by
  have test : ∀ i : Fin 42, let m := i.val+184; let d := ([31,3,3,17,3,3,5,3,3,7,3,3,5,3,3,19,3,3,23,3,3,5,3,3,17,3,3,5,3,3,7,3,3,0,3,3,5,3,3,29,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 217) := by decide +kernel
  have h := test ⟨n-184,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk3 (n : ℕ) (lo : 226 ≤ n) (hi : n < 268) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 262 := by
  have test : ∀ i : Fin 42, let m := i.val+226; let d := ([5,3,3,23,3,3,7,3,3,5,3,3,17,3,3,5,3,3,11,3,3,37,3,3,5,3,3,7,3,3,5,3,3,11,3,3,0,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 262) := by decide +kernel
  have h := test ⟨n-226,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk4 (n : ℕ) (lo : 268 ≤ n) (hi : n < 310) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 268 ∨ n = 307 := by
  have test : ∀ i : Fin 42, let m := i.val+268; let d := ([0,3,3,5,3,3,7,3,3,7,3,3,5,3,3,13,3,3,5,3,3,17,3,3,11,3,3,5,3,3,7,3,3,5,3,3,31,3,3,0,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 268 ∨ m = 307) := by decide +kernel
  have h := test ⟨n-268,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk5 (n : ℕ) (lo : 310 ≤ n) (hi : n < 352) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 334 := by
  have test : ∀ i : Fin 42, let m := i.val+310; let d := ([5,3,3,19,3,3,5,3,3,7,3,3,13,3,3,5,3,3,19,3,3,5,3,3,0,3,3,7,3,3,5,3,3,11,3,3,5,3,3,53,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 334) := by decide +kernel
  have h := test ⟨n-310,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk6 (n : ℕ) (lo : 352 ≤ n) (hi : n < 394) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 352 ∨ n = 373 ∨ n = 388 := by
  have test : ∀ i : Fin 42, let m := i.val+352; let d := ([0,3,3,5,3,3,7,3,3,5,3,3,29,3,3,23,3,3,5,3,3,0,3,3,5,3,3,7,3,3,7,3,3,5,3,3,0,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 352 ∨ m = 373 ∨ m = 388) := by decide +kernel
  have h := test ⟨n-352,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk7 (n : ℕ) (lo : 394 ≤ n) (hi : n < 436) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 394 ∨ n = 418 := by
  have test : ∀ i : Fin 42, let m := i.val+394; let d := ([0,3,3,29,3,3,5,3,3,7,3,3,5,3,3,11,3,3,17,3,3,5,3,3,0,3,3,5,3,3,7,3,3,19,3,3,5,3,3,59,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 394 ∨ m = 418) := by decide +kernel
  have h := test ⟨n-394,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk8 (n : ℕ) (lo : 436 ≤ n) (hi : n < 478) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 472 := by
  have test : ∀ i : Fin 42, let m := i.val+436; let d := ([5,3,3,13,3,3,7,3,3,5,3,3,13,3,3,5,3,3,41,3,3,11,3,3,5,3,3,7,3,3,5,3,3,37,3,3,0,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 472) := by decide +kernel
  have h := test ⟨n-436,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk9 (n : ℕ) (lo : 478 ≤ n) (hi : n < 520) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    False := by
  have test : ∀ i : Fin 42, let m := i.val+478; let d := ([13,3,3,5,3,3,7,3,3,7,3,3,5,3,3,17,3,3,5,3,3,19,3,3,37,3,3,5,3,3,7,3,3,5,3,3,17,3,3,13,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (False) := by decide +kernel
  have h := test ⟨n-478,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk10 (n : ℕ) (lo : 520 ≤ n) (hi : n < 562) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 532 ∨ n = 553 := by
  have test : ∀ i : Fin 42, let m := i.val+520; let d := ([5,3,3,11,3,3,5,3,3,7,3,3,0,3,3,5,3,3,29,3,3,5,3,3,17,3,3,7,3,3,5,3,3,0,3,3,5,3,3,67,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 532 ∨ m = 553) := by decide +kernel
  have h := test ⟨n-520,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk11 (n : ℕ) (lo : 562 ≤ n) (hi : n < 604) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 562 := by
  have test : ∀ i : Fin 42, let m := i.val+562; let d := ([0,3,3,5,3,3,7,3,3,5,3,3,11,3,3,41,3,3,5,3,3,31,3,3,5,3,3,7,3,3,7,3,3,5,3,3,19,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 562) := by decide +kernel
  have h := test ⟨n-562,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk12 (n : ℕ) (lo : 604 ≤ n) (hi : n < 646) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 619 ∨ n = 637 := by
  have test : ∀ i : Fin 42, let m := i.val+604; let d := ([13,3,3,11,3,3,5,3,3,7,3,3,5,3,3,0,3,3,11,3,3,5,3,3,71,3,3,5,3,3,7,3,3,0,3,3,5,3,3,13,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 619 ∨ m = 637) := by decide +kernel
  have h := test ⟨n-604,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk13 (n : ℕ) (lo : 646 ≤ n) (hi : n < 688) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 679 := by
  have test : ∀ i : Fin 42, let m := i.val+646; let d := ([5,3,3,31,3,3,7,3,3,5,3,3,29,3,3,5,3,3,73,3,3,17,3,3,5,3,3,7,3,3,5,3,3,0,3,3,13,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 679) := by decide +kernel
  have h := test ⟨n-646,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk14 (n : ℕ) (lo : 688 ≤ n) (hi : n < 730) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 709 := by
  have test : ∀ i : Fin 42, let m := i.val+688; let d := ([11,3,3,5,3,3,7,3,3,7,3,3,5,3,3,71,3,3,5,3,3,0,3,3,13,3,3,5,3,3,7,3,3,5,3,3,37,3,3,19,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 709) := by decide +kernel
  have h := test ⟨n-688,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk15 (n : ℕ) (lo : 730 ≤ n) (hi : n < 772) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 733 ∨ n = 763 := by
  have test : ∀ i : Fin 42, let m := i.val+730; let d := ([5,3,3,0,3,3,5,3,3,7,3,3,31,3,3,5,3,3,17,3,3,5,3,3,11,3,3,7,3,3,5,3,3,0,3,3,5,3,3,17,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 733 ∨ m = 763) := by decide +kernel
  have h := test ⟨n-730,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk16 (n : ℕ) (lo : 772 ≤ n) (hi : n < 814) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 793 ∨ n = 808 := by
  have test : ∀ i : Fin 42, let m := i.val+772; let d := ([11,3,3,5,3,3,7,3,3,5,3,3,19,3,3,11,3,3,5,3,3,0,3,3,5,3,3,7,3,3,7,3,3,5,3,3,0,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 793 ∨ m = 808) := by decide +kernel
  have h := test ⟨n-772,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk17 (n : ℕ) (lo : 814 ≤ n) (hi : n < 856) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 817 ∨ n = 847 := by
  have test : ∀ i : Fin 42, let m := i.val+814; let d := ([73,3,3,0,3,3,5,3,3,7,3,3,5,3,3,13,3,3,29,3,3,5,3,3,11,3,3,5,3,3,7,3,3,0,3,3,5,3,3,11,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 817 ∨ m = 847) := by decide +kernel
  have h := test ⟨n-814,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk18 (n : ℕ) (lo : 856 ≤ n) (hi : n < 898) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    False := by
  have test : ∀ i : Fin 42, let m := i.val+856; let d := ([5,3,3,83,3,3,7,3,3,5,3,3,13,3,3,5,3,3,43,3,3,13,3,3,5,3,3,7,3,3,5,3,3,47,3,3,23,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (False) := by decide +kernel
  have h := test ⟨n-856,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk19 (n : ℕ) (lo : 898 ≤ n) (hi : n < 940) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 934 := by
  have test : ∀ i : Fin 42, let m := i.val+898; let d := ([19,3,3,5,3,3,7,3,3,7,3,3,5,3,3,37,3,3,5,3,3,11,3,3,17,3,3,5,3,3,7,3,3,5,3,3,0,3,3,11,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 934) := by decide +kernel
  have h := test ⟨n-898,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk20 (n : ℕ) (lo : 940 ≤ n) (hi : n < 982) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 943 ∨ n = 958 := by
  have test : ∀ i : Fin 42, let m := i.val+940; let d := ([5,3,3,0,3,3,5,3,3,7,3,3,11,3,3,5,3,3,0,3,3,5,3,3,43,3,3,7,3,3,5,3,3,17,3,3,5,3,3,47,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 943 ∨ m = 958) := by decide +kernel
  have h := test ⟨n-940,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes

private lemma chunk21 (n : ℕ) (lo : 982 ≤ n) (hi : n < 1024) (p : (8*n-15).Prime) (q : (8*n+17).Prime) :
    n = 982 := by
  have test : ∀ i : Fin 42, let m := i.val+982; let d := ([0,3,3,5,3,3,7,3,3,5,3,3,13,3,3,19,3,3,5,3,3,11,3,3,5,3,3,7,3,3,7,3,3,5,3,3,11,3,3,5,3,3] : List ℕ).getD i.val 0; (1 < d ∧ d < 100 ∧ (d ∣ 8*m-15 ∨ d ∣ 8*m+17)) ∨
                           (m = 982) := by decide +kernel
  have h := test ⟨n-982,by omega⟩
  simp only [Nat.sub_add_cancel lo] at h
  rcases h with ⟨hd,lt,dv|dv⟩|yes
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) p).elim
  · exact (Nat.not_prime_of_dvd_of_ne dv (by omega) (by omega) q).elim
  · exact yes
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a230596_R2_H1_R1.H1 := by
  intro n lo hi h₁ h₂
  by_cases hi0 : n < 142
  · rcases chunk0 n (by omega) hi0 h₁ h₂ with rfl|rfl
    · exact ⟨3,36,85,5,135, by norm_num⟩
    · exact ⟨1,30,108,3,80, by norm_num⟩
  by_cases hi1 : n < 184
  · rcases chunk1 n (by omega) hi1 h₁ h₂ with rfl|rfl
    · exact ⟨3,41,110,5,164, by norm_num⟩
    · exact ⟨3,23,137,5,137, by norm_num⟩
  by_cases hi2 : n < 226
  · rcases chunk2 n (by omega) hi2 h₁ h₂ with rfl
    · exact ⟨1,21,195,3,90, by norm_num⟩
  by_cases hi3 : n < 268
  · rcases chunk3 n (by omega) hi3 h₁ h₂ with rfl
    · exact ⟨1,57,204,3,152, by norm_num⟩
  by_cases hi4 : n < 310
  · rcases chunk4 n (by omega) hi4 h₁ h₂ with rfl|rfl
    · exact ⟨1,126,141,3,188, by norm_num⟩
    · exact ⟨3,59,245,5,294, by norm_num⟩
  by_cases hi5 : n < 352
  · rcases chunk5 n (by omega) hi5 h₁ h₂ with rfl
    · exact ⟨1,3,330,3,44, by norm_num⟩
  by_cases hi6 : n < 394
  · rcases chunk6 n (by omega) hi6 h₁ h₂ with rfl|rfl|rfl
    · exact ⟨3,9,340,5,135, by norm_num⟩
    · exact ⟨1,57,315,3,189, by norm_num⟩
    · exact ⟨6,116,266,7,608, by norm_num⟩
  by_cases hi7 : n < 436
  · rcases chunk7 n (by omega) hi7 h₁ h₂ with rfl|rfl
    · exact ⟨3,56,335,5,335, by norm_num⟩
    · exact ⟨3,113,302,5,452, by norm_num⟩
  by_cases hi8 : n < 478
  · rcases chunk8 n (by omega) hi8 h₁ h₂ with rfl
    · exact ⟨1,222,249,3,332, by norm_num⟩
  by_cases hi9 : n < 520
  · exact (chunk9 n (by omega) hi9 h₁ h₂).elim
  by_cases hi10 : n < 562
  · rcases chunk10 n (by omega) hi10 h₁ h₂ with rfl|rfl
    · exact ⟨1,69,462,3,252, by norm_num⟩
    · exact ⟨1,156,396,3,351, by norm_num⟩
  by_cases hi11 : n < 604
  · rcases chunk11 n (by omega) hi11 h₁ h₂ with rfl
    · exact ⟨1,45,516,3,215, by norm_num⟩
  by_cases hi12 : n < 646
  · rcases chunk12 n (by omega) hi12 h₁ h₂ with rfl|rfl
    · exact ⟨1,15,603,3,134, by norm_num⟩
    · exact ⟨21,170,446,13,1784, by norm_num⟩
  by_cases hi13 : n < 688
  · rcases chunk13 n (by omega) hi13 h₁ h₂ with rfl
    · exact ⟨1,123,555,3,369, by norm_num⟩
  by_cases hi14 : n < 730
  · rcases chunk14 n (by omega) hi14 h₁ h₂ with rfl
    · exact ⟨1,129,579,3,386, by norm_num⟩
  by_cases hi15 : n < 772
  · rcases chunk15 n (by omega) hi15 h₁ h₂ with rfl|rfl
    · exact ⟨1,66,666,3,296, by norm_num⟩
    · exact ⟨3,5,755,5,150, by norm_num⟩
  by_cases hi16 : n < 814
  · rcases chunk16 n (by omega) hi16 h₁ h₂ with rfl|rfl
    · exact ⟨3,113,677,5,677, by norm_num⟩
    · exact ⟨1,147,660,3,440, by norm_num⟩
  by_cases hi17 : n < 856
  · rcases chunk17 n (by omega) hi17 h₁ h₂ with rfl|rfl
    · exact ⟨1,210,606,3,504, by norm_num⟩
    · exact ⟨1,186,660,3,495, by norm_num⟩
  by_cases hi18 : n < 898
  · exact (chunk18 n (by omega) hi18 h₁ h₂).elim
  by_cases hi19 : n < 940
  · rcases chunk19 n (by omega) hi19 h₁ h₂ with rfl
    · exact ⟨1,198,735,3,539, by norm_num⟩
  by_cases hi20 : n < 982
  · rcases chunk20 n (by omega) hi20 h₁ h₂ with rfl|rfl
    · exact ⟨1,171,771,3,513, by norm_num⟩
    · exact ⟨1,450,507,3,675, by norm_num⟩
  by_cases hi21 : n < 1024
  · rcases chunk21 n (by omega) hi21 h₁ h₂ with rfl
    · exact ⟨1,12,969,3,152, by norm_num⟩
  omega
