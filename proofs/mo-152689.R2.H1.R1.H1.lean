import OMAReductions.R_mo_152689_R2_H1_R1

private def checkSq (n : ℤ) (s : List ℤ) : Bool :=
  s.all fun a => s.all fun b => s.all fun c => s.all fun d =>
    !(s.any fun x => (a+b-2*x)%n == 0) ||
    !(s.any fun x => (b+c-2*x)%n == 0) ||
    !(s.any fun x => (c+d-2*x)%n == 0) ||
    !(s.any fun x => (a+b+c-3*x)%n == 0) ||
    !(s.any fun x => (b+c+d-3*x)%n == 0) ||
    !(s.any fun x => (a+b+c+d-4*x)%n == 0) ||
    (a == b && (a == c && a == d))

private lemma localSq (n : ℤ) (s : List ℤ) (ok : checkSq n s = true)
    (mem : ∀ x : ℤ, x^2%n ∈ s)
    (a b c d e f g h i j : ℤ)
    (h0 : a^2+b^2 = 2*e^2)
    (h1 : b^2+c^2 = 2*f^2)
    (h2 : c^2+d^2 = 2*g^2)
    (h3 : a^2+b^2+c^2 = 3*h^2)
    (h4 : b^2+c^2+d^2 = 3*i^2)
    (h5 : a^2+b^2+c^2+d^2 = 4*j^2) :
    n ∣ b^2-a^2 ∧ n ∣ c^2-a^2 ∧ n ∣ d^2-a^2 := by
  simp only [checkSq, List.all_eq_true] at ok
  specialize ok _ (mem a) _ (mem b) _ (mem c) _ (mem d)
  have red (x : ℤ) : x^2%n ≡ x^2 [ZMOD n] := Int.emod_emod _ _
  have o0 : s.any (fun x => (a^2%n+b^2%n-2*x)%n == 0) = true := by
    refine List.any_eq_true.mpr ⟨_,mem e,beq_iff_eq.mpr ?_⟩
    rw [(((red a).add (red b)).sub ((red e).mul_left 2)).eq, h0, sub_self, Int.zero_emod]
  have o1 : s.any (fun x => (b^2%n+c^2%n-2*x)%n == 0) = true := by
    refine List.any_eq_true.mpr ⟨_,mem f,beq_iff_eq.mpr ?_⟩
    rw [(((red b).add (red c)).sub ((red f).mul_left 2)).eq, h1, sub_self, Int.zero_emod]
  have o2 : s.any (fun x => (c^2%n+d^2%n-2*x)%n == 0) = true := by
    refine List.any_eq_true.mpr ⟨_,mem g,beq_iff_eq.mpr ?_⟩
    rw [(((red c).add (red d)).sub ((red g).mul_left 2)).eq, h2, sub_self, Int.zero_emod]
  have o3 : s.any (fun x => (a^2%n+b^2%n+c^2%n-3*x)%n == 0) = true := by
    refine List.any_eq_true.mpr ⟨_,mem h,beq_iff_eq.mpr ?_⟩
    rw [((((red a).add (red b)).add (red c)).sub ((red h).mul_left 3)).eq, h3, sub_self, Int.zero_emod]
  have o4 : s.any (fun x => (b^2%n+c^2%n+d^2%n-3*x)%n == 0) = true := by
    refine List.any_eq_true.mpr ⟨_,mem i,beq_iff_eq.mpr ?_⟩
    rw [((((red b).add (red c)).add (red d)).sub ((red i).mul_left 3)).eq, h4, sub_self, Int.zero_emod]
  have o5 : s.any (fun x => (a^2%n+b^2%n+c^2%n+d^2%n-4*x)%n == 0) = true := by
    refine List.any_eq_true.mpr ⟨_,mem j,beq_iff_eq.mpr ?_⟩
    rw [(((((red a).add (red b)).add (red c)).add (red d)).sub ((red j).mul_left 4)).eq, h5, sub_self, Int.zero_emod]
  simp only [o0,o1,o2,o3,o4,o5,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨Int.modEq_iff_dvd.mp ok.1,Int.modEq_iff_dvd.mp ok.2.1,Int.modEq_iff_dvd.mp ok.2.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_mo_152689_R2_H1_R1.H1 := by
  intro a b c d e f g h i j h0 h1 h2 h3 h4 h5
  have m16 := localSq 16 [0,1,4,9] (by decide +kernel) (by
    intro x
    rw [sq, Int.mul_emod]
    have l := Int.emod_nonneg x (show (16:ℤ) ≠ 0 by decide)
    have u := Int.emod_lt_of_pos x (show (0:ℤ) < 16 by decide)
    interval_cases x % 16 <;> norm_num) a b c d e f g h i j h0 h1 h2 h3 h4 h5
  have m3 := localSq 3 [0,1] (by decide +kernel) (by
    intro x
    rw [sq, Int.mul_emod]
    have l := Int.emod_nonneg x (show (3:ℤ) ≠ 0 by decide)
    have u := Int.emod_lt_of_pos x (show (0:ℤ) < 3 by decide)
    interval_cases x % 3 <;> norm_num) a b c d e f g h i j h0 h1 h2 h3 h4 h5
  have m5 := localSq 5 [0,1,4] (by decide +kernel) (by
    intro x
    rw [sq, Int.mul_emod]
    have l := Int.emod_nonneg x (show (5:ℤ) ≠ 0 by decide)
    have u := Int.emod_lt_of_pos x (show (0:ℤ) < 5 by decide)
    interval_cases x % 5 <;> norm_num) a b c d e f g h i j h0 h1 h2 h3 h4 h5
  have m7 := localSq 7 [0,1,4,2] (by decide +kernel) (by
    intro x
    rw [sq, Int.mul_emod]
    have l := Int.emod_nonneg x (show (7:ℤ) ≠ 0 by decide)
    have u := Int.emod_lt_of_pos x (show (0:ℤ) < 7 by decide)
    interval_cases x % 7 <;> norm_num) a b c d e f g h i j h0 h1 h2 h3 h4 h5
  have combine (x : ℤ) (a : 16 ∣ x) (b : 3 ∣ x) (c : 5 ∣ x) (d : 7 ∣ x) : 1680 ∣ x := by
    have h : (IsCoprime (16:ℤ) 3) := ⟨1,-5,by norm_num⟩
    have h' : (IsCoprime (48:ℤ) 5) := ⟨2,-19,by norm_num⟩
    have h'' : (IsCoprime (240:ℤ) 7) := ⟨-3,103,by norm_num⟩
    exact h''.mul_dvd (h'.mul_dvd (h.mul_dvd a b) c) d
  exact ⟨combine _ m16.1 m3.1 m5.1 m7.1, combine _ m16.2.1 m3.2.1 m5.2.1 m7.2.1,
    combine _ m16.2.2 m3.2.2 m5.2.2 m7.2.2⟩
