import OMAReductions.R_mo_152689_R2

namespace OMA.R_mo_152689_R2_H1_R1

private lemma extractRoot {p k x : ℤ} (hp : Prime p) (hk : ¬ p^2 ∣ k)
    (h : p^2 ∣ k*x^2) : p ∣ x := by
  apply hp.dvd_of_dvd_pow (n := 2)
  by_contra bad
  rw [sq p] at h hk
  obtain ⟨t,ht⟩ := (hp.dvd_mul.mp ((dvd_mul_right p p).trans h)).resolve_right bad
  rw [ht, mul_assoc] at h
  have h' := (mul_dvd_mul_iff_left hp.ne_zero).mp h
  exact hk (ht.symm ▸ mul_dvd_mul_left p ((hp.dvd_mul.mp h').resolve_right bad))


private lemma scale (p : ℤ) (hp : Prime p)
    (a b c d e f g h i j : ℤ)
    (h0 : a^2+b^2 = 2*e^2)
    (h1 : b^2+c^2 = 2*f^2)
    (h2 : c^2+d^2 = 2*g^2)
    (h3 : a^2+b^2+c^2 = 3*h^2)
    (h4 : b^2+c^2+d^2 = 3*i^2)
    (h5 : a^2+b^2+c^2+d^2 = 4*j^2)
    (hb : 1680 ∣ b^2-a^2) (hc : 1680 ∣ c^2-a^2) (hd : 1680 ∣ d^2-a^2)
    (small : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (ha : p ∣ a) :
    p ∣ b ∧ p ∣ c ∧ p ∣ d ∧ p ∣ e ∧ p ∣ f ∧ p ∣ g ∧ p ∣ h ∧ p ∣ i ∧ p ∣ j := by
  have aa := pow_dvd_pow_of_dvd ha 2
  have fac : p ∣ 1680 := by rcases small with rfl|rfl|rfl|rfl <;> decide
  have pb := hp.dvd_of_dvd_pow (n := 2)
    (show p ∣ b^2 from (dvd_sub_left (dvd_pow ha (by decide : 2 ≠ 0))).mp (fac.trans hb))
  have pc := hp.dvd_of_dvd_pow (n := 2)
    (show p ∣ c^2 from (dvd_sub_left (dvd_pow ha (by decide : 2 ≠ 0))).mp (fac.trans hc))
  have pd := hp.dvd_of_dvd_pow (n := 2)
    (show p ∣ d^2 from (dvd_sub_left (dvd_pow ha (by decide : 2 ≠ 0))).mp (fac.trans hd))
  have bb := pow_dvd_pow_of_dvd pb 2
  have cc := pow_dvd_pow_of_dvd pc 2
  have dd := pow_dvd_pow_of_dvd pd 2
  have k2 : ¬ p^2 ∣ 2 := by rcases small with rfl|rfl|rfl|rfl <;> decide
  have k3 : ¬ p^2 ∣ 3 := by rcases small with rfl|rfl|rfl|rfl <;> decide
  refine ⟨pb,pc,pd,extractRoot hp k2 (h0 ▸ dvd_add aa bb),
    extractRoot hp k2 (h1 ▸ dvd_add bb cc), extractRoot hp k2 (h2 ▸ dvd_add cc dd),
    extractRoot hp k3 (h3 ▸ dvd_add (dvd_add aa bb) cc),
    extractRoot hp k3 (h4 ▸ dvd_add (dvd_add bb cc) dd), ?_⟩
  by_cases two : p = 2
  · subst p
    apply hp.dvd_of_dvd_pow (n := 2)
    clear h0 h1 h2 h3 h4 bb cc dd
    norm_num at aa
    omega
  have k4 : ¬ p^2 ∣ 4 := by rcases small with rfl|rfl|rfl|rfl <;> first | contradiction | decide
  exact extractRoot hp k4 (h5 ▸ dvd_add (dvd_add (dvd_add aa bb) cc) dd)

set_option maxHeartbeats 1200000 in
private lemma descent (res : ∀ a b c d e f g h i j : ℤ,
    a^2+b^2 = 2*e^2 → b^2+c^2 = 2*f^2 → c^2+d^2 = 2*g^2 → a^2+b^2+c^2 = 3*h^2 → b^2+c^2+d^2 = 3*i^2 → a^2+b^2+c^2+d^2 = 4*j^2 →
    1680 ∣ b^2-a^2 ∧ 1680 ∣ c^2-a^2 ∧ 1680 ∣ d^2-a^2)
    (prim : ∀ a u v w : ℤ, ¬ 2 ∣ a → ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 7 ∣ a →
    IsSquare (a^2+1680*u) →
    IsSquare (a^2+1680*v) →
    IsSquare (a^2+1680*w) →
    IsSquare (a^2+840*u) →
    IsSquare (a^2+840*(u+v)) →
    IsSquare (a^2+840*(v+w)) →
    IsSquare (a^2+560*(u+v)) →
    IsSquare (a^2+560*(u+v+w)) →
    IsSquare (a^2+420*(u+v+w)) → w = 0) (N : ℕ) :
    ∀ a b c d e f g h i j : ℤ,
      (d^2-a^2).natAbs = N →
      a^2+b^2 = 2*e^2 → b^2+c^2 = 2*f^2 → c^2+d^2 = 2*g^2 → a^2+b^2+c^2 = 3*h^2 → b^2+c^2+d^2 = 3*i^2 → a^2+b^2+c^2+d^2 = 4*j^2 → d^2 = a^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b c d e f g h i j size h0 h1 h2 h3 h4 h5
    obtain ⟨hb,hc,hd⟩ := res a b c d e f g h i j h0 h1 h2 h3 h4 h5
    by_cases good : ∀ p : ℤ, p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 → ¬ p ∣ a
    · obtain ⟨u,hu⟩ := hb
      obtain ⟨v,hv⟩ := hc
      obtain ⟨w,hw⟩ := hd
      have z : w = 0 := by
        apply prim a u v w (good 2 (by decide)) (good 3 (by decide))
          (good 5 (by decide)) (good 7 (by decide))
        · exact ⟨b, by rw [← sq]; linarith⟩
        · exact ⟨c, by rw [← sq]; linarith⟩
        · exact ⟨d, by rw [← sq]; linarith⟩
        · exact ⟨e, by rw [← sq]; linarith⟩
        · exact ⟨f, by rw [← sq]; linarith⟩
        · exact ⟨g, by rw [← sq]; linarith⟩
        · exact ⟨h, by rw [← sq]; linarith⟩
        · exact ⟨i, by rw [← sq]; linarith⟩
        · exact ⟨j, by rw [← sq]; linarith⟩
      omega
    push Not at good
    obtain ⟨p,small,ha⟩ := good
    have hp : Prime p := by rcases small with rfl|rfl|rfl|rfl <;> norm_num
    have hp2 : 2 ≤ p := by omega
    obtain ⟨pb,pc,pd,pe,pf,pg,ph,pi,pj⟩ :=
      scale p hp a b c d e f g h i j h0 h1 h2 h3 h4 h5 hb hc hd small ha
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := pb
    obtain ⟨c, rfl⟩ := pc
    obtain ⟨d, rfl⟩ := pd
    obtain ⟨e, rfl⟩ := pe
    obtain ⟨f, rfl⟩ := pf
    obtain ⟨g, rfl⟩ := pg
    obtain ⟨h, rfl⟩ := ph
    obtain ⟨i, rfl⟩ := pi
    obtain ⟨j, rfl⟩ := pj
    simp only [mul_pow] at h0 h1 h2 h3 h4 h5 size ⊢
    rw [← mul_sub, Int.natAbs_mul] at size
    by_cases he : d^2 = a^2
    · rw [he]
    have lt : (d^2-a^2).natAbs < N := by
      rw [← size]
      have hl : 1 < (p^2).natAbs := by
        have : 1 < p^2 := by nlinarith
        omega
      exact lt_mul_of_one_lt_left (by omega) hl
    have nz : p^2 ≠ 0 := by positivity
    have eq : d^2 = a^2 := by
      apply ih _ lt a b c d e f g h i j rfl
      · apply mul_left_cancel₀ nz; linear_combination h0
      · apply mul_left_cancel₀ nz; linear_combination h1
      · apply mul_left_cancel₀ nz; linear_combination h2
      · apply mul_left_cancel₀ nz; linear_combination h3
      · apply mul_left_cancel₀ nz; linear_combination h4
      · apply mul_left_cancel₀ nz; linear_combination h5
    rw [eq]

/-- All four entries coincide modulo 16, 3, 5 and 7 simultaneously. -/
def H1 : Prop :=
  ∀ a b c d e f g h i j : ℤ,
    a^2+b^2 = 2*e^2 → b^2+c^2 = 2*f^2 → c^2+d^2 = 2*g^2 → a^2+b^2+c^2 = 3*h^2 → b^2+c^2+d^2 = 3*i^2 → a^2+b^2+c^2+d^2 = 4*j^2 →
    1680 ∣ b^2-a^2 ∧ 1680 ∣ c^2-a^2 ∧ 1680 ∣ d^2-a^2

/-- Only primitive first entries and three integral offsets remain.
The offsets are measured in units of 1680. -/
def H2 : Prop :=
  ∀ a u v w : ℤ, ¬ 2 ∣ a → ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 7 ∣ a →
    IsSquare (a^2+1680*u) →
    IsSquare (a^2+1680*v) →
    IsSquare (a^2+1680*w) →
    IsSquare (a^2+840*u) →
    IsSquare (a^2+840*(u+v)) →
    IsSquare (a^2+840*(v+w)) →
    IsSquare (a^2+560*(u+v)) →
    IsSquare (a^2+560*(u+v+w)) →
    IsSquare (a^2+420*(u+v+w)) → w = 0

theorem main : H1 → H2 → OMA.R_mo_152689_R2.H1 := by
  intro res prim x block
  obtain ⟨a,s0⟩ := block 0 1 (by decide) (by decide)
  obtain ⟨b,s1⟩ := block 1 1 (by decide) (by decide)
  obtain ⟨c,s2⟩ := block 2 1 (by decide) (by decide)
  obtain ⟨d,s3⟩ := block 3 1 (by decide) (by decide)
  obtain ⟨e,s4⟩ := block 0 2 (by decide) (by decide)
  obtain ⟨f,s5⟩ := block 1 2 (by decide) (by decide)
  obtain ⟨g,s6⟩ := block 2 2 (by decide) (by decide)
  obtain ⟨h,s7⟩ := block 0 3 (by decide) (by decide)
  obtain ⟨i,s8⟩ := block 1 3 (by decide) (by decide)
  obtain ⟨j,s9⟩ := block 0 4 (by decide) (by decide)
  norm_num [Finset.sum_range_succ] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
  rw [s3,s0]
  apply descent res prim _ a b c d e f g h i j rfl <;> linarith

end OMA.R_mo_152689_R2_H1_R1
