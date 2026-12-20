import OMAReductions.R_mo_211315_R1

/-!
At the right endpoint, a denominator below 3D can reach the
last interval only if it is the upper member of a twin-prime pair.
To prove coverage it suffices to find a forward neighbour for each
prime fraction that is still more than 1/D from 1. No division or
ordering of an explicit list of fractions is needed in this test.
-/
namespace OMA.R_mo_211315_R1_H3_R1
open OMA.S_mo_211315

private lemma lower {D Q N : ℕ} (hd : 5 ≤ D) (hq : Q ≤ 3*D-1)
    (cut : ∀ q : ℕ, 2*D ≤ q → q < Q → q.Prime → ¬ (q-2).Prime)
    (cov : Covers (1/(D:ℝ)) N) : Q ≤ N := by
  have dr : (5:ℝ) ≤ D := by exact_mod_cast hd
  let x : ℝ := (4*D-5:ℝ)/(4*D-1:ℝ)
  have pos : 0 < (4*D-1:ℝ) := by linarith
  have dx : (0:ℝ) < D := by linarith
  have hx : 0 < x := div_pos (by linarith) pos
  have endpt : x + 1/(D:ℝ) < 1 := by
    unfold x
    field_simp
    linarith
  obtain ⟨p,q,hp,hq',hn,lo,hi⟩ := cov x hx endpt
  have qr : (0:ℝ) < q := by exact_mod_cast hq'.pos
  have pq : p < q := by
    have l := (div_lt_iff₀ qr).mp (hi.trans_lt endpt)
    rw [one_mul] at l
    exact_mod_cast l
  have bound := (div_le_div_iff₀ pos qr).mp lo
  have key : 4*D*q+p ≤ 4*D*p+5*q := by
    have : (4:ℝ)*D*q+p ≤ 4*D*p+5*q := by linarith
    exact_mod_cast this
  by_contra! fail
  have p2 := hp.two_le
  have gap : p+2 ≤ q := by
    rcases hq'.eq_two_or_odd with h|h
    · omega
    rcases hp.eq_two_or_odd with h'|h'
    · subst p
      by_contra! bad
      have : q = 3 := by omega
      subst q
      omega
    · omega
  have big : 2*D ≤ q := by
    have mul := Nat.mul_le_mul_left (4*D-1) gap
    have e : (4*D-1)*q + q = 4*D*q := by rw [← Nat.succ_mul]; congr 1; omega
    have f : (4*D-1)*p + p = 4*D*p := by rw [← Nat.succ_mul]; congr 1; omega
    rw [Nat.mul_add] at mul
    omega
  have exactGap : q = p+2 := by
    by_contra! bad
    have mul := Nat.mul_le_mul_left (4*D-1) (show p+3 ≤ q by omega)
    have e : (4*D-1)*q + q = 4*D*q := by rw [← Nat.succ_mul]; congr 1; omega
    have f : (4*D-1)*p + p = 4*D*p := by rw [← Nat.succ_mul]; congr 1; omega
    rw [Nat.mul_add] at mul
    omega
  exact cut q big (by omega) hq' (by rwa [show q-2=p by omega])

private lemma upper {D Q : ℕ} (hd : 0 < D) (hq : 2*D ≤ Q) (prime : Q.Prime)
    (step : ∀ p q : ℕ, p.Prime → q.Prime → q ≤ Q → D*p+q < D*q →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s ≤ Q ∧ p*s < r*q ∧ D*(r*q) ≤ D*(p*s)+q*s) : Covers (1/(D:ℝ)) Q := by
  intro x hx endpt
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have qp : (0:ℝ) < Q := by exact_mod_cast prime.pos
  by_cases near : x ≤ 2/(Q:ℝ)
  · refine ⟨2,Q,Nat.prime_two,prime,le_rfl,by simpa using near,?_⟩
    have le : (2:ℝ)/Q ≤ 1/(D:ℝ) := by
      rw [div_le_div_iff₀ qp dp, one_mul]
      exact_mod_cast hq
    push_cast
    linarith
  let S := ((Finset.range (Q+1)) ×ˢ (Finset.range (Q+1))).filter
    (fun t : ℕ × ℕ => t.1.Prime ∧ t.2.Prime ∧ (t.1:ℝ)/t.2 < x)
  have mem {p q : ℕ} (hp : p.Prime) (hq' : q.Prime) (b : q ≤ Q)
      (lt : (p:ℝ)/q < x) : (p,q) ∈ S := by
    have l := (div_lt_iff₀ (show (0:ℝ)<q by exact_mod_cast hq'.pos)).mp
      (lt.trans (show x < 1 by linarith [one_div_pos.mpr dp]))
    rw [one_mul] at l
    have : p < q := by exact_mod_cast l
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hp,hq',lt⟩
  have ne : S.Nonempty :=
    ⟨(2,Q), mem Nat.prime_two prime le_rfl (by simpa using lt_of_not_ge near)⟩
  obtain ⟨⟨p,q⟩, hm, maxp⟩ := Finset.exists_max_image S (fun t => (t.1:ℝ)/t.2) ne
  obtain ⟨hb, hp, hq', lt⟩ := Finset.mem_filter.mp hm
  have b := Finset.mem_range.mp (Finset.mem_product.mp hb).2
  change q < Q+1 at b
  change (p:ℝ)/q < x at lt
  have qp' : (0:ℝ)<q := by exact_mod_cast hq'.pos
  have gap : D*p+q < D*q := by
    have h : (p:ℝ)/q + 1/D < 1 := by linarith
    field_simp at h
    have u : (D:ℝ)*p+q < D*q := by linarith
    exact_mod_cast u
  obtain ⟨r,s,hr,hs,bs,gt,le⟩ := step p q hp hq' (by omega) gap
  have sp : (0:ℝ)<s := by exact_mod_cast hs.pos
  refine ⟨r,s,hr,hs,bs,?_,?_⟩
  · by_contra! sm
    have h : (r:ℝ)/s ≤ (p:ℝ)/q := maxp _ (mem hr hs bs sm)
    rw [div_le_div_iff₀ sp qp'] at h
    exact (not_le_of_gt gt) (by exact_mod_cast h)
  · apply le_trans _ (add_le_add_left lt.le (1/(D:ℝ)))
    have u : (D:ℝ)*(r*q) ≤ D*(p*s)+q*s := by exact_mod_cast le
    field_simp
    linarith

def H1 : Prop :=
  ∀ D Q : ℕ, (D = 1000000 ∧ Q = 2000083) ∨ (D = 10000000 ∧ Q = 20000161) →
    Q.Prime ∧ ∀ q : ℕ, 2*D ≤ q → q < Q → q.Prime → ¬ (q-2).Prime

def H2 : Prop :=
  ∀ D Q : ℕ, (D = 1000000 ∧ Q = 2000083) ∨ (D = 10000000 ∧ Q = 20000161) →
    ∀ p q : ℕ, p.Prime → q.Prime → q ≤ Q → D*p+q < D*q →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s ≤ Q ∧ p*s < r*q ∧ D*(r*q) ≤ D*(p*s)+q*s

theorem main : H1 → H2 → OMA.R_mo_211315_R1.H3 := by
  intro cert next
  have solve (D Q : ℕ) (h : (D = 1000000 ∧ Q = 2000083) ∨ (D = 10000000 ∧ Q = 20000161))
      (s : ∀ p q : ℕ, p.Prime → q.Prime → q ≤ Q → D*p+q < D*q →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s ≤ Q ∧ p*s < r*q ∧ D*(r*q) ≤ D*(p*s)+q*s) : Optimal D Q := by
    obtain ⟨prime, cut⟩ := cert D Q h
    exact ⟨upper (by omega) (by omega) prime s, fun _ cov => lower (by omega) (by omega) cut cov⟩
  exact ⟨solve _ _ (Or.inl ⟨rfl,rfl⟩) (next _ _ (Or.inl ⟨rfl,rfl⟩)), solve _ _ (Or.inr ⟨rfl,rfl⟩) (next _ _ (Or.inr ⟨rfl,rfl⟩))⟩

end OMA.R_mo_211315_R1_H3_R1
