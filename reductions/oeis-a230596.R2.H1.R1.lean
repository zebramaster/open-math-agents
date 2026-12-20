import OMAReductions.R_oeis_a230596_R2

/-!
# A rational-slope sieve for A230596

Set S = n-x and try y=bv, with either t=av or t+1=av. Cancelling
v in 2xyz=t(t+1) gives a linear equation with coefficient a²+2xb².
Both signs work. The lower bound on 2xbS ensures v ≥ x and
S ≥ 2ab ensures y ≤ S/2 when a² > 2xb².
-/
namespace OMA.R_oeis_a230596_R2_H1_R1

private lemma construct {n x p a b v : ℕ}
    (hp : p.Prime) (h2 : p ≠ 2) (hpx : 8*x+1=p^2)
    (hx : 0 < x) (hxn : x ≤ n) (hb : 0 < b)
    (ha : 2*x*b^2 < a^2) (hs : 2*a*b ≤ n-x)
    (hv : (a^2+2*x*b^2)*x+a ≤ 2*x*b*(n-x))
    (eq : (a^2+2*x*b^2)*v = 2*x*b*(n-x)+a ∨
          (a^2+2*x*b^2)*v+a = 2*x*b*(n-x)) :
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2 := by
  let S := n-x
  have xv : x ≤ v := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2+2*x*b^2 by positivity)
    omega
  have av : 0 < a*v := Nat.mul_pos (by by_contra! h; simp [show a=0 by omega] at ha) (by omega)
  have y : x ≤ b*v := xv.trans (Nat.le_mul_of_pos_left v hb)
  have twice : 2*(b*v) ≤ S := by
    have up : (a^2+2*x*b^2)*v ≤ 2*x*b*S+a := by unfold S; omega
    have h₁ := Nat.mul_le_mul_left (2*b) up
    have h₂ := Nat.mul_le_mul_right S (show 2*x*b^2+1 ≤ a^2 from ha)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2+2*x*b^2 by positivity)
    change 2*a*b ≤ S at hs
    nlinarith only [h₁,h₂,hs]
  let z := S-b*v
  have ez : z+b*v = S := Nat.sub_add_cancel (by omega)
  have sn : S+x = n := Nat.sub_add_cancel hxn
  have yz : b*v ≤ z := by omega
  have es : x+b*v+z=n := by omega
  rcases eq with plus|minus
  · refine ⟨x,b*v,z,p,a*v-1,hx,y,yz,es,?_,hp,h2,hpx⟩
    change (a^2+2*x*b^2)*v = 2*x*b*S+a at plus
    rw [Nat.sub_add_cancel av]
    have h : (a*v-1)*(a*v) = 2*(x*(b*v)*z) := by
      nlinarith only [congrArg (fun w => w*v) plus, congrArg (fun w => 2*x*b*v*w) ez,
        congrArg (fun w => w*(a*v)) (Nat.sub_add_cancel av)]
    omega
  · refine ⟨x,b*v,z,p,a*v,hx,y,yz,es,?_,hp,h2,hpx⟩
    change (a^2+2*x*b^2)*v+a = 2*x*b*S at minus
    have h : a*v*(a*v+1) = 2*(x*(b*v)*z) := by
      nlinarith only [congrArg (fun w => w*v) minus, congrArg (fun w => 2*x*b*v*w) ez]
    omega

def H1 : Prop := ∀ n : ℕ, 100 ≤ n → n < 1024 → (8*n-15).Prime → (8*n+17).Prime →
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2

def H2 : Prop := ∀ n : ℕ, 1024 ≤ n → (8*n-15).Prime → (8*n+17).Prime →
    (∀ x p a b : ℕ, p.Prime → p ≠ 2 → 8*x+1=p^2 → 0 < x → x ≤ n → 0 < b →
      2*x*b^2 < a^2 → 2*a*b ≤ n-x → (a^2+2*x*b^2)*x+a ≤ 2*x*b*(n-x) →
      ¬ (a^2+2*x*b^2 ∣ 2*x*b*(n-x)+a ∨ a^2+2*x*b^2 ∣ 2*x*b*(n-x)-a)) →
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2

theorem main : H1 → H2 → OMA.R_oeis_a230596_R2.H1 := by
  intro small rest n hn h₁ h₂
  by_cases h : n < 1024
  · exact small n hn h h₁ h₂
  by_contra bad
  apply bad
  refine rest n (by omega) h₁ h₂ ?_
  intro x p a b hp h2 hpx hx hxn hb ha hs hv div
  rcases div with ⟨v,hv'⟩|⟨v,hv'⟩
  · exact bad (construct hp h2 hpx hx hxn hb ha hs hv (v := v) (.inl hv'.symm))
  · exact bad (construct hp h2 hpx hx hxn hb ha hs hv (v := v) (.inr (by omega)))

end OMA.R_oeis_a230596_R2_H1_R1
