import OMAStatements.S_mo_120435
open OMA.S_mo_120435 Matrix
open scoped BigOperators Matrix
private lemma derivNorm {n : ℕ} (u : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s => u s i) (v i) t) :
    HasDerivAt (fun s => normSquared (u s)) (2 * (u t ⬝ᵥ v)) t := by
  unfold normSquared dotProduct
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  simpa [mul_assoc] using (h i).fun_pow 2

private lemma decay (f : ℝ → ℝ) (r : ℝ)
    (h : ∀ x, 0 ≤ x → ∃ v, HasDerivAt f v x ∧ v + r*f x ≤ 0)
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 * Real.exp (-r*t) := by
  let g := fun x => f x * Real.exp (r*x)
  have hg (x : ℝ) (hx : 0 ≤ x) : DifferentiableAt ℝ g x ∧ deriv g x ≤ 0 := by
    obtain ⟨v, hv, he⟩ := h x hx
    have hd := hv.fun_mul (((hasDerivAt_id' x).const_mul r).exp)
    refine ⟨hd.differentiableAt, ?_⟩
    unfold g
    rw [hd.deriv]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg he (Real.exp_pos (r*x)).le]
  have anti : AntitoneOn g (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (hg x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hg x (interior_subset hx)).2)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa [g] using anti (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (show t ∈ Set.Ici 0 from ht) ht
private lemma dissipate (side : Heating) {ra c x y w : ℝ}
    (hr : 0 < ra) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : w^2 ≤ c*(x*y)) :
    -x+ra*w+ra*(-y+side.sign*w) ≤ -margin side ra c * (x+ra*y) := by
  cases side with
  | top => simp only [margin, Heating.sign]; linarith
  | bottom =>
    let s := Real.sqrt (ra*c)
    have eq : s^2 = ra*c := Real.sq_sqrt (by positivity)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have he : (2*ra*w)^2 ≤ (s*(x+ra*y))^2 := by
      rw [mul_pow s, eq]
      nlinarith only [mul_nonneg (mul_nonneg hr.le hc) (sq_nonneg (x-ra*y)),
        mul_le_mul_of_nonneg_left hw (sq_nonneg (2*ra))]
    have le : 2*ra*w ≤ s*(x+ra*y) := by
      nlinarith only [he, show 0 ≤ s*(x+ra*y) by positivity]
    simp only [margin, Heating.sign]
    unfold s at le
    linarith

private lemma transportBound {p r x y w : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : w^2 ≤ x*y) :
    |w| ≤ 2 * Real.sqrt (p/r) * (x/(2*p) + r*y/2) := by
  have h : (2 * Real.sqrt (p/r) * (x/(2*p) + r*y/2))^2 ≥ x*y := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith only [sq_nonneg (x-p*r*y)]
  have pos : 0 ≤ 2 * Real.sqrt (p/r) * (x/(2*p) + r*y/2) := by positivity
  nlinarith only [h, hw, sq_abs w, pos]

theorem OMA.solution : type_of% @OMA.S_mo_120435.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n side pr ra A D B u fu θ fθ h t
    obtain ⟨h₁, h₂, du, dt⟩ := h
    constructor
    · have hu := derivNorm u (pr • (-(A *ᵥ u t) + ra • (B *ᵥ θ t)) + fu t) t (du t)
      rw [dotProduct_add, h₁, dotProduct_smul, dotProduct_add, dotProduct_neg,
        dotProduct_smul, smul_eq_mul, smul_eq_mul] at hu
      unfold diffusion coupling
      convert hu using 1
      ring
    · have hθ := derivNorm θ (-(D *ᵥ θ t) + side.sign • (Bᵀ *ᵥ u t) + fθ t) t (dt t)
      rw [dotProduct_add, h₂, dotProduct_add, dotProduct_neg, dotProduct_smul,
        smul_eq_mul, mulVec_transpose, dotProduct_comm (θ t) (u t ᵥ* B), ← dotProduct_mulVec,
        add_zero] at hθ
      exact hθ
  · intro side p r u v c b hp hr hu hv hc stableSide
    let M := margin side r c
    have hm : 0 < M := by
      unfold M margin
      cases side with
      | top => norm_num
      | bottom =>
        change r*c < 1 at stableSide
        change 0 < 1 - Real.sqrt (r*c)
        nlinarith [Real.sq_sqrt (show 0 ≤ r*c by positivity)]
    let l := min (p*u) v
    have hl : 0 < l := lt_min (by positivity) hv
    let R := 2*M*l
    have hR : 0 < R := by unfold R; positivity
    let V := fun t => -b.kineticLoss t + r*b.transport t +
      r*(-b.thermalLoss t + side.sign*b.transport t)
    have control (t : ℝ) (ht : 0 ≤ t) :
        HasDerivAt b.energy (V t) t ∧ V t + R * b.energy t ≤ 0 := by
      constructor
      · have hd := ((b.kinetic_balance t ht).div_const (2*p)).add
          (((b.thermal_balance t ht).const_mul r).div_const 2)
        have eq : 2*p*(-b.kineticLoss t + r*b.transport t)/(2*p) +
            r*(2*(-b.thermalLoss t+side.sign*b.transport t))/2 = V t := by
          unfold V
          field_simp
        rw [eq] at hd
        exact hd
      have hx := b.kinetic_nonneg t ht
      have hy := b.thermal_nonneg t ht
      have ha := b.kinetic_coercive t ht
      have hb := b.thermal_coercive t ht
      have hdis : V t ≤ -M * (b.kineticLoss t+r*b.thermalLoss t) :=
        dissipate side hr hc ((mul_nonneg hu.le hx).trans ha)
          ((mul_nonneg hv.le hy).trans hb) (b.transport_loss_bound t ht)
      have bound : 2*l*b.energy t ≤ b.kineticLoss t+r*b.thermalLoss t := by
        have h₁ := mul_le_mul_of_nonneg_right (show l ≤ p*u from min_le_left _ _) hx
        have h₂ := mul_le_mul_of_nonneg_right (show l ≤ v from min_le_right _ _) hy
        unfold EnergyBalance.energy
        field_simp
        nlinarith only [h₁, mul_le_mul_of_nonneg_left ha hp.le,
          mul_le_mul_of_nonneg_left (h₂.trans hb) (mul_pos hp hr).le]
      unfold R
      nlinarith only [hdis, mul_le_mul_of_nonneg_left bound hm.le]
    have de := decay b.energy R (fun t ht => ⟨V t, control t ht⟩)
    refine ⟨hR, de, ?_, ?_⟩
    · intro t ht
      have hb := transportBound hp hr (b.kinetic_nonneg t ht) (b.thermal_nonneg t ht)
        (b.transport_energy_bound t ht)
      have he : |b.nu t - 1| = |b.transport t| := by
        unfold EnergyBalance.nu
        rw [add_sub_cancel_left, abs_mul]
        have one : |side.sign| = 1 := by cases side <;> simp [Heating.sign]
        rw [one, one_mul]
      rw [he, mul_assoc (2 * Real.sqrt (p/r))]
      exact hb.trans (mul_le_mul_of_nonneg_left (de t ht) (by positivity))
    · intro t ht dk dt
      obtain ⟨hd, he⟩ := control t ht
      have hz : HasDerivAt b.energy 0 t := by
        have h := (dk.div_const (2*p)).add ((dt.const_mul r).div_const 2)
        rw [mul_zero, zero_div, zero_div, add_zero] at h
        exact h
      rw [hd.unique hz, zero_add] at he
      have le := nonpos_of_mul_nonpos_right he hR
      unfold EnergyBalance.energy at le
      have hx := b.kinetic_nonneg t ht
      have hy := b.thermal_nonneg t ht
      have k : b.kinetic t = 0 := by
        by_contra! h
        have : 0 < b.kinetic t := lt_of_le_of_ne hx (Ne.symm h)
        exact (not_lt_of_ge le) (by positivity)
      have th : b.thermal t = 0 := by
        by_contra! h
        have : 0 < b.thermal t := lt_of_le_of_ne hy (Ne.symm h)
        exact (not_lt_of_ge le) (by positivity)
      have hw := b.transport_energy_bound t ht
      rw [k, zero_mul] at hw
      have w : b.transport t = 0 := by nlinarith
      exact ⟨k, th, by simp [EnergyBalance.nu, w]⟩
  · intro h k b r x y hh hk hb hr
    have pos : 0 < h/k+b+r := by positivity
    let q := (x-y)/(h/k+b+r)
    refine ⟨x-b*q, y+r*q, q, ⟨rfl,rfl,?_⟩, ?_⟩
    · have eq : q*(h/k+b+r) = x-y := div_mul_cancel₀ _ pos.ne'
      field_simp
      field_simp at eq
      linarith
    · rintro _ _ z ⟨rfl,rfl,hz⟩
      apply (eq_div_iff pos.ne').2
      field_simp at hz ⊢
      linarith
  · intro h k x y hh hk hxy
    have ne : x-y ≠ 0 := sub_ne_zero.mpr hxy.ne
    refine ⟨x,y,k/h*(x-y),x-(h/k)*(k/(2*h)*(x-y)),y,k/(2*h)*(x-y),
      ⟨by ring,by ring,rfl⟩,⟨rfl,by ring,?_⟩,?_,?_,?_⟩
    · field_simp
      ring
    · field_simp
    · field_simp
    · rw [mul_div_cancel_right₀ _ ne, mul_div_cancel_right₀ _ ne]
      exact div_lt_div_of_pos_left hk hh (by linarith)
  · intro pr hp
    unfold cylinderThreshold heightRayleigh
    have hpi : Real.pi^2 < (4:ℝ)^2 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hbound : (Real.pi^2 * (1+1/(7/100)^2))^2 < ((4:ℝ)^2 * (1+1/(7/100)^2))^2 := by
      gcongr
    apply hbound.trans_le
    norm_num
    linarith
