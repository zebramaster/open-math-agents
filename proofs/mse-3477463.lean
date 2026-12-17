import OMAStatements.S_mse_3477463

-- Credit: @zebramaster
open Filter Topology OMA.S_mse_3477463

namespace CollisionProof
noncomputable section

def line (e p : ℝ) : Branch := fun s => (s*e, s*p)

lemma velocity (e p s : ℝ) : HasDerivAt (line e p) (e,p) s := by
  have h := ((hasDerivAt_id' s).mul_const e).prodMk ((hasDerivAt_id' s).mul_const p)
  rw [one_mul, one_mul] at h
  exact h

lemma momentum (e p : ℝ) : mom (line e p) = fun _ => (e,p) :=
  funext fun s => (velocity e p s).deriv

lemma flight {e p : ℝ} (he : 0 < e) (hm : e^2 - p^2 = 1) : free (line e p) := by
  intro s
  rw [momentum]
  exact ⟨(velocity e p s).differentiableAt, he, hm, hasDerivAt_const _ _⟩

lemma meet {e p : ℝ} (he : 0 < e) (hp : 0 < p) (s t : ℝ) :
    line e p s = line e (-p) t ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    have ht : s*e = t*e := congrArg Prod.fst h
    have hx : s*p = t*(-p) := congrArg Prod.snd h
    have hst := mul_right_cancel₀ he.ne' ht
    subst t
    have hzero : s*p = 0 := by linarith
    have hs := (mul_eq_zero.mp hzero).resolve_right hp.ne'
    exact ⟨hs, hs⟩
  · rintro ⟨rfl,rfl⟩
    simp [line]

lemma clocks {e : ℝ} (he : 0 < e) (p q : ℝ) :
    test (line e p) (line e q) (line e p) id := by
  refine ⟨rfl, fun s t => ⟨fun h => mul_right_cancel₀ he.ne' h,
    fun h => congrArg (fun x => x*e) h⟩, ?_, ?_, 0, ?_⟩
  · intro s
    refine ⟨differentiableAt_id, ?_⟩
    simp [momentum, deriv_id', deriv_const']
  · simp only [momentum, deriv_const']
    exact tendsto_const_nhds
  · simp only [momentum, Function.comp_id, deriv_const']
    exact tendsto_const_nhds

end
end CollisionProof
open CollisionProof

theorem OMA.solution : type_of% @OMA.S_mse_3477463.main := by
  intro p hp
  let e := Real.sqrt (1+p^2)
  have he : 0 < e := by unfold e; positivity
  have hm : e^2 = 1+p^2 := Real.sq_sqrt (by positivity)
  have ha : free (line e p) := flight he (by linarith)
  have hb : free (line e (-p)) := flight he (by nlinarith)
  refine ⟨line e p, line e (-p), line e (-p), line e p, id, ?_,
    by rw [momentum], by rw [momentum], clocks he p (-p), clocks he (-p) p, ?_, ?_⟩
  · refine ⟨ha, hb, hb, ha, ?_, ?_, ?_, meet he hp, ?_, ?_, ?_, rfl, rfl⟩
    · simp [line]
    · simp [line]
    · simp [line]
    · intro s t
      rw [eq_comm, meet he hp, and_comm]
    · intro s
      exact add_comm _ _
    · rw [momentum, momentum]
      intro h
      have hneg : p = -p := congrArg Prod.snd h
      linarith
  · simp [deriv_id']
  · simp only [deriv_id', inv_one]
    intro h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
