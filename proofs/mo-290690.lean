import OMAStatements.S_mo_290690
import Mathlib

open OMA.S_mo_290690 Filter Topology

/- The planes x + t y = 1 miss the divisor x = 0 exactly at t = 0.
Otherwise their intersection contains the line (0,1/t,z). -/
private def planeParam (t : ℂ) : Coordinates :=
  fun i => if i = 0 then t else if i = 1 then 0 else 1

private theorem special : planeParam 0 ∈ goodCycles := by
  rintro ⟨p,_,h⟩
  obtain ⟨m,n⟩ := h (Set.mem_range_self (f := p) 0)
  change p 0 0 = 0 at n
  simp [support,planeParam,n] at m

private theorem general (t : ℂ) (ht : t ≠ 0) : planeParam t ∈ goodCyclesᶜ := by
  let u : Coordinates := ![0,t⁻¹,0]
  let v : Coordinates := ![0,t⁻¹,1]
  have ne : u ≠ v := by
    intro h
    simpa [u,v] using congrFun h 2
  intro h
  apply h
  refine ⟨![u,v],affineIndependent_of_ne ℂ ne,?_⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i <;> simp [support,divisor,planeParam,u,v,ht]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290690.main) := by
  rintro ⟨E,hE⟩
  apply (show planeParam 0 ∉ goodCyclesᶜ from fun h => h special)
  rw [hE]
  intro f hf
  have cp : Continuous planeParam := by
    apply continuous_pi
    intro i
    unfold planeParam
    split_ifs <;> fun_prop
  have c : Continuous (fun t => MvPolynomial.eval (planeParam t) f) :=
    (MvPolynomial.continuous_eval f).comp cp
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (planeParam t) f = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have m := general t ht
    rw [hE] at m
    exact m f hf
  exact tendsto_nhds_unique (c.continuousAt.continuousWithinAt (s := {0}ᶜ))
    (tendsto_const_nhds.congr' (ev.mono fun _ h => h.symm))
