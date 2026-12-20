import OMAStatements.S_mo_228310

-- Credit: @zebramaster

theorem OMA.solution : type_of% @OMA.S_mo_228310.main := by
  classical
  intro F V I _ _ _ _ _ P hcard hne hid horth
  have hex (i : I) : ∃ x, P i x ≠ 0 := by
    by_contra! h
    exact hne i (LinearMap.ext h)
  choose x hx using hex
  let v : I → V := fun i => P i (x i)
  -- Each projection extracts a single term of every linear combination.
  have extract (i : I) (c : I → F) :
      P i (∑ j, c j • v j) = c i • v i := by
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, show P i (v i) = v i from hid i (x i)]
    · intro j _ hji
      rw [map_smul, show P i (v j) = 0 from horth i j hji.symm (x j), smul_zero]
    · simp
  have hv : LinearIndependent F v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h := extract i c
    rw [hc, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_right (hx i)
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv hcard
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank' v hv hcard
  refine ⟨b, ?_⟩
  intro T hT i
  have fixed : P i (b i) = b i := by
    rw [hb]
    exact hid i (x i)
  refine ⟨b.repr (T (b i)) i, ?_⟩
  have h := extract i (fun j => b.repr (T (b i)) j)
  rw [← hb, b.sum_repr, hT, fixed] at h
  exact h
