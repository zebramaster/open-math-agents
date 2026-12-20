import OMAStatements.S_mo_353043
import Mathlib

-- Source: https://mathoverflow.net/questions/353043/gluing-berkovich-spaces
-- The argument uses the quotient topology and finite unions of closed overlaps.

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_353043.main := by
  intro ι X Y instX instY q hq A overlap
  classical
  have hopen (U : Set Y) :
      IsOpen U ↔ ∀ i, IsOpen ((q ∘ Sigma.mk i) ⁻¹' U) := by
    rw [← hq.isOpen_preimage, isOpen_sigma_iff]
    rfl
  have hclosed (F : Set Y) :
      IsClosed F ↔ ∀ i, IsClosed ((q ∘ Sigma.mk i) ⁻¹' F) := by
    rw [← isOpen_compl_iff, hopen]
    simp only [preimage_compl, isOpen_compl_iff]
  constructor
  · intro j
    exact hclosed (A j)
  · intro h x
    obtain ⟨⟨i, u⟩, hu⟩ := hq.surjective x
    have hxi : x ∈ A i := ⟨u, hu⟩
    rcases h with ho | ⟨hc, hf⟩
    · have hai : IsOpen (A i) := (hopen (A i)).2 (fun k => ho k i)
      refine ⟨{i}, Set.finite_singleton i, ?_, ?_⟩
      · intro j hj
        have hji : j = i := Set.mem_singleton_iff.mp hj
        subst j
        exact hxi
      · simpa using hai.mem_nhds hxi
    · let J : Set ι := {j | x ∈ A j}
      have hJ : J.Finite := by
        apply (hf i).subset
        intro j hj
        change (overlap i j).Nonempty
        refine ⟨u, ?_⟩
        change q ⟨i, u⟩ ∈ A j
        rw [hu]
        exact hj
      refine ⟨J, hJ, fun j hj => hj, ?_⟩
      -- Remove every chart that misses x to obtain an open neighborhood.
      let B : Set Y := ⋃ j ∈ Jᶜ, A j
      have hB : IsClosed B := by
        apply (hclosed B).2
        intro k
        let K : Set ι := {j | (overlap k j).Nonempty} ∩ Jᶜ
        have hK : K.Finite := (hf k).subset Set.inter_subset_left
        have heq :
            (q ∘ Sigma.mk k) ⁻¹' B = ⋃ j ∈ K, overlap k j := by
          ext v
          constructor
          · intro hv
            change (q ∘ Sigma.mk k) v ∈ ⋃ j ∈ Jᶜ, A j at hv
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
            obtain ⟨hjc, hvj⟩ := Set.mem_iUnion.mp hj
            have hv' : v ∈ overlap k j := hvj
            have hjK : j ∈ K := ⟨⟨v, hv'⟩, hjc⟩
            exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjK, hv'⟩⟩
          · intro hv
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
            obtain ⟨hjK, hvj⟩ := Set.mem_iUnion.mp hj
            change (q ∘ Sigma.mk k) v ∈ ⋃ j ∈ Jᶜ, A j
            exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjK.2, hvj⟩⟩
        rw [heq]
        exact hK.isClosed_biUnion (fun j _ => hc k j)
      have hxB : x ∈ Bᶜ := by
        intro hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hjc, hxj⟩ := Set.mem_iUnion.mp hj
        exact hjc hxj
      apply Filter.mem_of_superset (hB.isOpen_compl.mem_nhds hxB)
      intro y hy
      obtain ⟨⟨k, v⟩, hv⟩ := hq.surjective y
      have hyk : y ∈ A k := ⟨v, hv⟩
      have hkJ : k ∈ J := by
        by_contra hk
        apply hy
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hyk⟩⟩
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkJ, hyk⟩⟩
