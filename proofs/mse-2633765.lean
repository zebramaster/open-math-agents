import OMAStatements.S_mse_2633765

open Set Topology

namespace OMA.S_mse_2633765

/-- Each connected component gives only one value, even when the countable
image bound is known on different neighborhoods at different points. -/
private theorem eval_fixed {P M : Type*} [TopologicalSpace P] [LocallyConnectedSpace P]
    [MetricSpace M] (e : P → M) (he : Continuous e)
    (hc : ∀ p : P, ∃ U ∈ 𝓝 p, (e '' U).Countable)
    {p q : P} (hq : q ∈ connectedComponent p) : e q = e p := by
  have hopen : IsOpen {r | e r = e p} := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    obtain ⟨U, hU, hcount⟩ := hc r
    obtain ⟨V, hVU, hv, hrV, hconn⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance r U hU
    have hone : (e '' V).Subsingleton :=
      hcount.isTotallyDisconnected _ (image_mono hVU)
        (hconn.isPreconnected.image e he.continuousOn)
    refine Filter.mem_of_superset (hv.mem_nhds hrV) ?_
    intro s hs
    exact (hone (mem_image_of_mem e hs) (mem_image_of_mem e hrV)).trans hr
  have hcl : IsClopen {r | e r = e p} := ⟨isClosed_eq he continuous_const, hopen⟩
  exact isPreconnected_connectedComponent.subset_isClopen hcl
    ⟨p, mem_connectedComponent, rfl⟩ hq

/-- The pointwise version only needs a dense set of test points. -/
theorem discrete_of_dense_evaluations {B M P : Type*} [TopologicalSpace B] [MetricSpace M]
    [TopologicalSpace P] [LocallyConnectedSpace P]
    (F : P → C(B, M)) (hinj : Function.Injective F)
    (heval : ∀ b, Continuous (fun p => F p b))
    {s : Set B} (hd : Dense s)
    (hc : ∀ b ∈ s, ∀ p : P, ∃ U ∈ 𝓝 p, ((fun q => F q b) '' U).Countable) :
    DiscreteTopology P := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro p
  have hsingle : connectedComponent p = {p} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_connectedComponent, ?_⟩
    intro q hq
    apply hinj
    apply DFunLike.coe_injective
    apply Continuous.ext_on hd (F q).continuous (F p).continuous
    intro b hb
    exact eval_fixed _ (heval b) (hc b hb) hq
  rw [← hsingle]
  exact isOpen_connectedComponent

end OMA.S_mse_2633765

theorem OMA.solution : type_of% @OMA.S_mse_2633765.main := by
  intro B M P ι _ _ _ X _ F hinj heval c hd
  constructor
  · intro h
    refine ⟨inferInstance, ?_⟩
    intro i p
    exact ⟨{p}, (isOpen_discrete _).mem_nhds rfl, (Set.countable_singleton p).image _⟩
  · rintro ⟨hloc, hc⟩
    apply OMA.S_mse_2633765.discrete_of_dense_evaluations F hinj heval hd
    intro b hb p
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
    obtain ⟨x, rfl⟩ := hi
    obtain ⟨U, hU, hcount⟩ := hc i p
    refine ⟨U, hU, ?_⟩
    apply (hcount.image (fun f : C(X i, M) => f x)).mono
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(F q).comp (c i), ⟨q, hq, rfl⟩, rfl⟩
