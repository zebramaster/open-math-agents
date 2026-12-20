import OMAStatements.S_mo_224650
import Mathlib

-- Source: https://mathoverflow.net/questions/224650
-- The existential topology permits a discrete atlas with zero-dimensional model.

private theorem discreteBanachManifoldTopology (X : Type*) :
    OMA.S_mo_224650.HasBanachManifoldTopology X := by
  let : TopologicalSpace X := ⊥
  let : DiscreteTopology X := ⟨rfl⟩
  let E := Fin 0 → ℝ
  let chart : X → OpenPartialHomeomorph X E := fun x =>
    { toFun := fun _ => 0
      invFun := fun _ => x
      source := {x}
      target := Set.univ
      map_source' := by
        intro y hy
        exact Set.mem_univ _
      map_target' := by
        intro z hz
        exact Set.mem_singleton x
      left_inv' := by
        intro y hy
        exact (Set.mem_singleton_iff.mp hy).symm
      right_inv' := by
        intro z hz
        exact Subsingleton.elim _ _
      open_source := isOpen_discrete _
      open_target := isOpen_univ
      continuousOn_toFun := continuous_const.continuousOn
      continuousOn_invFun := continuous_const.continuousOn }
  let atlasStructure : ChartedSpace E X :=
    { atlas := Set.range chart
      chartAt := chart
      mem_chart_source := by
        intro x
        exact Set.mem_singleton x
      chart_mem_atlas := by
        intro x
        exact Set.mem_range_self x }
  exact ⟨⊥, E, inferInstance, ⟨inferInstance⟩, inferInstance,
    inferInstance, ⟨atlasStructure⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_224650.main := by
  intro d k H instH I M instM instT2 instCount instChart instSmooth
  exact discreteBanachManifoldTopology _
