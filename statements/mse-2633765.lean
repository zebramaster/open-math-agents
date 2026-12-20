import Mathlib

/-!
# Rigidity of classifying maps tested on a dense union of curves

Source: https://math.stackexchange.com/questions/2633765
Question by user61135 (CC BY-SA 3.0). Proposed criterion by @zebramaster.
Rigidity convention: Liu–Todorov–Yau–Zuo, arXiv:math/0308209, Definition 31.

The question asks for a sufficient condition. Here P is the space of distinct
classifying maps, B the base, M a metrized moduli target. Evaluation at every
base point is continuous. The maps c i can be maps from curves into B.
The test is local on P and its neighborhood may depend on both i and p.
Only the underlying topological data are needed. This does not assert that
any particular monodromy hypothesis implies the countability test.
-/

open Set Topology

namespace OMA.S_mse_2633765

theorem main :
    ∀ {B M P ι : Type*} [TopologicalSpace B] [MetricSpace M] [TopologicalSpace P]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (F : P → C(B, M)) (hinj : Function.Injective F)
    (heval : ∀ b, Continuous (fun p => F p b))
    (c : ∀ i, C(X i, B)) (_hd : Dense (⋃ i, Set.range (c i))),
    DiscreteTopology P ↔ LocallyConnectedSpace P ∧
      ∀ i, ∀ p : P, ∃ U ∈ 𝓝 p, ((fun q => (F q).comp (c i)) '' U).Countable := by
  sorry

end OMA.S_mse_2633765
