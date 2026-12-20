import OMAStatements.S_mo_206075

open Submodule

namespace OMA.FilteredPair206075

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- Keep the old vectors outside the chosen subspace while enlarging its basis.
Their span meets the subspace trivially, even after the enlargement. -/
private theorem enlarge (K Q : Submodule k V) {B T : Set V}
    (hBT : B ⊆ T) (hT : LinearIndepOn k id T) (hQ : T ⊆ Q)
    (hK : K ⊓ span k T = span k B) :
    ∃ C U : Set V, B ⊆ C ∧ T ⊆ U ∧ C ⊆ U ∧ LinearIndepOn k id U ∧
      span k C = K ⊓ Q ∧ span k U = Q := by
  have hb : B ⊆ (K ⊓ Q : Submodule k V) := by
    apply span_le.mp
    rw [← hK]
    exact inf_le_inf_left K (span_le.mpr hQ)
  obtain ⟨C, hC, hBC, hKC, liC⟩ :=
    exists_linearIndepOn_id_extension (hT.mono hBT) hb
  have sc : span k C = K ⊓ Q := le_antisymm (span_le.mpr hC) hKC
  have decomp : B ∪ (T \ B) = T := Set.union_sdiff_cancel hBT
  have hd : Disjoint B (T \ B) :=
    Set.disjoint_left.mpr fun _ h h' => h'.2 h
  obtain ⟨_, liD, hBD⟩ := (linearIndepOn_id_union_iff hd).mp
    (show LinearIndepOn k id (B ∪ (T \ B)) by rw [decomp]; exact hT)
  have hCD : Disjoint (span k C) (span k (T \ B)) := by
    rw [sc]
    apply Submodule.disjoint_def.mpr
    intro x hx hxD
    apply Submodule.disjoint_def.mp hBD x _ hxD
    rw [← hK]
    exact ⟨hx.1, span_mono Set.sdiff_subset hxD⟩
  have hU : C ∪ (T \ B) ⊆ (Q : Set V) :=
    Set.union_subset (fun _ hx => (hC hx).2) (fun _ hx => hQ hx.1)
  obtain ⟨U, hUQ, hCU, hQU, liU⟩ :=
    exists_linearIndepOn_id_extension (liC.id_union liD hCD) hU
  refine ⟨C, U, hBC, ?_, Set.Subset.trans Set.subset_union_left hCU, liU,
    sc, le_antisymm (span_le.mpr hUQ) hQU⟩
  have hTC := Set.union_subset_union_left (T \ B) hBC
  rw [decomp] at hTC
  exact hTC.trans hCU

private theorem adapted (K : Submodule k V) (F : ℕ → Submodule k V)
    (hm : Monotone F) (n : ℕ) :
    ∃ B T : Set V, B ⊆ T ∧ LinearIndepOn k id T ∧ span k B = K ⊓ F n ∧
      span k T = F n ∧ ∀ i ≤ n,
        K ⊓ F i ≤ span k (B ∩ (F i : Set V)) ∧ F i ≤ span k (T ∩ (F i : Set V)) := by
  induction n with
  | zero =>
    obtain ⟨B, T, _, _, hBT, hT, sb, st⟩ :=
      enlarge K (F 0) (Set.empty_subset ∅) (linearIndepOn_empty k id)
        (Set.empty_subset _) (by simp)
    refine ⟨B, T, hBT, hT, sb, st, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    have ht : T ⊆ (F 0 : Set V) := span_le.mp st.le
    rw [Set.inter_eq_self_of_subset_left (hBT.trans ht),
      Set.inter_eq_self_of_subset_left ht, sb, st]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨B, T, hBT, hT, sb, st, hs⟩ := ih
    obtain ⟨C, U, hBC, hTU, hCU, hU, sc, su⟩ := enlarge K (F (n+1)) hBT hT
      (span_le.mp (st.le.trans (hm (Nat.le_succ n)))) (by rw [st, sb])
    refine ⟨C, U, hCU, hU, sc, su, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hu : U ⊆ (F (n+1) : Set V) := span_le.mp su.le
      rw [Set.inter_eq_self_of_subset_left (hCU.trans hu),
        Set.inter_eq_self_of_subset_left hu, sc, su]
      exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨h1, h2⟩ := hs i (Nat.le_of_lt_succ hlt)
      exact ⟨h1.trans (span_mono (Set.inter_subset_inter_left _ hBC)),
        h2.trans (span_mono (Set.inter_subset_inter_left _ hTU))⟩

end OMA.FilteredPair206075

theorem OMA.solution : type_of% @OMA.S_mo_206075.main := by
  intro k V W _ _ _ _ _ f F n hm hn
  obtain ⟨B, T, hBT, hT, sb, st, hs⟩ :=
    OMA.FilteredPair206075.adapted (LinearMap.ker f) F hm n
  rw [hn, inf_top_eq] at sb
  refine ⟨B, T, hBT, hT, sb, st.trans hn, ?_⟩
  intro i hi
  obtain ⟨hb, ht⟩ := hs i hi
  have h : B ⊆ (LinearMap.ker f : Set V) := span_le.mp sb.le
  exact ⟨le_antisymm (span_le.mpr fun _ hx => ⟨h hx.1, hx.2⟩) hb,
    le_antisymm (span_le.mpr Set.inter_subset_right) ht⟩
