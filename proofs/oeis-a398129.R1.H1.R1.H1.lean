import OMAReductions.R_oeis_a398129_R1_H1_R1

open Filter Topology

/-- A convergent subsequence of the padded walks stabilizes at each
fixed pair of coordinates, so even an arbitrary edge test survives. -/
theorem OMA.solution : OMA.R_oeis_a398129_R1_H1_R1.H1 := by
  intro E B s walks
  choose f start step using walks
  obtain ⟨g, φ, mono, lim⟩ := CompactSpace.tendsto_subseq f
  have fixed (i : ℕ) : ∀ᶠ k in atTop, f (φ k) i = g i := by
    have h := tendsto_pi_nhds.mp lim i
    have he : ∀ᶠ x in 𝓝 (g i), x = g i := by simp [nhds_discrete]
    exact h.eventually he
  refine ⟨fun i => (g i).val, ?_, fun i => ?_⟩
  · obtain ⟨k, hk⟩ := (fixed 0).exists
    dsimp only
    rw [← hk]
    exact start _
  · obtain ⟨k, ⟨h, h'⟩, hk⟩ :=
      (((fixed i).and (fixed (i+1))).and (eventually_gt_atTop i)).exists
    dsimp only
    rw [← h, ← h']
    exact step (φ k) i (lt_of_lt_of_le hk (mono.id_le k))
