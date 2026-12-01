import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H1_R1

/-!
Separate the finite triangulation with straight vertex-star charts from the
incidence constraints forced by a Euclidean three-manifold chart on the
realization. In the latter step one can work locally at an interior point of
an edge or triangle. The two tetrahedra at a triangle give its two link
vertices by deleting the common triangle.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H1_R1_H1_R1

open Geometry Set Topology

/-- Construct a finite geometric triangulation with affine charts on vertex stars. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    ∃ n : ℕ,
      let E := EuclideanSpace ℝ (Fin n)
      letI : DecidableEq E := Classical.decEq E
      ∃ K : SimplicialComplex ℝ E,
        let star (p : E) := {t | t ∈ K.faces ∧ {p} ∪ t ∈ K.faces}
        let carrier (faces : Set (Finset E)) := ⋃ t ∈ faces, convexHull ℝ (t : Set E)
        K.faces.Finite ∧
        (∀ p : E, {p} ∈ K.faces →
          ∃ f : E → EuclideanSpace ℝ (Fin 3),
            (∀ s ∈ star p, ∃ a : E →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3),
              EqOn f a (convexHull ℝ (s : Set E))) ∧
            InjOn f (carrier (star p)) ∧ (interior (f '' carrier (star p))).Nonempty) ∧
        Nonempty (M ≃ₜ K.space)

/-- In a finite triangulation of a boundaryless three-manifold every face lies
in a tetrahedron, edge links are connected, and every triangle has two incident tetrahedra. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let E := EuclideanSpace ℝ (Fin n)
    letI : DecidableEq E := Classical.decEq E
    ∀ (K : SimplicialComplex ℝ E) [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.space],
      let link (s : Finset E) := {t | t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}
      let carrier (faces : Set (Finset E)) := ⋃ t ∈ faces, convexHull ℝ (t : Set E)
      K.faces.Finite →
        (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) ∧
        (∀ t ∈ K.faces, t.card = 2 → IsConnected (carrier (link t))) ∧
        (∀ t ∈ K.faces, t.card = 3 →
          ({u : Finset E | u ∈ K.faces ∧ t ⊆ u ∧ u.card = 4} : Set (Finset E)).ncard = 2)

/-- Adding one vertex bijects a simplex's link vertices with its codimension-one cofaces. -/
lemma link_vertices_ncard {n : ℕ} (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (t : Finset (EuclideanSpace ℝ (Fin n))) :
    let E := EuclideanSpace ℝ (Fin n)
    letI : DecidableEq E := Classical.decEq E
    ({q : E | {q} ∈ K.faces ∧ Disjoint t {q} ∧ t ∪ {q} ∈ K.faces} : Set E).ncard =
      ({u : Finset E | u ∈ K.faces ∧ t ⊆ u ∧ u.card = t.card + 1} : Set (Finset E)).ncard := by
  classical
  letI : DecidableEq (EuclideanSpace ℝ (Fin n)) := Classical.decEq _
  dsimp only
  apply Set.ncard_congr (fun q _ => insert q t)
  · rintro q ⟨_, hd, hf⟩
    have hq : q ∉ t := Finset.disjoint_singleton_right.mp hd
    exact ⟨by simpa [Finset.union_comm] using hf, Finset.subset_insert _ _,
      Finset.card_insert_of_notMem hq⟩
  · rintro q r ⟨_, hq, _⟩ _ eq
    have h : q ∈ insert r t := eq ▸ Finset.mem_insert_self q t
    exact (Finset.mem_insert.mp h).resolve_right (Finset.disjoint_singleton_right.mp hq)
  · rintro u ⟨hu, htu, hcard⟩
    have hone : (u \ t).card = 1 := by rw [Finset.card_sdiff_of_subset htu, hcard]; omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
    have hdiff : q ∈ u \ t := hq.symm ▸ Finset.mem_singleton_self q
    obtain ⟨hqu, hqt⟩ := Finset.mem_sdiff.mp hdiff
    have hi : insert q t = u := by
      simpa [hq] using Finset.sdiff_union_of_subset htu
    refine ⟨q, ⟨K.down_closed hu (Finset.singleton_subset_iff.mpr hqu)
      (Finset.singleton_nonempty q), Finset.disjoint_singleton_right.mpr hqt, ?_⟩, hi⟩
    simpa [Finset.union_comm, hi] using hu

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H1_R1.H1 := by
  intro triangulate incidence M _ _ _ _ _ _
  obtain ⟨n, K, hfin, hstars, ⟨e⟩⟩ := triangulate M
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.space := e.chartedSpace
  obtain ⟨hpure, hedges, htriangles⟩ := incidence n K hfin
  refine ⟨n, K, hfin, hpure, hedges, ?_, hstars, ⟨e⟩⟩
  intro t ht hthree
  exact (link_vertices_ncard K t).trans (by simpa only [hthree] using htriangles t ht hthree)

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H1_R1_H1_R1
