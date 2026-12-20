import OMAStatements.S_mo_391620
import Mathlib

-- Source: MathOverflow 391620, global action-angle coordinates.
-- The overlap criterion uses the local form of Duistermaat's obstruction.

open OMA.S_mo_391620

theorem OMA.solution : type_of% @OMA.S_mo_391620.main := by
  classical
  constructor
  · intro n B M ι _ π _ hπ A
    constructor
    · rintro ⟨e, _, he⟩
      choose s hs hchart using he
      refine ⟨s, hs, ?_⟩
      intro i j x hi hj
      exact (hchart i x hi).symm.trans (hchart j x hj)
    · rintro ⟨s, hs, hover⟩
      choose k hk using A.cover
      let θ : M → Angles n := fun x =>
        (A.chart (k (π x)) ⟨x, hk (π x)⟩).2 -
          s (k (π x)) ⟨π x, hk (π x)⟩
      have hθ (i : ι) (x : M) (hi : π x ∈ A.patch i) :
          θ x = (A.chart i ⟨x, hi⟩).2 - s i ⟨π x, hi⟩ := by
        exact hover (k (π x)) i x (hk (π x)) hi
      let F : M → B × Angles n := fun x => (π x, θ x)
      have hlocal :
          ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
            (f : X → Y) (U : ι → Set X),
            (∀ i, IsOpen (U i)) →
            (∀ x, ∃ i, x ∈ U i) →
            (∀ i, Continuous (fun x : U i => f x.val)) →
            Continuous f := by
        intro X Y _ _ f U hopen hcover hcont
        rw [continuous_def]
        intro V hV
        rw [show f ⁻¹' V =
            ⋃ i, (Subtype.val : U i → X) ''
              ((fun x : U i => f x.val) ⁻¹' V) by
          ext x
          constructor
          · intro hx
            obtain ⟨i, hi⟩ := hcover x
            exact Set.mem_iUnion.mpr ⟨i, ⟨⟨x, hi⟩, hx, rfl⟩⟩
          · intro hx
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
            obtain ⟨y, hy, rfl⟩ := hi
            exact hy]
        exact isOpen_iUnion fun i =>
          (hopen i).isOpenMap_subtype_val _ (hV.preimage (hcont i))
      have hθcont : Continuous θ := by
        apply hlocal θ (fun i => π ⁻¹' A.patch i)
          (fun i => (A.isOpen_patch i).preimage hπ)
          (fun x => A.cover (π x))
        intro i
        let p : (π ⁻¹' A.patch i : Set M) → A.patch i :=
          fun x => ⟨π x.val, x.property⟩
        have hp : Continuous p :=
          (hπ.comp continuous_subtype_val).subtype_mk _
        have heq :
            (fun x : (π ⁻¹' A.patch i : Set M) => θ x.val) =
              fun x => (A.chart i x).2 - s i (p x) := by
          funext x
          exact hθ i x.val x.property
        rw [heq]
        exact (A.chart i).continuous.snd.sub ((hs i).1.comp hp)
      have hF : Continuous F := hπ.prodMk hθcont
      have hinj : Function.Injective F := by
        intro x y hxy
        have hb : π x = π y := congrArg Prod.fst hxy
        have ht : θ x = θ y := congrArg Prod.snd hxy
        obtain ⟨i, hi⟩ := A.cover (π x)
        have hj : π y ∈ A.patch i := hb ▸ hi
        have hp : (⟨π x, hi⟩ : A.patch i) = ⟨π y, hj⟩ :=
          Subtype.ext hb
        rw [hθ i x hi, hθ i y hj, hp] at ht
        have hc : A.chart i ⟨x, hi⟩ = A.chart i ⟨y, hj⟩ := by
          apply Prod.ext
          · apply Subtype.ext
            exact (A.chart_base i ⟨x, hi⟩).trans
              (hb.trans (A.chart_base i ⟨y, hj⟩).symm)
          · simpa using ht
        exact congrArg Subtype.val ((A.chart i).injective hc)
      let U : ι → Set (B × Angles n) :=
        fun i => Prod.fst ⁻¹' A.patch i
      let p : ∀ i, U i → A.patch i :=
        fun i z => ⟨z.val.1, z.property⟩
      let q : ∀ i, U i → A.patch i × Angles n :=
        fun i z => (p i z, z.val.2 + s i (p i z))
      let g : ∀ i, U i → M :=
        fun i z => ((A.chart i).symm (q i z)).val
      have hgcont (i : ι) : Continuous (g i) := by
        have hp : Continuous (p i) :=
          continuous_subtype_val.fst.subtype_mk _
        have hq : Continuous (q i) :=
          hp.prodMk (continuous_subtype_val.snd.add ((hs i).1.comp hp))
        exact continuous_subtype_val.comp
          ((A.chart i).symm.continuous.comp hq)
      have hg (i : ι) (z : U i) : F (g i z) = z.val := by
        let x := (A.chart i).symm (q i z)
        have hc : A.chart i x = q i z :=
          (A.chart i).apply_symm_apply _
        have hb : π x.val = z.val.1 := by
          rw [← A.chart_base i x, hc]
        have hp : (⟨π x.val, x.property⟩ : A.patch i) = p i z :=
          Subtype.ext hb
        change (π x.val, θ x.val) = z.val
        apply Prod.ext
        · exact hb
        · change θ x.val = z.val.2
          rw [hθ i x.val x.property, hp]
          change (A.chart i x).2 - s i (p i z) = z.val.2
          rw [hc]
          exact add_sub_cancel_right _ _
      let G : B × Angles n → M :=
        fun z => g (k z.1) ⟨z, hk z.1⟩
      have hFG (z : B × Angles n) : F (G z) = z :=
        hg (k z.1) ⟨z, hk z.1⟩
      have hGF (x : M) : G (F x) = x :=
        hinj (hFG (F x))
      have hG : Continuous G := by
        apply hlocal G U
          (fun i => (A.isOpen_patch i).preimage continuous_fst)
          (fun z => A.cover z.1)
        intro i
        have heq : (fun z : U i => G z.val) = g i := by
          funext z
          exact hinj ((hFG z.val).trans (hg i z).symm)
        rw [heq]
        exact hgcont i
      let e : M ≃ₜ (B × Angles n) :=
        { toFun := F
          invFun := G
          left_inv := hGF
          right_inv := hFG
          continuous_toFun := hF
          continuous_invFun := hG }
      refine ⟨e, fun _ => rfl, ?_⟩
      intro i
      exact ⟨s i, hs i, hθ i⟩
  · intro n hn B hopen hne hcompact
    have hc : IsCompact B := isCompact_iff_compactSpace.mpr hcompact
    have hclopen : IsClopen B := ⟨hc.isClosed, hopen⟩
    have hall : B = Set.univ := hclopen.eq_univ hne
    let i : Fin n := ⟨0, hn⟩
    have himage : (fun a : Actions n => a i) '' B = Set.univ := by
      rw [hall]
      ext r
      constructor
      · intro _
        exact Set.mem_univ _
      · intro _
        exact ⟨fun _ => r, Set.mem_univ _, rfl⟩
    have hr : IsCompact (Set.univ : Set ℝ) := by
      rw [← himage]
      exact hc.image (continuous_apply i)
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (isCompact_univ_iff.mp hr)
