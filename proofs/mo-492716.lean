import OMAStatements.S_mo_492716
import Mathlib

-- Source: https://mathoverflow.net/questions/492716
-- Affine chart specialization and the universal property of the fiber.

open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_492716

universe u

private theorem chart_quotient_pushout
    {R S : Type u} [CommRing R] [CommRing S] {σ : Type}
    (g : R →+* S)
    (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial σ S))
    (h : Ideal.map (MvPolynomial.map g) I = J) :
    IsPushout
      (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C))
      (CommRingCat.ofHom g)
      (CommRingCat.ofHom (Ideal.quotientMap J (MvPolynomial.map g)
        (Ideal.map_le_iff_le_comap.mp h.le)))
      (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp MvPolynomial.C)) := by
  let s : MvPolynomial σ R →+* MvPolynomial σ S := MvPolynomial.map g
  let p := Ideal.Quotient.mk I
  let q := Ideal.Quotient.mk J
  let d := Ideal.quotientMap J s (Ideal.map_le_iff_le_comap.mp h.le)
  let α := CommRingCat.ofHom (p.comp MvPolynomial.C)
  let β := CommRingCat.ofHom g
  let γ := CommRingCat.ofHom d
  let δ := CommRingCat.ofHom (q.comp MvPolynomial.C)
  change IsPushout α β γ δ
  have hd (x : MvPolynomial σ R) : d (p x) = q (s x) := by
    rfl
  have w : α ≫ γ = β ≫ δ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change d (p (C x)) = q (C (g x))
    rw [hd]
    simp [s]
  have universal (t : PushoutCocone α β) :
      ∃ φ : CommRingCat.of (MvPolynomial σ S ⧸ J) ⟶ t.pt,
        γ ≫ φ = t.inl ∧ δ ≫ φ = t.inr ∧
        ∀ ψ : CommRingCat.of (MvPolynomial σ S ⧸ J) ⟶ t.pt,
          γ ≫ ψ = t.inl → δ ≫ ψ = t.inr → ψ = φ := by
    let A := t.inl.hom
    let B := t.inr.hom
    have compat (x : R) : A (p (C x)) = B (g x) := by
      exact congrArg (fun e : CommRingCat.of R ⟶ t.pt => e.hom x)
        t.condition
    let F : MvPolynomial σ S →+* t.pt :=
      eval₂Hom B (fun j => A (p (X j)))
    have hFC (x : S) : F (C x) = B x := by
      simp [F]
    have hFX (j : σ) : F (X j) = A (p (X j)) := by
      simp [F]
    have hFs : F.comp s = A.comp p := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply, s, MvPolynomial.map_C, hFC]
        exact (compat x).symm
      · intro j
        simp only [RingHom.comp_apply, s, MvPolynomial.map_X, hFX]
    have hFs' (x : MvPolynomial σ R) : F (s x) = A (p x) :=
      DFunLike.congr_fun hFs x
    have hk : J ≤ RingHom.ker F := by
      rw [← h, Ideal.map_le_iff_le_comap]
      intro x hx
      change F (s x) = 0
      rw [hFs']
      have hp : p x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [hp, map_zero]
    let D : (MvPolynomial σ S ⧸ J) →+* t.pt :=
      Ideal.Quotient.lift J F (fun x hx => hk hx)
    have hD (x : MvPolynomial σ S) : D (q x) = F x := by
      rfl
    refine ⟨CommRingCat.ofHom D, ?_, ?_, ?_⟩
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      change D (d (p y)) = A (p y)
      rw [hd, hD, hFs']
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change D (q (C x)) = B x
      rw [hD, hFC]
    · intro ψ h₁ h₂
      have hleft (x : MvPolynomial σ R ⧸ I) :
          ψ.hom (d x) = A x := by
        exact congrArg
          (fun e : CommRingCat.of (MvPolynomial σ R ⧸ I) ⟶ t.pt =>
            e.hom x) h₁
      have hright (x : S) : ψ.hom (q (C x)) = B x := by
        exact congrArg (fun e : CommRingCat.of S ⟶ t.pt => e.hom x) h₂
      have he : ψ.hom.comp q = F := by
        apply MvPolynomial.ringHom_ext
        · intro x
          rw [RingHom.comp_apply, hright, hFC]
        · intro j
          rw [RingHom.comp_apply, hFX, ← hleft, hd]
          simp [s]
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      change ψ.hom (q y) = D (q y)
      rw [hD]
      exact DFunLike.congr_fun he y
  choose lift hl hr hu using universal
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  exact PushoutCocone.IsColimit.mk _ lift hl hr hu

theorem OMA.solution : type_of% @OMA.S_mo_492716.main := by
  intro k L _ _ f r m N q b a i
  let I := universalIdeal b i
  let J := graphIdeal b f a i
  let g := pointMap f a
  let s : ChartRing i (Parameters k N q) →+* ChartRing i L :=
    MvPolynomial.map g
  have hgC (x : k) : g (C x) = f x := by
    simp [g, pointMap]
  have hgX (j : Fin N × Fin q) : g (X j) = a j := by
    simp [g, pointMap]
  have hsC (x : Parameters k N q) : s (C x) = C (g x) := by
    simp [s]
  have hsX (j : ChartVars i) : s (X j) = X j := by
    simp [s]
  have hdehom :
      s.comp (dehom (C : k →+* Parameters k N q) i) = dehom f i := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, dehom, MvPolynomial.eval₂Hom_C,
        hsC, hgC]
    · intro j
      by_cases hj : j = i
      · simp [dehom, hj]
      · simp [dehom, hj, hsX]
  have hdehom' (x : MvPolynomial (Fin (r + 1)) k) :
      s (dehom (C : k →+* Parameters k N q) i x) = dehom f i x :=
    DFunLike.congr_fun hdehom x
  have h : Ideal.map s I = J := by
    unfold I J universalIdeal graphIdeal
    rw [Ideal.map_span, ← Set.range_comp]
    apply congrArg (fun T : Set (ChartRing i L) => Ideal.span T)
    apply congrArg Set.range
    funext j
    simp only [Function.comp_apply, map_add, map_sum, map_mul,
      hsC, hgX, hdehom']
  refine ⟨h, ?_⟩
  have hp := chart_quotient_pushout g I J h
  exact hp.op.flip.map Scheme.Spec
