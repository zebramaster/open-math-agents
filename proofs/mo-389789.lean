import OMAStatements.S_mo_389789
import Mathlib

-- Source: MathOverflow 389789.
-- Use transitivity on Galois fibers and uniqueness of pointed morphisms.

open CategoryTheory CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_389789.main := by
  intro C _ _ F _
  classical
  have extPoint {X Y : C} [IsGalois X] [IsGalois Y]
      (x : F.obj X) (f g : X ⟶ Y)
      (h : F.map f x = F.map g x) : f = g := by
    exact evaluation_injective_of_isConnected F X Y x h
  have liftAut {A B : PointedGaloisObject F}
      (f : A ⟶ B) (σ : Aut A.obj) :
      ∃ τ : Aut B.obj, f.val ≫ τ.hom = σ.hom ≫ f.val := by
    obtain ⟨τ, hτ⟩ :
        ∃ τ : Aut B.obj,
          τ • (F.map f.val A.pt) = F.map f.val (F.map σ.hom A.pt) :=
      MulAction.exists_smul_eq (Aut B.obj) _ _
    refine ⟨τ, extPoint A.pt _ _ ?_⟩
    rw [F.map_comp, F.map_comp]
    exact hτ
  have cancelAut {A B : PointedGaloisObject F}
      (f : A ⟶ B) (τ υ : Aut B.obj)
      (h : f.val ≫ τ.hom = f.val ≫ υ.hom) : τ = υ := by
    apply Iso.ext
    apply extPoint (F.map f.val A.pt)
    have e := congrArg (fun k : A.obj ⟶ B.obj => F.map k A.pt) h
    change F.map (f.val ≫ τ.hom) A.pt =
      F.map (f.val ≫ υ.hom) A.pt at e
    rw [F.map_comp, F.map_comp] at e
    exact e
  let t {A B : PointedGaloisObject F} (f : A ⟶ B)
      (σ : Aut A.obj) : Aut B.obj :=
    Classical.choose (liftAut f σ)
  have comm {A B : PointedGaloisObject F}
      (f : A ⟶ B) (σ : Aut A.obj) :
      f.val ≫ (t f σ).hom = σ.hom ≫ f.val :=
    Classical.choose_spec (liftAut f σ)
  let transition {A B : PointedGaloisObject F} (f : A ⟶ B) :
      Aut A.obj →* Aut B.obj :=
    { toFun := t f
      map_one' := by
        apply cancelAut f
        rw [comm]
        change (𝟙 A.obj) ≫ f.val = f.val ≫ (𝟙 B.obj)
        simp
      map_mul' := by
        intro σ ρ
        apply cancelAut f
        rw [comm]
        change (ρ.hom ≫ σ.hom) ≫ f.val =
          f.val ≫ ((t f ρ).hom ≫ (t f σ).hom)
        rw [Category.assoc ρ.hom σ.hom f.val, ← comm f σ,
          ← Category.assoc ρ.hom f.val, ← comm f ρ,
          Category.assoc] }
  refine ⟨@transition, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A B f σ
    exact comm f σ
  · intro A
    apply MonoidHom.ext
    intro σ
    change t (𝟙 A) σ = σ
    apply cancelAut (𝟙 A)
    rw [comm]
    change σ.hom ≫ (𝟙 A.obj) = (𝟙 A.obj) ≫ σ.hom
    simp
  · intro A B D f g
    apply MonoidHom.ext
    intro σ
    change t (f ≫ g) σ = t g (t f σ)
    apply cancelAut (f ≫ g)
    rw [comm]
    change σ.hom ≫ (f.val ≫ g.val) =
      (f.val ≫ g.val) ≫ (t g (t f σ)).hom
    rw [Category.assoc f.val, comm g (t f σ),
      ← Category.assoc f.val, comm f σ, Category.assoc]
  · intro other h
    funext A B f
    apply MonoidHom.ext
    intro σ
    apply cancelAut f
    exact (h.1 f σ).trans (comm f σ).symm
