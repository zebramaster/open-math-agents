import OMAStatements.S_mo_224756
import Mathlib

-- Source: https://mathoverflow.net/questions/224756
-- Transfer the inclusion of the two definable neighborhoods by elementarity.

open FirstOrder FirstOrder.Language
open scoped FirstOrder
open OMA.S_mo_224756

theorem OMA.solution : type_of% @OMA.S_mo_224756.main := by
  intro S i hi T n φ hTopologicalTheory hModelComplete
    K L instK instL modelK modelL fieldK fieldL topK topL
    hKRing hLRing hKBasis hLBasis e selected hSubfamily
    hCompatible hCanonical t ht c
  obtain ⟨g, hg⟩ := hModelComplete K L e
  obtain ⟨W, hW, htrace⟩ :=
    hCompatible.1 (neighborhood φ c) ⟨c, rfl⟩
  obtain ⟨d, hd⟩ := hCanonical W hW
  have htW := ht W hW
  rw [hd] at htrace htW
  have he : (⇑e : K → L) = ⇑g := (funext hg).symm
  rw [he] at htrace htW ⊢

  -- Express inclusion as a universally quantified implication.
  have transfer (α : Type) (p q : S.BoundedFormula α 1) (v : α → K)
      (h : ∀ x : K, p.Realize v (fun _ => x) →
        q.Realize v (fun _ => x)) :
      ∀ x : L, p.Realize (g ∘ v) (fun _ => x) →
        q.Realize (g ∘ v) (fun _ => x) := by
    let ψ : S.Formula α := (p.imp q).all
    have sem (A : Type _) [S.Structure A] (a : α → A) :
        ψ.Realize a ↔ ∀ x : A, p.Realize a (fun _ => x) →
          q.Realize a (fun _ => x) := by
      have hs (z : Fin 0 → A) (x : A) :
          (Fin.snoc z x : Fin 1 → A) = fun _ => x := by
        funext j
        have hj : j = Fin.last 0 := by
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [hj, Fin.snoc_last]
      change (∀ x : A, p.Realize a (Fin.snoc Fin.elim0 x) →
        q.Realize a (Fin.snoc Fin.elim0 x)) ↔ _
      simp only [hs]
    have hψ : ψ.Realize v := (sem K v).mpr h
    apply (sem L (g ∘ v)).mp
    exact (g.map_formula ψ v).mpr hψ

  -- Relabel only the free parameters, keeping the bounded variable.
  let liftφ (α : Type) (f : Fin n → α) : S.BoundedFormula α 1 :=
    φ.relabel (fun j => (Sum.inl (f j) : α ⊕ Fin 0))
  have lift_sem (A : Type _) [S.Structure A] (α : Type)
      (f : Fin n → α) (a : α → A) (x : A) :
      (liftφ α f).Realize a (fun _ => x) ↔
        φ.Realize (a ∘ f) (fun _ => x) := by
    unfold liftφ
    rw [BoundedFormula.realize_relabel]
    rfl

  -- First transfer membership at each individual point of K.
  have point (x : K) (hx : x ∈ neighborhood φ d) :
      g x ∈ neighborhood φ (g ∘ d) := by
    let α := Fin n ⊕ Unit
    let a : α → K := Sum.elim d (fun _ => x)
    let p : S.BoundedFormula α 1 :=
      BoundedFormula.equal (Term.var (Sum.inr 0))
        (Term.var (Sum.inl (Sum.inr ())))
    let q := liftφ α Sum.inl
    have h : ∀ y : K, p.Realize a (fun _ => y) →
        q.Realize a (fun _ => y) := by
      intro y hy
      change y = x at hy
      subst y
      exact (lift_sem K α Sum.inl a x).mpr hx
    have hl := transfer α p q a h (g x)
    have hp : p.Realize (g ∘ a) (fun _ => g x) := by
      change g x = g x
      rfl
    exact (lift_sem L α Sum.inl (g ∘ a) (g x)).mp (hl hp)

  have hinc : neighborhood φ d ⊆ neighborhood φ c := by
    intro x hx
    rw [← htrace]
    exact point x hx

  -- Put both parameter tuples into one free-variable assignment.
  let β := Fin n ⊕ Fin n
  let b : β → K := Sum.elim d c
  let P := liftφ β Sum.inl
  let Q := liftφ β Sum.inr
  have h : ∀ x : K, P.Realize b (fun _ => x) →
      Q.Realize b (fun _ => x) := by
    intro x hx
    apply (lift_sem K β Sum.inr b x).mpr
    exact hinc ((lift_sem K β Sum.inl b x).mp hx)
  have hl := transfer β P Q b h t
  apply (lift_sem L β Sum.inr (g ∘ b) t).mp
  apply hl
  exact (lift_sem L β Sum.inl (g ∘ b) t).mpr htW
