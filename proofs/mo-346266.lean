import OMAStatements.S_mo_346266
import Mathlib

open OMA.S_mo_346266

/- The universal quantifier includes type A₁. Its simple representation
is projective, but every positive inverse translate is zero. -/
namespace IsolatedVertex

private abbrev Q : QuiverData 1 := fun _ _ => 0
private abbrev V := Rep ℚ Q
private def atDim (d : ℕ) : V := ⟨fun _ => d, fun a => Fin.elim0 a⟩

private def zeroExt (X Y : V) : ExtFunctional X Y := ⟨0,fun _ => rfl⟩
private theorem vanishes {X Y : V} (l : ExtFunctional X Y) (e : ArrowMaps X Y) :
    l.val e = 0 := by
  have eq : e = 0 := by funext i j a; exact Fin.elim0 a
  rw [eq,map_zero]

private theorem projective : Preprojective (atDim 1) := by
  have sub (i : Fin 1) : Subsingleton ((atDim 0).space i) := by
    change Subsingleton (Fin 0 → ℚ)
    infer_instance
  refine ⟨1,atDim 0,⟨atDim 1,rfl,zeroExt _ _,?_⟩,sub⟩
  intro Z l
  refine ⟨⟨fun _ => 0,fun a => Fin.elim0 a⟩,fun e => (vanishes _ _).trans (vanishes l e).symm,?_⟩
  rintro ⟨f,h⟩ _
  have eq : f = fun _ => 0 := by
    funext i
    apply LinearMap.ext
    intro x
    exact (sub i).elim _ _
  subst f
  rfl

private theorem inverse_zero {X Y : V} (h : InvTau X Y) (i : Fin 1) (v : Y.space i) :
    v = 0 := by
  obtain ⟨l,u⟩ := h
  let f : Hom Y Y := ⟨fun _ => LinearMap.id,fun a => Fin.elim0 a⟩
  let z : Hom Y Y := ⟨fun _ => 0,fun a => Fin.elim0 a⟩
  have eq : f = z := (u Y (zeroExt _ _)).unique
    (fun _ => vanishes l _) (fun _ => vanishes l _)
  exact congrArg (fun m : Hom Y Y => m.vertex i v) eq

theorem contradiction (h : ∀ r : ℕ, ∃ (s : ℕ) (P' Y : V),
    r ≤ s ∧ Preprojective P' ∧ Iterates InvTau s P' Y ∧
    ∃ f : Hom (atDim 1) Y, ∀ i, Function.Injective (f.vertex i)) : False := by
  obtain ⟨s,X,Y,hs,_,it,f,inj⟩ := h 1
  cases s with
  | zero => omega
  | succ n =>
    obtain ⟨Z,_,last⟩ := it
    let v : (atDim 1).space 0 := fun _ => 1
    have eq : v = 0 := inj 0 ((inverse_zero last _ _).trans (map_zero (f.vertex 0)).symm)
    exact one_ne_zero (α := ℚ) (congrFun eq (0 : Fin 1))

theorem isolated_acyclic : Acyclic Q := by
  intro i h
  cases h with
  | single e => exact Nat.lt_irrefl 0 e
  | tail _ e => exact Nat.lt_irrefl 0 e

end IsolatedVertex
open IsolatedVertex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346266.main) := by
  intro h
  exact IsolatedVertex.contradiction (h ℚ 1 Q isolated_acyclic (atDim 1) projective)
