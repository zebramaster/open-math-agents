import OMAStatements.S_mo_450746
import Mathlib

-- Source: https://mathoverflow.net/questions/450746
-- Totalize each partial operation using its first input as the default.

open FirstOrder
open OMA.S_mo_450746

theorem OMA.solution : type_of% @OMA.S_mo_450746.main := by
  intro ι ops
  let := graphStructure ops

  let f := fun (n : ℕ) (r : ι n) (xs : Fin (n + 1) → Ordinal) =>
    (ops n r xs).getD (xs 0)

  -- Evaluate the graph atom for an arbitrary bound assignment.
  have graph_realize :
      ∀ (n : ℕ) (r : ι n) (xs : Fin (n + 1) → Ordinal)
        (ys : Fin 1 → Ordinal),
        (graphFormula n r).Realize xs ys ↔
          ops n r xs = some (ys 0) := by
    intro n r xs ys

    let ts : Fin (n + 2) →
        (graphLanguage ι).Term (Fin (n + 1) ⊕ Fin 1) :=
      Fin.lastCases (.var (.inr 0)) (fun i => .var (.inl i))

    let v : Fin (n + 2) → Ordinal :=
      fun j => (ts j).realize (Sum.elim xs ys)

    -- The initial coordinates recover the free variables.
    have hv_init : Fin.init v = xs := by
      funext i
      change (ts i.castSucc).realize (Sum.elim xs ys) = xs i
      dsimp only [ts]
      rw [Fin.lastCases_castSucc]
      rfl

    -- The last coordinate recovers the bound variable.
    have hv_last : v (Fin.last (n + 1)) = ys 0 := by
      change (ts (Fin.last (n + 1))).realize (Sum.elim xs ys) = ys 0
      dsimp only [ts]
      rw [Fin.lastCases_last]
      rfl

    change
      (ops n r (Fin.init v) = some (v (Fin.last (n + 1)))) ↔
        ops n r xs = some (ys 0)
    rw [hv_init, hv_last]

  -- On the domain of a partial operation its totalization agrees with it.
  have f_defined :
      ∀ (n : ℕ) (r : ι n) (xs : Fin (n + 1) → Ordinal)
        (y : Ordinal),
        ops n r xs = some y → f n r xs = y := by
    intro n r xs y h
    change (ops n r xs).getD (xs 0) = y
    rw [h]
    rfl

  -- An undefined operation returns an existing input.
  have f_undefined :
      ∀ (n : ℕ) (r : ι n) (xs : Fin (n + 1) → Ordinal),
        ops n r xs = none → f n r xs = xs 0 := by
    intro n r xs h
    change (ops n r xs).getD (xs 0) = xs 0
    rw [h]
    rfl

  have atom :
      ∀ (n : ℕ) (r : ι n) (xs : Fin (n + 1) → Ordinal)
        (y : Ordinal),
        (graphFormula n r).Realize xs (fun _ => y) ↔
          ops n r xs = some y := by
    intro n r xs y
    exact graph_realize n r xs (fun _ => y)

  -- Every realized existential graph formula has the designated witness.
  have witness :
      ∀ (n : ℕ) (r : ι n) (xs : Fin (n + 1) → Ordinal),
        (graphFormula n r).ex.Realize xs Fin.elim0 →
          (graphFormula n r).Realize xs (fun _ => f n r xs) := by
    intro n r xs hex
    rw [FirstOrder.Language.BoundedFormula.realize_ex] at hex
    obtain ⟨y, hy⟩ := hex
    have hop := (graph_realize n r xs _).mp hy
    apply (atom n r xs (f n r xs)).mpr
    rw [f_defined n r xs _ hop]
    exact hop

  -- Positive arity ensures that the default preserves every closed set.
  have closed_iff :
      ∀ S : Set Ordinal, OpClosed ops S ↔
        ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S := by
    intro S
    constructor
    · intro hS n r xs hxs
      cases hop : ops n r xs with
      | none =>
        rw [f_undefined n r xs hop]
        exact hxs 0
      | some y =>
        rw [f_defined n r xs y hop]
        exact hS n r xs y hxs hop
    · intro hS n r xs y hxs hop
      have hf : f n r xs ∈ S := hS n r xs hxs
      rw [f_defined n r xs y hop] at hf
      exact hf

  -- Equal closure predicates give equal intersections over all generators.
  have closed_eq :
      OpClosed ops =
        (fun S : Set Ordinal =>
          ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S) := by
    funext S
    exact propext (closed_iff S)

  refine ⟨f, atom, witness, closed_iff, ?_⟩
  intro A
  exact congrArg (fun closed => hull closed A) closed_eq
