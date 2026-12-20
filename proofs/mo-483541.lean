import OMAStatements.S_mo_483541
import Mathlib

-- MathOverflow 483541. Begin with one component and label all branches
-- by distinct finite coordinates. The bridge creates a second component.
namespace OMA.S_mo_483541

variable {m : ℕ}

private abbrev Branch (m : ℕ) := Option (Fin m) × Bool

private noncomputable def label (a : Branch m) : ℂ :=
  ((Fintype.equivFin (Branch m) a).val : ℂ)

private lemma label_inj : Function.Injective (label (m := m)) := by
  intro a b h
  apply (Fintype.equivFin (Branch m)).injective
  apply Fin.ext
  exact Nat.cast_injective (R := ℂ) h

private noncomputable def loops (m : ℕ) : Gluing 1 (Option (Fin m)) :=
  fun a => (0, some (label a))

private lemma loops_ss (m : ℕ) : Semistable (loops m) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro a b h
    exact label_inj (Option.some.inj (congrArg Prod.snd h))
  · intro i j
    rw [Subsingleton.elim i j]
  · intro i
    refine ⟨(none, false), (none, true), ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    simp

private noncomputable def expanded (m : ℕ) := insertBridge (loops m)

-- Decode each surviving point on the original component by its old label.
private lemma label_eq (a b : Branch m) : label a = label b ↔ a = b :=
  label_inj.eq_iff

private lemma expanded_inj (m : ℕ) : Function.Injective (expanded m) := by
  rintro ⟨(_ | _ | a), b⟩ ⟨(_ | _ | c), d⟩ <;>
    cases b <;> cases d <;>
    simp [expanded, insertBridge, oldPoint, loops, label_eq, Fin.ext_iff]

private lemma forward_edge (m : ℕ) : Adjacent (expanded m) 0 1 := by
  exact ⟨some none, false, rfl, rfl⟩

private lemma reverse_edge (m : ℕ) : Adjacent (expanded m) 1 0 := by
  exact ⟨some none, true, rfl, rfl⟩

private lemma connected (m : ℕ) (i j : Fin 2) :
    Relation.ReflTransGen (Adjacent (expanded m)) i j := by
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (forward_edge m)
  · exact Relation.ReflTransGen.single (reverse_edge m)
  · exact Relation.ReflTransGen.refl

private lemma expanded_ss (m : ℕ) : Semistable (expanded m) := by
  refine ⟨by decide, expanded_inj m, connected m, ?_⟩
  intro i
  fin_cases i
  · refine ⟨(some none, false), (none, false), ?_, rfl, rfl⟩
    simp
  · refine ⟨(some none, true), (none, true), ?_, rfl, rfl⟩
    simp

-- The only new branch coordinates on the bridge are zero and infinity.
private lemma mark_free (m : ℕ) : IsSmooth (expanded m) (bridgeMark 1) := by
  rintro ⟨(_ | _ | a), b⟩ <;> cases b <;>
    simp [expanded, insertBridge, oldPoint, loops, bridgeMark]

private lemma genus_loops (m : ℕ) : genus (loops m) = (m : ℤ) + 1 := by
  simp [genus]

private lemma genus_expanded (m : ℕ) : genus (expanded m) = (m : ℤ) + 1 := by
  simp [genus]
  omega

private lemma different_components : ¬ Nonempty (Fin 1 ≃ Fin 2) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e
  simp at h

end OMA.S_mo_483541

open OMA.S_mo_483541

theorem OMA.solution : type_of% @OMA.S_mo_483541.main := by
  intro g hg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  refine ⟨1, m, loops m, expanded m, loops_ss m, expanded_ss m,
    ?_, ?_, different_components, rfl, mark_free m⟩
  · rw [genus_loops, Nat.cast_succ]
  · rw [genus_expanded, Nat.cast_succ]
