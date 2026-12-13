import OMAStatements.S_mse_821275

-- Credit: @zebramaster
-- Source: https://math.stackexchange.com/questions/821275
namespace OrdinalPosets
open OMA.S_mse_821275
universe u

section Stars
variable {n : ℕ}

/-- The first k components point outwards, all the others point inwards. -/
private def star (k : Fin n) (x y : Fin n × Fin 3) : Prop :=
  x = y ∨ (x.1 = y.1 ∧
    ((x.1 < k ∧ x.2 = 0 ∧ y.2 ≠ 0) ∨ (¬x.1 < k ∧ x.2 ≠ 0 ∧ y.2 = 0)))

private theorem partial_star (k : Fin n) : IsPartialOrder _ (star k) where
  refl _ := Or.inl rfl
  trans := by unfold star; grind
  antisymm := by unfold star; grind

private theorem comparable (i j : Fin n) (x y : Fin n × Fin 3) :
    star i x y ∨ star i y x → star j x y ∨ star j y x := by
  unfold star
  grind

private def Fork {α : Type} (r : α → α → Prop) (x : α) : Prop :=
  ∃ y z, r x y ∧ r x z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

private theorem fork_iff (k : Fin n) (x : Fin n × Fin 3) :
    Fork (star k) x ↔ x.1 < k ∧ x.2 = 0 := by
  constructor
  · rintro ⟨y,z,xy,xz,h1,h2,h3⟩
    have yz : y.1 = z.1 := (xy.resolve_left h1).1.symm.trans (xz.resolve_left h2).1
    by_cases h : x.1 < k
    · exact ⟨h, ((xy.resolve_left h1).2.resolve_right (fun t => t.1 h)).2.1⟩
    · have e1 := ((xy.resolve_left h1).2.resolve_left (fun t => h t.1)).2.2
      have e2 := ((xz.resolve_left h2).2.resolve_left (fun t => h t.1)).2.2
      exact (h3 (Prod.ext yz (e1.trans e2.symm))).elim
  · rintro ⟨h,e⟩
    refine ⟨(x.1,1),(x.1,2), .inr ⟨rfl,.inl ⟨h,e,by simp⟩⟩,
      .inr ⟨rfl,.inl ⟨h,e,by simp⟩⟩, ?_, ?_, ?_⟩
    · intro eq
      exact (by decide : (0 : Fin 3) ≠ 1) (e.symm.trans (congrArg Prod.snd eq))
    · intro eq
      exact (by decide : (0 : Fin 3) ≠ 2) (e.symm.trans (congrArg Prod.snd eq))
    · simp

private theorem index_le {i j : Fin n} (e : star i ≃r star j) : i ≤ j := by
  let f := fun a : Fin n => (e (a,0)).1
  have maps (a : Fin n) (ha : a < i) : f a < j ∧ (e (a,0)).2 = 0 := by
    obtain ⟨y,z,hy,hz,ne,ne',yz⟩ := (fork_iff i (a,0)).mpr ⟨ha,rfl⟩
    exact (fork_iff j _).mp ⟨e y,e z,e.map_rel_iff.mpr hy,e.map_rel_iff.mpr hz,
      e.injective.ne ne,e.injective.ne ne',e.injective.ne yz⟩
  have bound : (Finset.Iio i).card ≤ (Finset.Iio j).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      exact Finset.mem_Iio.mpr (maps a (Finset.mem_Iio.mp ha)).1
    · intro a ha b hb eq
      have same : e (a,0) = e (b,0) := Prod.ext eq
        ((maps a (Finset.mem_Iio.mp ha)).2.trans (maps b (Finset.mem_Iio.mp hb)).2.symm)
      exact congrArg Prod.fst (e.injective same)
  rw [Fin.card_Iio, Fin.card_Iio] at bound
  exact bound

theorem obstruction : ChainObstruction := by
  intro n
  refine ⟨star, partial_star, ?_, ?_⟩
  · intro i j S
    exact ⟨fun h x hx y hy => comparable i j x y (h x hx y hy),
      fun h x hx y hy => comparable j i x y (h x hx y hy)⟩
  · rintro i j ⟨e⟩
    exact le_antisymm (index_le e) (index_le e.symm)

end Stars

section Coding
variable {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}

private theorem pairing_exists : Nonempty Pairing.{u} := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mul_eq_self (Cardinal.aleph0_le_mk _)]

private def presentations (p : Pairing.{u}) (r : α → α → Prop) : Set (Set Ordinal.{u}) :=
  {C | Nonempty (r ≃r readOrder p C)}

private theorem exists_presentation (p : Pairing.{u}) (h : IsPartialOrder α r) :
    (presentations p r).Nonempty := by
  let label : α ↪ Ordinal.{u} :=
    ⟨Ordinal.typein WellOrderingRel, Ordinal.typein_injective WellOrderingRel⟩
  let C : Set Ordinal.{u} :=
    {z | ∃ x y : α, r x y ∧ p (label x, label y) = z}
  let f : α → carrier p C := fun x =>
    ⟨label x, x, x, h.refl x, rfl⟩
  have inj : Function.Injective f := fun _ _ eq => label.injective (congrArg Subtype.val eq)
  have surj : Function.Surjective f := by
    rintro ⟨z,x,y,_,eq⟩
    exact ⟨x,Subtype.ext (congrArg Prod.fst (p.injective eq))⟩
  refine ⟨C, ⟨⟨Equiv.ofBijective f ⟨inj,surj⟩, ?_⟩⟩⟩
  intro x y
  change (∃ a b : α, r a b ∧ p (label a,label b) = p (label x,label y)) ↔ r x y
  constructor
  · rintro ⟨a,b,hab,eq⟩
    have ax : a = x := label.injective (congrArg Prod.fst (p.injective eq))
    have by' : b = y := label.injective (congrArg Prod.snd (p.injective eq))
    rwa [← ax, ← by']
  · intro hxy
    exact ⟨x,y,hxy,rfl⟩

private theorem same_presentations (p : Pairing.{u}) (e : r ≃r s) :
    presentations p r = presentations p s := by
  ext C
  constructor
  · rintro ⟨f⟩
    exact ⟨e.symm.trans f⟩
  · rintro ⟨f⟩
    exact ⟨e.trans f⟩

/-- Choose from the entire set of presentations. Isomorphic orders give
literally equal sets to the choice function, even across carrier types. -/
theorem coding : OrdinalCoding.{u} := by
  obtain ⟨p⟩ := pairing_exists.{u}
  let pick : ∀ S : Set (Set Ordinal.{u}), S.Nonempty → Set Ordinal.{u} :=
    fun _ h => Classical.choose h
  let code := fun (A : Type u) (t : A → A → Prop) (h : IsPartialOrder A t) =>
    pick (presentations p t) (exists_presentation p h)
  have ok (A : Type u) (t : A → A → Prop) (h : IsPartialOrder A t) :
      Nonempty (t ≃r readOrder p (code A t h)) :=
    Classical.choose_spec (exists_presentation p h)
  refine ⟨p,code,ok,?_⟩
  intro A t ht B v hv
  constructor
  · intro eq
    have iso := ok A t ht
    rw [eq] at iso
    obtain ⟨f⟩ := iso
    obtain ⟨g⟩ := ok B v hv
    exact ⟨f.trans g.symm⟩
  · rintro ⟨e⟩
    have pick_eq (S T : Set (Set Ordinal.{u})) (hs : S.Nonempty) (ht' : T.Nonempty)
        (eq : S = T) : pick S hs = pick T ht' := by subst T; rfl
    exact pick_eq _ _ _ _ (same_presentations p e)

end Coding
end OrdinalPosets

theorem OMA.solution : type_of% @OMA.S_mse_821275.main :=
  ⟨OrdinalPosets.obstruction, OrdinalPosets.coding⟩
