import OMAStatements.S_mse_4945262

-- Credit: @zebramaster
open CategoryTheory CategoryTheory.Limits OMA.S_mse_4945262

namespace ProductObstruction
variable {C : Type*} [Category C] [Preadditive C]

/-- The tuple of generators has no common nonzero integer annihilator. -/
lemma survives (S : C) (X : ℕ → C) [HasProduct X]
    (cyclic : ∀ n, (S ⟶ X n) ≃+ ZMod (n+2)) :
    Nontrivial (rationalMaps S (∏ᶜ X)) := by
  let f : S ⟶ ∏ᶜ X := Pi.lift fun n => (cyclic n).symm 1
  refine ⟨⟨LocalizedModule.mk f 1, LocalizedModule.mk 0 1, ?_⟩⟩
  intro he
  obtain ⟨u,hu⟩ := LocalizedModule.mk_eq.mp he
  have hn : u.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp u.property
  have hz : u.val • f = 0 := by
    simpa only [one_smul, smul_zero, Submonoid.smul_def] using hu
  let n := u.val.natAbs
  have hp := congrArg (fun g : S ⟶ ∏ᶜ X => cyclic n (g ≫ Pi.π X n)) hz
  change cyclic n ((u.val • f) ≫ Pi.π X n) = cyclic n (0 ≫ Pi.π X n) at hp
  rw [Preadditive.zsmul_comp, map_zsmul, zero_comp, map_zero] at hp
  unfold f at hp
  rw [Pi.lift_π, AddEquiv.apply_symm_apply, zsmul_eq_mul, mul_one,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at hp
  have hle : n+2 ≤ n := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hp
  omega

lemma nonzero_maps (S Z : C) (h : Nontrivial (rationalMaps S Z)) :
    ¬ Subsingleton (S ⟶ Z) := by
  intro hs
  have hz (x : rationalMaps S Z) : x = 0 := by
    induction x using LocalizedModule.induction_on with
    | _ m s =>
      rw [hs.elim m 0, LocalizedModule.zero_mk]
  obtain ⟨x,y,hxy⟩ := h
  exact hxy ((hz x).trans (hz y).symm)

end ProductObstruction
open ProductObstruction

theorem OMA.solution : type_of% @OMA.S_mse_4945262.main := by
  intro C _ _ S X _ L cyclic acyclic rational
  have h := survives S X cyclic
  obtain ⟨i⟩ := rational (∏ᶜ X)
  have hn := nonzero_maps S (L.obj (∏ᶜ X)) i.injective.nontrivial
  have hrep : ¬ ∃ Y : C, ∀ Z : C, Nonempty ((Y ⟶ Z) ≃ (S ⟶ L.obj Z)) := by
    rintro ⟨Y,rep⟩
    obtain ⟨e⟩ := rep (∏ᶜ X)
    apply hn
    apply e.subsingleton_congr.mp
    refine ⟨fun f g => Pi.hom_ext f g ?_⟩
    intro n
    obtain ⟨en⟩ := rep (X n)
    exact en.injective ((acyclic n).eq_of_tgt _ _)
  refine ⟨h, fun hz => hn ⟨hz.eq_of_tgt⟩, hrep, ?_⟩
  intro hr
  exact hrep ⟨L.leftAdjoint.obj S, fun Z => ⟨(Adjunction.ofIsRightAdjoint L).homEquiv S Z⟩⟩
