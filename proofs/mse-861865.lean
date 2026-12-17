import OMAStatements.S_mse_861865

-- Credit: @zebramaster
open Finset OMA.S_mse_861865
namespace Guards

lemma third (a b : Fin 3) : ∃ d : Fin 3, a ≠ d ∧ b ≠ d := by
  revert a b
  decide

lemma colored {n : ℕ} {F : Faces} (h : Built n F) :
    ∃ c : ℕ → Fin 3, ∀ T ∈ F, T ⊆ range n ∧ T.card = 3 ∧ T.image c = univ := by
  induction h with
  | start =>
    refine ⟨fun i => ⟨i%3, by omega⟩, ?_⟩
    intro T ht
    rw [mem_singleton] at ht
    subst T
    decide
  | @attach n F _ T ht a b ha hb hne ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨hs,hsize,hi⟩ := hc T ht
    have han := (mem_range.mp (hs ha)).ne
    have hbn := (mem_range.mp (hs hb)).ne
    have hab : c a ≠ c b := by
      have hin : Set.InjOn c T := card_image_iff.mp (by rw [hi,hsize]; simp)
      exact fun he => hne (hin ha hb he)
    obtain ⟨d,had,hbd⟩ := third (c a) (c b)
    refine ⟨Function.update c n d, ?_⟩
    intro U hu
    rcases mem_insert.mp hu with rfl|hold
    · refine ⟨?_, ?_, ?_⟩
      · simp only [insert_subset_iff, singleton_subset_iff, mem_range]
        have := mem_range.mp (hs ha)
        have := mem_range.mp (hs hb)
        omega
      · simp [hne,han,hbn]
      · apply (card_eq_iff_eq_univ _).mp
        simp [Function.update_of_ne han, Function.update_of_ne hbn,hab,had,hbd]
    · obtain ⟨hu',hsz,hfull⟩ := hc U hold
      refine ⟨hu'.trans (range_mono (by omega)),hsz,?_⟩
      rw [← hfull]
      exact image_congr fun i hi => Function.update_of_ne (mem_range.mp (hu' hi)).ne _ _

lemma extremes (f : Fin 3 → ℕ) (n : ℕ) (h : n = ∑ i, f i) :
    ∃ i j, i ≠ j ∧ 3*f i ≤ n ∧ n ≤ 3*f j := by
  simp [Fin.sum_univ_succ] at h
  by_cases h0 : 3*f 0 ≤ n
  · by_cases h1 : n ≤ 3*f 1
    · exact ⟨0,1,by decide,h0,h1⟩
    · exact ⟨0,2,by decide,h0,by omega⟩
  · by_cases h1 : 3*f 1 ≤ n
    · exact ⟨1,0,by decide,h1,by omega⟩
    · exact ⟨2,0,by decide,by omega,by omega⟩

lemma upper (n : ℕ) (F : Faces) (h : Built n F) :
    ∃ A B : Finset ℕ, A ⊆ B ∧ B ⊆ range n ∧ covers 1 F A ∧ covers 2 F B ∧
      A.card ≤ n/3 ∧ B.card ≤ 2*n/3 := by
  obtain ⟨c,hc⟩ := colored h
  let f := fun i => ((range n).filter fun x => c x = i).card
  have hsum : n = ∑ i, f i := by
    simpa [f] using (card_eq_sum_card_fiberwise (s := range n) (t := univ)
      (f := c) (by intro x _; exact mem_univ _))
  obtain ⟨i,j,hij,hs,hl⟩ := extremes f n hsum
  refine ⟨(range n).filter fun x => c x = i, (range n).filter fun x => c x ≠ j,
    ?_, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hr,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hr,by rw [he]; exact hij⟩
  · intro T ht
    obtain ⟨hr,_,he⟩ := hc T ht
    obtain ⟨x,hx,hi⟩ := mem_image.mp (he.symm ▸ mem_univ i : i ∈ T.image c)
    exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hx,mem_filter.mpr ⟨hr hx,hi⟩⟩⟩
  · intro T ht
    obtain ⟨hr,_,he⟩ := hc T ht
    obtain ⟨d,hid,hjd⟩ := third i j
    obtain ⟨x,hx,hi⟩ := mem_image.mp (show i ∈ T.image c by rw [he]; simp)
    obtain ⟨y,hy,hd⟩ := mem_image.mp (show d ∈ T.image c by rw [he]; simp)
    apply one_lt_card.mpr
    exact ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨hr hx,by rw [hi]; exact hij⟩⟩,
      y,mem_inter.mpr ⟨hy,mem_filter.mpr ⟨hr hy,by rw [hd]; exact hjd.symm⟩⟩,
      fun hxy => hid (hi.symm.trans ((congrArg c hxy).trans hd))⟩
  · change f i ≤ n/3
    omega
  · have hh := card_filter_add_card_filter_not (s := range n) (fun x => c x = j)
    rw [card_range] at hh
    change f j + ((range n).filter fun x => c x ≠ j).card = n at hh
    omega

def window (i : ℕ) : Finset ℕ := {i,i+1,i+2}

lemma chain (n : ℕ) (hn : 3 ≤ n) :
    ∃ F, Built n F ∧ ∀ i, i+3 ≤ n → window i ∈ F := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨_, Built.start, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact mem_singleton_self _
  | succ n hn ih =>
    obtain ⟨F,hF,h⟩ := ih
    have ht := h (n-3) (by omega)
    have ha : n-2 ∈ window (n-3) := by simp [window]; omega
    have hb : n-1 ∈ window (n-3) := by simp [window]; omega
    refine ⟨_, Built.attach hF ht ha hb (by omega), ?_⟩
    intro i hi
    by_cases he : i+3 ≤ n
    · exact mem_insert_of_mem (h i he)
    · apply mem_insert.mpr
      left
      unfold window
      rw [show i+2 = n by omega, show i+1 = n-1 by omega, show i = n-2 by omega]

lemma lower (n k : ℕ) (hn : 3 ≤ n) (hk : k = 1 ∨ k = 2)
    (G : Finset ℕ) (h : ∀ i, i+3 ≤ n → k ≤ (window i ∩ G).card) :
    k*n/3 ≤ G.card := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    have ha := h 0 (by omega)
    have hb := card_le_card (inter_subset_right (s₁ := window 0) (s₂ := G))
    by_cases hs : n ≤ 4
    · rcases hk with rfl|rfl <;> omega
    by_cases hf : n = 5
    · have hc := h 2 (by omega)
      let A := window 0 ∩ G
      let B := window 2 ∩ G
      have hd : (A ∩ B).card ≤ 1 := by
        have hi : A ∩ B ⊆ window 0 ∩ window 2 := by
          intro x hx
          simp only [A,B,mem_inter] at hx
          exact mem_inter.mpr ⟨hx.1.1,hx.2.1⟩
        exact (card_le_card hi).trans (by decide)
      have he : (A ∪ B).card ≤ G.card := card_le_card
        (union_subset inter_subset_right inter_subset_right)
      have hu := card_union_add_card_inter A B
      change k ≤ A.card at ha
      change k ≤ B.card at hc
      rcases hk with rfl|rfl <;> omega
    let W := window (n-3)
    have hw : k ≤ (W ∩ G).card := h (n-3) (by omega)
    have hp : k*(n-3)/3 ≤ (G \ W).card := by
      apply ih (n-3) (by omega) (by omega)
      intro i hi
      apply le_trans (h i (by omega))
      apply card_le_card
      intro x hx
      simp only [mem_inter,mem_sdiff] at *
      refine ⟨hx.1,hx.2,?_⟩
      simp [W,window] at hx ⊢
      omega
    have he := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := W) (s₂ := G))
    have eq : G \ (W ∩ G) = G \ W := by ext; simp
    rw [eq] at he
    rcases hk with rfl|rfl <;> omega

end Guards
open Guards

theorem OMA.solution : type_of% @OMA.S_mse_861865.main := by
  refine ⟨upper, ?_⟩
  intro n hn
  obtain ⟨F,hF,h⟩ := chain n hn
  refine ⟨F,hF,?_,?_⟩
  · intro G hg
    simpa using lower n 1 hn (Or.inl rfl) G (fun i hi => hg _ (h i hi))
  · intro G hg
    exact lower n 2 hn (Or.inr rfl) G (fun i hi => hg _ (h i hi))
