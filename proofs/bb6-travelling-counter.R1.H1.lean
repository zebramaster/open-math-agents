import OMAReductions.R_bb6_travelling_counter_R1

namespace OMA.P_bb6_travelling_counter_R1_H1

open OMA.S_bb6_travelling_counter

private abbrev view (c : Cfg) :
    State × Symbol × (ℕ → Symbol) × (ℕ → Symbol) :=
  (c.q, c.h, fun i : ℕ => c.l[i]?.getD .s0, fun i : ℕ => c.r[i]?.getD .s0)

private def tapeEq (xs ys : List Symbol) : Prop :=
  ∀ i : ℕ, xs[i]?.getD .s0 = ys[i]?.getD .s0

private lemma tapeEq_refl (xs : List Symbol) : tapeEq xs xs := fun _ => rfl

private lemma tapeEq_symm {xs ys : List Symbol} (h : tapeEq xs ys) : tapeEq ys xs :=
  fun i => (h i).symm

private lemma tapeEq_trans {xs ys zs : List Symbol}
    (h1 : tapeEq xs ys) (h2 : tapeEq ys zs) : tapeEq xs zs :=
  fun i => (h1 i).trans (h2 i)

private lemma tapeEq_cons (b : Symbol) {xs ys : List Symbol} (h : tapeEq xs ys) :
    tapeEq (b :: xs) (b :: ys) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => simpa using h i

private lemma tapeEq_append_left (p : List Symbol) {xs ys : List Symbol} (h : tapeEq xs ys) :
    tapeEq (p ++ xs) (p ++ ys) := by
  induction p with
  | nil => exact h
  | cons b ps ih => exact tapeEq_cons b ih

private lemma tapeEq_headD {xs ys : List Symbol} (h : tapeEq xs ys) :
    xs.headD .s0 = ys.headD .s0 := by
  have h0 := h 0
  cases xs <;> cases ys <;> simp_all

private lemma tapeEq_tail {xs ys : List Symbol} (h : tapeEq xs ys) :
    tapeEq xs.tail ys.tail := by
  intro i
  have hi := h (i + 1)
  cases xs <;> cases ys <;> exact hi

private lemma tapeEq_zero_cons_nil : tapeEq [.s0] [] := by
  intro i
  cases i <;> simp

private lemma tapeEq_zeros_nil (n : ℕ) : tapeEq (List.replicate n .s0) [] := by
  induction n with
  | zero => exact tapeEq_refl []
  | succ n ih =>
    rw [List.replicate_succ]
    exact tapeEq_trans (tapeEq_cons .s0 ih) tapeEq_zero_cons_nil

private lemma view_eq_iff (c d : Cfg) :
    view c = view d ↔ c.q = d.q ∧ c.h = d.h ∧ tapeEq c.l d.l ∧ tapeEq c.r d.r := by
  constructor
  · intro h
    have hq : c.q = d.q := congrArg Prod.fst h
    have hr1 := congrArg Prod.snd h
    have hh : c.h = d.h := congrArg Prod.fst hr1
    have hr2 := congrArg Prod.snd hr1
    have hl : tapeEq c.l d.l := fun i => congrFun (congrArg Prod.fst hr2) i
    have hr : tapeEq c.r d.r := fun i => congrFun (congrArg Prod.snd hr2) i
    exact ⟨hq, hh, hl, hr⟩
  · rintro ⟨hq, hh, hl, hr⟩
    refine Prod.ext hq (Prod.ext hh (Prod.ext (funext hl) (funext hr)))

private lemma step_respects_view {c₁ c₂ d₁ : Cfg}
    (hv : view c₁ = view c₂) (hs : step c₁ = some d₁) :
    ∃ d₂ : Cfg, step c₂ = some d₂ ∧ view d₁ = view d₂ := by
  obtain ⟨hq, hh, hl, hr⟩ := (view_eq_iff c₁ c₂).mp hv
  unfold step at hs ⊢
  rw [← hq, ← hh]
  cases ht : table c₁.q c₁.h with
  | none =>
    rw [ht] at hs
    cases hs
  | some t =>
    rw [ht] at hs
    rcases t with ⟨b, dir, q'⟩
    cases dir with
    | false =>
      simp only [Option.some.injEq] at hs
      subst hs
      refine ⟨⟨q', c₂.l.tail, c₂.l.headD .s0, b :: c₂.r⟩, rfl, ?_⟩
      exact (view_eq_iff _ _).mpr ⟨rfl, tapeEq_headD hl, tapeEq_tail hl, tapeEq_cons b hr⟩
    | true =>
      simp only [Option.some.injEq] at hs
      subst hs
      refine ⟨⟨q', b :: c₂.l, c₂.r.headD .s0, c₂.r.tail⟩, rfl, ?_⟩
      exact (view_eq_iff _ _).mpr ⟨rfl, tapeEq_headD hr, tapeEq_cons b hl, tapeEq_tail hr⟩

private lemma iter_respects_view (k : ℕ) {c₁ c₂ d₁ : Cfg}
    (hv : view c₁ = view c₂)
    (hs : (fun x : Option Cfg => x.bind step)^[k] (some c₁) = some d₁) :
    ∃ d₂ : Cfg,
      (fun x : Option Cfg => x.bind step)^[k] (some c₂) = some d₂ ∧ view d₁ = view d₂ := by
  induction k generalizing c₁ c₂ with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hs
    subst hs
    exact ⟨c₂, rfl, hv⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hs ⊢
    cases h1 : step c₁ with
    | none =>
      simp only [Option.bind_some, h1] at hs
      rw [OMA.R_bb6_travelling_counter_R1.iter_none] at hs
      cases hs
    | some c₁' =>
      simp only [Option.bind_some, h1] at hs
      obtain ⟨c₂', h2, hv'⟩ := step_respects_view hv h1
      simp only [Option.bind_some, h2]
      exact ih hv' hs

private def Steps (k : ℕ) (c d : Cfg) : Prop :=
  ∃ d', (fun x : Option Cfg => x.bind step)^[k] (some c) = some d' ∧ view d' = view d

private lemma Steps.of_view {c d : Cfg} (h : view c = view d) : Steps 0 c d :=
  ⟨c, rfl, h⟩

private lemma Steps.single {c d : Cfg} (h : step c = some d) : Steps 1 c d :=
  ⟨d, by simpa using h, rfl⟩

private lemma Steps.trans {k₁ k₂ : ℕ} {c₁ c₂ c₃ : Cfg}
    (h1 : Steps k₁ c₁ c₂) (h2 : Steps k₂ c₂ c₃) : Steps (k₁ + k₂) c₁ c₃ := by
  obtain ⟨d₁, hd1, hv1⟩ := h1
  obtain ⟨d₂, hd2, hv2⟩ := h2
  obtain ⟨d₃, hd3, hv3⟩ := iter_respects_view k₂ hv1.symm hd2
  refine ⟨d₃, ?_, hv3.symm.trans hv2⟩
  rw [Nat.add_comm, Function.iterate_add_apply, hd1]
  exact hd3

private lemma Steps.of_view_left {k : ℕ} {c₁ c₂ d : Cfg}
    (hv : view c₁ = view c₂) (h : Steps k c₂ d) : Steps k c₁ d := by
  simpa [Nat.zero_add] using (Steps.of_view hv).trans h

private lemma Steps.of_view_right {k : ℕ} {c d₁ d₂ : Cfg}
    (h : Steps k c d₁) (hv : view d₁ = view d₂) : Steps k c d₂ := by
  simpa using h.trans (Steps.of_view hv)

private abbrev ones (n : ℕ) : List Symbol := List.replicate n .s1
private abbrev zeros (n : ℕ) : List Symbol := List.replicate n .s0
private abbrev enc (xs : List ℕ) : List Symbol :=
  xs.flatMap fun x => ones x ++ [.s0]

private abbrev mkCfg (q : State) (l r : List Symbol) : Cfg :=
  ⟨q, l, r.headD .s0, r.tail⟩

private lemma view_mkCfg_of_tapeEq (q : State) {l₁ l₂ r₁ r₂ : List Symbol}
    (hl : tapeEq l₁ l₂) (hr : tapeEq r₁ r₂) :
    view (mkCfg q l₁ r₁) = view (mkCfg q l₂ r₂) :=
  (view_eq_iff _ _).mpr ⟨rfl, tapeEq_headD hr, hl, tapeEq_tail hr⟩

private lemma enc_nil : enc [] = [] := rfl

private lemma enc_cons (x : ℕ) (xs : List ℕ) :
    enc (x :: xs) = ones x ++ .s0 :: enc xs := by
  simp [enc]

private lemma enc_append (xs ys : List ℕ) : enc (xs ++ ys) = enc xs ++ enc ys := by
  simp [enc]

private lemma enc_replicate_zero (n : ℕ) : enc (List.replicate n 0) = zeros n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private lemma enc_headD_tail (xs : List ℕ) :
    tapeEq (enc (xs.headD 0 :: xs.tail)) (enc xs) := by
  cases xs with
  | nil =>
    simpa [enc_cons] using tapeEq_zero_cons_nil
  | cons x xs =>
    exact tapeEq_refl _

private lemma enc_cons_two_add_headD (xs : List ℕ) :
    tapeEq (.s1 :: .s1 :: enc xs) (enc ((xs.headD 0 + 2) :: xs.tail)) := by
  have h1 : tapeEq (.s1 :: .s1 :: enc xs) (.s1 :: .s1 :: enc (xs.headD 0 :: xs.tail)) :=
    tapeEq_cons .s1 (tapeEq_cons .s1 (tapeEq_symm (enc_headD_tail xs)))
  have h2 :
      .s1 :: .s1 :: enc (xs.headD 0 :: xs.tail) = enc ((xs.headD 0 + 2) :: xs.tail) := by
    rw [enc_cons, enc_cons]
    simp [ones, List.replicate_succ]
  rw [← h2]
  exact h1

private lemma enc_three_split (r : List ℕ) :
    tapeEq (enc r) (enc (r[0]?.getD 0 :: r[1]?.getD 0 :: r[2]?.getD 0 :: r.drop 3)) := by
  match r with
  | [] =>
    simpa [enc_cons] using tapeEq_symm (tapeEq_zeros_nil 3)
  | [g] =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, List.drop_succ_cons, List.drop_nil,
      enc_cons, enc_nil]
    exact tapeEq_append_left (ones g) (tapeEq_cons .s0 (tapeEq_symm (tapeEq_zeros_nil 2)))
  | [g, h] =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, List.drop_succ_cons, List.drop_nil,
      enc_cons, enc_nil]
    exact tapeEq_append_left (ones g)
      (tapeEq_cons .s0 (tapeEq_append_left (ones h)
        (tapeEq_cons .s0 (tapeEq_symm tapeEq_zero_cons_nil))))
  | g :: h :: v :: suf =>
    exact tapeEq_refl _

private lemma ones_add (a b : ℕ) : ones (a + b) = ones a ++ ones b :=
  List.replicate_add a b Symbol.s1

private lemma zeros_append_cons (n : ℕ) (R : List Symbol) :
    zeros n ++ .s0 :: R = .s0 :: zeros n ++ R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zeros, List.replicate_succ, List.cons_append]
    exact congrArg (List.cons .s0) ih

private lemma step_triple_C (L R : List Symbol) :
    Steps 3 ⟨.C, L, .s1, .s1 :: .s1 :: R⟩ (mkCfg .C (.s1 :: .s0 :: .s1 :: L) R) := by
  have s1 : Steps 1 ⟨.C, L, .s1, .s1 :: .s1 :: R⟩ ⟨.D, .s1 :: L, .s1, .s1 :: R⟩ :=
    Steps.single rfl
  have s2 : Steps 1 ⟨.D, .s1 :: L, .s1, .s1 :: R⟩ ⟨.E, .s0 :: .s1 :: L, .s1, R⟩ :=
    Steps.single rfl
  have s3 : Steps 1 ⟨.E, .s0 :: .s1 :: L, .s1, R⟩ (mkCfg .C (.s1 :: .s0 :: .s1 :: L) R) :=
    Steps.single rfl
  exact (s1.trans s2).trans s3

private lemma sweep_C_aux (m : ℕ) :
    ∀ (L R : List Symbol),
      Steps (3 * m) (mkCfg .C L (ones (3 * m) ++ R))
        (mkCfg .C ((List.replicate m [.s1, .s0, .s1]).flatten ++ L) R) := by
  induction m with
  | zero =>
    intro L R
    simpa using Steps.of_view (rfl : view (mkCfg .C L R) = view (mkCfg .C L R))
  | succ m ih =>
    intro L R
    have hsplit : ones (3 * (m + 1)) ++ R = .s1 :: .s1 :: .s1 :: (ones (3 * m) ++ R) := by
      rw [show 3 * (m + 1) = 3 + 3 * m by omega, ones_add]
      rfl
    have h1 :
        Steps 3 (mkCfg .C L (ones (3 * (m + 1)) ++ R))
          (mkCfg .C (.s1 :: .s0 :: .s1 :: L) (ones (3 * m) ++ R)) := by
      rw [hsplit]
      exact step_triple_C L (ones (3 * m) ++ R)
    have h2 := ih (.s1 :: .s0 :: .s1 :: L) R
    have hflat :
        (List.replicate m [.s1, .s0, .s1]).flatten ++ (.s1 :: .s0 :: .s1 :: L) =
          (List.replicate (m + 1) [.s1, .s0, .s1]).flatten ++ L := by
      rw [List.replicate_succ', List.flatten_append, List.append_assoc]
      rfl
    rw [hflat] at h2
    simpa [Nat.mul_add, Nat.add_comm] using h1.trans h2

private lemma flatten_triples_enc (m a : ℕ) (ls : List ℕ) :
    (List.replicate (m + 1) [.s1, .s0, .s1]).flatten ++ enc ((a + 2) :: ls) =
      enc (1 :: List.replicate m 2 ++ (a + 3) :: ls) := by
  induction m with
  | zero =>
    simp [ones, List.replicate_succ]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]
    simp [List.replicate_succ, ones]

private lemma sweep_C (m a : ℕ) (ls : List ℕ) (R : List Symbol) :
    let l1 := if m = 0 then (a + 2) :: ls else 1 :: (List.replicate (m - 1) 2 ++ (a + 3) :: ls)
    Steps (3 * m) (mkCfg .C (enc ((a + 2) :: ls)) (ones (3 * m) ++ R))
      (mkCfg .C (enc l1) R) := by
  cases m with
  | zero =>
    simpa using Steps.of_view (rfl : view (mkCfg .C (enc ((a + 2) :: ls)) R) = _)
  | succ m =>
    have h := sweep_C_aux (m + 1) (enc ((a + 2) :: ls)) R
    rw [flatten_triples_enc] at h
    simpa using h

private lemma sweep_A (n : ℕ) :
    ∀ (L R : List Symbol),
      Steps n ⟨.A, (ones n ++ .s0 :: L).tail, (ones n ++ .s0 :: L).headD .s0, R⟩
        ⟨.A, L, .s0, zeros n ++ R⟩ := by
  induction n with
  | zero =>
    intro L R
    exact Steps.of_view rfl
  | succ n ih =>
    intro L R
    have h1 :
        Steps 1
          ⟨.A, (ones (n + 1) ++ .s0 :: L).tail, (ones (n + 1) ++ .s0 :: L).headD .s0, R⟩
          ⟨.A, (ones n ++ .s0 :: L).tail, (ones n ++ .s0 :: L).headD .s0, .s0 :: R⟩ := by
      simp only [ones, List.replicate_succ, List.cons_append, List.tail_cons, List.headD_cons]
      exact Steps.single rfl
    have h2 := ih L (.s0 :: R)
    have hz : zeros n ++ .s0 :: R = zeros (n + 1) ++ R := by
      rw [zeros_append_cons]
      rfl
    rw [hz] at h2
    simpa [Nat.add_comm] using h1.trans h2

private lemma finish_from_F3 (er v : ℕ) (tail : List ℕ) (suf : List ℕ) :
    Steps (4 + er + 2)
      ⟨.F, .s0 :: .s0 :: .s1 :: ones er ++ .s0 :: enc tail, .s0, ones v ++ .s0 :: enc suf⟩
      (mkCfg .C (enc ((tail.headD 0 + 2) :: tail.tail))
        (enc (List.replicate er 0 ++ (v + 3) :: suf))) := by
  have s1 :
      Steps 1
        ⟨.F, .s0 :: .s0 :: .s1 :: ones er ++ .s0 :: enc tail, .s0, ones v ++ .s0 :: enc suf⟩
        ⟨.F, .s0 :: .s1 :: ones er ++ .s0 :: enc tail, .s0, .s1 :: ones v ++ .s0 :: enc suf⟩ :=
    Steps.single rfl
  have s2 :
      Steps 1
        ⟨.F, .s0 :: .s1 :: ones er ++ .s0 :: enc tail, .s0, .s1 :: ones v ++ .s0 :: enc suf⟩
        ⟨.F, .s1 :: ones er ++ .s0 :: enc tail, .s0, .s1 :: .s1 :: ones v ++ .s0 :: enc suf⟩ :=
    Steps.single rfl
  have s3 :
      Steps 1
        ⟨.F, .s1 :: ones er ++ .s0 :: enc tail, .s0, .s1 :: .s1 :: ones v ++ .s0 :: enc suf⟩
        ⟨.F, ones er ++ .s0 :: enc tail, .s1, .s1 :: .s1 :: .s1 :: ones v ++ .s0 :: enc suf⟩ :=
    Steps.single rfl
  have s4 :
      Steps 1
        ⟨.F, ones er ++ .s0 :: enc tail, .s1, .s1 :: .s1 :: .s1 :: ones v ++ .s0 :: enc suf⟩
        ⟨.A, (ones er ++ .s0 :: enc tail).tail, (ones er ++ .s0 :: enc tail).headD .s0,
          .s0 :: ones (v + 3) ++ .s0 :: enc suf⟩ := by
    have hones : .s1 :: .s1 :: .s1 :: ones v = ones (v + 3) := by
      simp [ones, List.replicate_succ]
    rw [hones]
    exact Steps.single rfl
  have s5 :
      Steps er
        ⟨.A, (ones er ++ .s0 :: enc tail).tail, (ones er ++ .s0 :: enc tail).headD .s0,
          .s0 :: ones (v + 3) ++ .s0 :: enc suf⟩
        ⟨.A, enc tail, .s0, .s0 :: zeros er ++ ones (v + 3) ++ .s0 :: enc suf⟩ := by
    have h := sweep_A er (enc tail) (.s0 :: ones (v + 3) ++ .s0 :: enc suf)
    have hz :
        zeros er ++ .s0 :: ones (v + 3) ++ .s0 :: enc suf =
          .s0 :: zeros er ++ ones (v + 3) ++ .s0 :: enc suf := by
      simpa [List.append_assoc] using zeros_append_cons er (ones (v + 3) ++ .s0 :: enc suf)
    rw [← List.append_assoc, hz] at h
    exact h
  have s6 :
      Steps 1
        ⟨.A, enc tail, .s0, .s0 :: zeros er ++ ones (v + 3) ++ .s0 :: enc suf⟩
        ⟨.B, .s1 :: enc tail, .s0, zeros er ++ ones (v + 3) ++ .s0 :: enc suf⟩ :=
    Steps.single rfl
  have s7 :
      Steps 1
        ⟨.B, .s1 :: enc tail, .s0, zeros er ++ ones (v + 3) ++ .s0 :: enc suf⟩
        (mkCfg .C (.s1 :: .s1 :: enc tail) (zeros er ++ ones (v + 3) ++ .s0 :: enc suf)) :=
    Steps.single rfl
  have hall := ((((s1.trans s2).trans s3).trans s4).trans s5).trans (s6.trans s7)
  have hr :
      zeros er ++ ones (v + 3) ++ .s0 :: enc suf =
        enc (List.replicate er 0 ++ (v + 3) :: suf) := by
    rw [enc_append, enc_replicate_zero, enc_cons, List.append_assoc]
  rw [hr] at hall
  exact hall.of_view_right (view_mkCfg_of_tapeEq .C (enc_cons_two_add_headD tail) (tapeEq_refl _))

private lemma finish_from_F4 (q0' v : ℕ) (t2 : List ℕ) (suf : List ℕ) :
    Steps (5 + q0' + 2)
      ⟨.F, .s0 :: .s0 :: .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2, .s0, ones v ++ .s0 :: enc suf⟩
      (mkCfg .C (enc ((t2.headD 0 + 2) :: t2.tail))
        (enc (List.replicate q0' 0 ++ (v + 4) :: suf))) := by
  have s0 :
      Steps 1
        ⟨.F, .s0 :: .s0 :: .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2, .s0, ones v ++ .s0 :: enc suf⟩
        ⟨.F, .s0 :: .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2, .s0, .s1 :: ones v ++ .s0 :: enc suf⟩ :=
    Steps.single rfl
  have h1 : .s1 :: ones v = ones (v + 1) := by simp [ones, List.replicate_succ]
  rw [h1] at s0
  have hrest := finish_from_F3 q0' (v + 1) t2 suf
  have h4 : v + 1 + 3 = v + 4 := by omega
  rw [h4] at hrest
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using s0.trans hrest

private theorem solve_H1 : OMA.R_bb6_travelling_counter_R1.H1 := by
  rintro ⟨a, ls, r⟩ q c hfq hvc
  dsimp only at hfq hvc ⊢
  set g := r[0]?.getD 0
  set h := r[1]?.getD 0
  set v := r[2]?.getD 0
  set suf := r.drop 3
  set m := g / 3
  set k := g % 3
  set l1 := if m = 0 then (a + 2) :: ls else 1 :: (List.replicate (m - 1) 2 ++ (a + 3) :: ls)
  set p0 := l1.headD 0
  set tail := l1.tail
  have hg_eq : g = 3 * m + k := by
    dsimp only [m, k]
    omega
  have hk_lt : k < 3 := by
    dsimp only [k]
    omega
  have hl1_eq : l1 = p0 :: tail ∧ 1 ≤ p0 := by
    dsimp only [l1, p0, tail]
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, List.headD_cons, List.tail_cons, true_and]
      omega
    · simp only [hm, ↓reduceIte, List.headD_cons, List.tail_cons, true_and]
      omega
  obtain ⟨hl1_cons, hp0_ge⟩ := hl1_eq
  let Rtail : List Symbol := ones h ++ .s0 :: ones v ++ .s0 :: enc suf
  have hvc' : view c = view (mkCfg .C (enc ((a + 2) :: ls)) (enc r)) := hvc
  have hview_start :
      view c = view (mkCfg .C (enc ((a + 2) :: ls)) (ones (3 * m) ++ (ones k ++ .s0 :: Rtail))) := by
    rw [hvc']
    have h3 : tapeEq (enc r) (ones (3 * m) ++ (ones k ++ .s0 :: Rtail)) := by
      have hsp := enc_three_split r
      have hrew :
          enc (g :: h :: v :: suf) = ones (3 * m) ++ (ones k ++ .s0 :: Rtail) := by
        rw [enc_cons, enc_cons, enc_cons, hg_eq, ones_add]
        dsimp only [Rtail]
        simp only [List.append_assoc, List.cons_append]
      rw [← hrew]
      exact hsp
    exact view_mkCfg_of_tapeEq .C (tapeEq_refl _) h3
  have hsweep :
      Steps (3 * m) c (mkCfg .C (enc l1) (ones k ++ .s0 :: Rtail)) := by
    have hsw := sweep_C m a ls (ones k ++ .s0 :: Rtail)
    exact hsw.of_view_left hview_start
  by_cases hh : 0 < h
  · obtain ⟨h', hh'⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    have hRtail : Rtail = .s1 :: ones h' ++ .s0 :: ones v ++ .s0 :: enc suf := by
      dsimp only [Rtail]
      rw [hh']
      simp [ones, List.replicate_succ]
    have hrr_enc : ones h' ++ .s0 :: ones v ++ .s0 :: enc suf = enc ((h - 1) :: v :: suf) := by
      rw [show h - 1 = h' by omega, enc_cons, enc_cons]
      simp [List.append_assoc]
    by_cases hk0 : k = 0
    · simp only [hh, ↓reduceIte, hk0, Option.some.injEq] at hfq
      subst hfq
      obtain ⟨p0', hp0'⟩ : ∃ p0', p0 = p0' + 1 := ⟨p0 - 1, by omega⟩
      have hl1_sym : enc l1 = .s1 :: ones p0' ++ .s0 :: enc tail := by
        rw [hl1_cons, enc_cons, hp0']
        simp [ones, List.replicate_succ]
      have hR : ones k ++ .s0 :: Rtail = .s0 :: .s1 :: enc ((h - 1) :: v :: suf) := by
        rw [hk0, hRtail, ← hrr_enc]
        rfl
      have hpost :
          Steps 6 (mkCfg .C (enc l1) (ones k ++ .s0 :: Rtail))
            (mkCfg .C (enc ((0 + 2) :: (p0 - 1) :: tail)) (enc ((h - 1) :: v :: suf))) := by
        rw [hl1_sym, hR]
        have s1 : Steps 1 (mkCfg .C (.s1 :: ones p0' ++ .s0 :: enc tail)
            (.s0 :: .s1 :: enc ((h - 1) :: v :: suf)))
            ⟨.D, ones p0' ++ .s0 :: enc tail, .s1, .s0 :: .s1 :: enc ((h - 1) :: v :: suf)⟩ :=
          Steps.single rfl
        have s2 : Steps 1
            ⟨.D, ones p0' ++ .s0 :: enc tail, .s1, .s0 :: .s1 :: enc ((h - 1) :: v :: suf)⟩
            ⟨.E, .s0 :: ones p0' ++ .s0 :: enc tail, .s0, .s1 :: enc ((h - 1) :: v :: suf)⟩ :=
          Steps.single rfl
        have s3 : Steps 1
            ⟨.E, .s0 :: ones p0' ++ .s0 :: enc tail, .s0, .s1 :: enc ((h - 1) :: v :: suf)⟩
            ⟨.F, .s0 :: .s0 :: ones p0' ++ .s0 :: enc tail, .s1, enc ((h - 1) :: v :: suf)⟩ :=
          Steps.single rfl
        have s4 : Steps 1
            ⟨.F, .s0 :: .s0 :: ones p0' ++ .s0 :: enc tail, .s1, enc ((h - 1) :: v :: suf)⟩
            ⟨.A, .s0 :: ones p0' ++ .s0 :: enc tail, .s0, .s0 :: enc ((h - 1) :: v :: suf)⟩ :=
          Steps.single rfl
        have s5 : Steps 1
            ⟨.A, .s0 :: ones p0' ++ .s0 :: enc tail, .s0, .s0 :: enc ((h - 1) :: v :: suf)⟩
            ⟨.B, .s1 :: .s0 :: ones p0' ++ .s0 :: enc tail, .s0, enc ((h - 1) :: v :: suf)⟩ :=
          Steps.single rfl
        have s6 : Steps 1
            ⟨.B, .s1 :: .s0 :: ones p0' ++ .s0 :: enc tail, .s0, enc ((h - 1) :: v :: suf)⟩
            (mkCfg .C (.s1 :: .s1 :: .s0 :: ones p0' ++ .s0 :: enc tail)
              (enc ((h - 1) :: v :: suf))) :=
          Steps.single rfl
        have hleft :
            .s1 :: .s1 :: .s0 :: ones p0' ++ .s0 :: enc tail =
              enc ((0 + 2) :: (p0 - 1) :: tail) := by
          rw [show p0 - 1 = p0' by omega, enc_cons, enc_cons]
          rfl
        rw [hleft] at s6
        exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6
      exact ⟨3 * m + 6, by omega, hsweep.trans hpost⟩
    · by_cases hk1 : k = 1
      · rw [if_pos hh, if_neg hk0, if_pos hk1] at hfq
        cases hfq
        have hR : ones k ++ .s0 :: Rtail = .s1 :: .s0 :: .s1 :: enc ((h - 1) :: v :: suf) := by
          rw [hk1, hRtail, ← hrr_enc]
          rfl
        have hpost :
            Steps 5 (mkCfg .C (enc l1) (ones k ++ .s0 :: Rtail))
              (mkCfg .C (enc (((p0 + 1) + 2) :: tail)) (enc ((h - 1) :: v :: suf))) := by
          rw [hR]
          have s1 : Steps 1 (mkCfg .C (enc l1) (.s1 :: .s0 :: .s1 :: enc ((h - 1) :: v :: suf)))
              ⟨.D, .s1 :: enc l1, .s0, .s1 :: enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s2 : Steps 1
              ⟨.D, .s1 :: enc l1, .s0, .s1 :: enc ((h - 1) :: v :: suf)⟩
              ⟨.A, .s0 :: .s1 :: enc l1, .s1, enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s3 : Steps 1
              ⟨.A, .s0 :: .s1 :: enc l1, .s1, enc ((h - 1) :: v :: suf)⟩
              ⟨.A, .s1 :: enc l1, .s0, .s0 :: enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s4 : Steps 1
              ⟨.A, .s1 :: enc l1, .s0, .s0 :: enc ((h - 1) :: v :: suf)⟩
              ⟨.B, .s1 :: .s1 :: enc l1, .s0, enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s5 : Steps 1
              ⟨.B, .s1 :: .s1 :: enc l1, .s0, enc ((h - 1) :: v :: suf)⟩
              (mkCfg .C (.s1 :: .s1 :: .s1 :: enc l1) (enc ((h - 1) :: v :: suf))) :=
            Steps.single rfl
          have hleft : .s1 :: .s1 :: .s1 :: enc l1 = enc (((p0 + 1) + 2) :: tail) := by
            rw [hl1_cons, enc_cons, enc_cons]
            simp [ones, List.replicate_succ]
          rw [hleft] at s5
          exact (((s1.trans s2).trans s3).trans s4).trans s5
        exact ⟨3 * m + 5, by omega, hsweep.trans hpost⟩
      · have hk2 : k = 2 := by omega
        simp only [hh, ↓reduceIte, hk0, hk1, Option.some.injEq] at hfq
        subst hfq
        have hR : ones k ++ .s0 :: Rtail =
            .s1 :: .s1 :: .s0 :: .s1 :: enc ((h - 1) :: v :: suf) := by
          rw [hk2, hRtail, ← hrr_enc]
          rfl
        have hpost :
            Steps 6 (mkCfg .C (enc l1) (ones k ++ .s0 :: Rtail))
              (mkCfg .C (enc ((0 + 2) :: (p0 + 1) :: tail)) (enc ((h - 1) :: v :: suf))) := by
          rw [hR]
          have s1 : Steps 1 (mkCfg .C (enc l1)
              (.s1 :: .s1 :: .s0 :: .s1 :: enc ((h - 1) :: v :: suf)))
              ⟨.D, .s1 :: enc l1, .s1, .s0 :: .s1 :: enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s2 : Steps 1
              ⟨.D, .s1 :: enc l1, .s1, .s0 :: .s1 :: enc ((h - 1) :: v :: suf)⟩
              ⟨.E, .s0 :: .s1 :: enc l1, .s0, .s1 :: enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s3 : Steps 1
              ⟨.E, .s0 :: .s1 :: enc l1, .s0, .s1 :: enc ((h - 1) :: v :: suf)⟩
              ⟨.F, .s0 :: .s0 :: .s1 :: enc l1, .s1, enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s4 : Steps 1
              ⟨.F, .s0 :: .s0 :: .s1 :: enc l1, .s1, enc ((h - 1) :: v :: suf)⟩
              ⟨.A, .s0 :: .s1 :: enc l1, .s0, .s0 :: enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s5 : Steps 1
              ⟨.A, .s0 :: .s1 :: enc l1, .s0, .s0 :: enc ((h - 1) :: v :: suf)⟩
              ⟨.B, .s1 :: .s0 :: .s1 :: enc l1, .s0, enc ((h - 1) :: v :: suf)⟩ :=
            Steps.single rfl
          have s6 : Steps 1
              ⟨.B, .s1 :: .s0 :: .s1 :: enc l1, .s0, enc ((h - 1) :: v :: suf)⟩
              (mkCfg .C (.s1 :: .s1 :: .s0 :: .s1 :: enc l1) (enc ((h - 1) :: v :: suf))) :=
            Steps.single rfl
          have hleft :
              .s1 :: .s1 :: .s0 :: .s1 :: enc l1 = enc ((0 + 2) :: (p0 + 1) :: tail) := by
            rw [hl1_cons, enc_cons, enc_cons, enc_cons]
            simp [ones, List.replicate_succ]
          rw [hleft] at s6
          exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6
        exact ⟨3 * m + 6, by omega, hsweep.trans hpost⟩
  · have hh0 : h = 0 := by omega
    have hRtail : Rtail = .s0 :: ones v ++ .s0 :: enc suf := by
      dsimp only [Rtail]
      rw [hh0]
      rfl
    by_cases hk1 : k = 1
    · by_cases hv : 0 < v
      · simp only [hh, ↓reduceIte, hk1, hv] at hfq
        cases hfq
      · have hv0 : v = 0 := by omega
        simp only [hh, ↓reduceIte, hk1, hv, Option.some.injEq] at hfq
        subst hfq
        have hR : ones k ++ .s0 :: Rtail = .s1 :: .s0 :: .s0 :: .s0 :: enc suf := by
          rw [hk1, hRtail, hv0]
          rfl
        have hpost :
            Steps 4 (mkCfg .C (enc l1) (ones k ++ .s0 :: Rtail))
              (mkCfg .C (enc ((0 + 2) :: (p0 + 1) :: tail)) (enc suf)) := by
          rw [hR]
          have s1 : Steps 1 (mkCfg .C (enc l1) (.s1 :: .s0 :: .s0 :: .s0 :: enc suf))
              ⟨.D, .s1 :: enc l1, .s0, .s0 :: .s0 :: enc suf⟩ :=
            Steps.single rfl
          have s2 : Steps 1
              ⟨.D, .s1 :: enc l1, .s0, .s0 :: .s0 :: enc suf⟩
              ⟨.A, .s0 :: .s1 :: enc l1, .s0, .s0 :: enc suf⟩ :=
            Steps.single rfl
          have s3 : Steps 1
              ⟨.A, .s0 :: .s1 :: enc l1, .s0, .s0 :: enc suf⟩
              ⟨.B, .s1 :: .s0 :: .s1 :: enc l1, .s0, enc suf⟩ :=
            Steps.single rfl
          have s4 : Steps 1
              ⟨.B, .s1 :: .s0 :: .s1 :: enc l1, .s0, enc suf⟩
              (mkCfg .C (.s1 :: .s1 :: .s0 :: .s1 :: enc l1) (enc suf)) :=
            Steps.single rfl
          have hleft :
              .s1 :: .s1 :: .s0 :: .s1 :: enc l1 = enc ((0 + 2) :: (p0 + 1) :: tail) := by
            rw [hl1_cons, enc_cons, enc_cons, enc_cons]
            simp [ones, List.replicate_succ]
          rw [hleft] at s4
          exact ((s1.trans s2).trans s3).trans s4
        exact ⟨3 * m + 4, by omega, hsweep.trans hpost⟩
    · by_cases hkm : k = 0 ∧ 0 < m
      · obtain ⟨hk0, hm_pos⟩ := hkm
        rw [if_neg hh, if_neg hk1, if_pos ⟨hk0, hm_pos⟩] at hfq
        cases hfq
        have htail_eq : tail = List.replicate (m - 1) 2 ++ (a + 3) :: ls := by
          dsimp only [tail, l1]
          have hmne : m ≠ 0 := by omega
          simp [hmne]
        set q0 := tail.headD 0
        set t2 := tail.tail
        have htail_cons : tail = q0 :: t2 ∧ 1 ≤ q0 := by
          dsimp only [q0, t2]
          rw [htail_eq]
          cases hm1 : m - 1 with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.headD_cons, List.tail_cons,
              true_and]
            omega
          | succ m' =>
            simp only [List.replicate_succ, List.cons_append, List.headD_cons, List.tail_cons,
              true_and]
            omega
        obtain ⟨ht_cons, hq0_ge⟩ := htail_cons
        obtain ⟨q0', hq0'⟩ : ∃ q0', q0 = q0' + 1 := ⟨q0 - 1, by omega⟩
        have hl1_sym : enc l1 = .s1 :: .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2 := by
          have hmne : m ≠ 0 := by omega
          have hp0_1 : p0 = 1 := by
            dsimp only [p0, l1]
            simp [hmne]
          rw [hl1_cons, hp0_1, ht_cons, hq0', enc_cons, enc_cons]
          simp [ones, List.replicate_succ]
        have hR : ones k ++ .s0 :: Rtail = .s0 :: .s0 :: ones v ++ .s0 :: enc suf := by
          rw [hk0, hRtail]
          rfl
        have hpost :
            Steps (3 + (5 + q0' + 2)) (mkCfg .C (enc l1) (ones k ++ .s0 :: Rtail))
              (mkCfg .C (enc ((t2.headD 0 + 2) :: t2.tail))
                (enc (List.replicate (q0 - 1) 0 ++ (v + 4) :: suf))) := by
          rw [hl1_sym, hR, show q0 - 1 = q0' by omega]
          have s1 : Steps 1
              (mkCfg .C (.s1 :: .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2)
                (.s0 :: .s0 :: ones v ++ .s0 :: enc suf))
              ⟨.D, .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2, .s1,
                .s0 :: .s0 :: ones v ++ .s0 :: enc suf⟩ :=
            Steps.single rfl
          have s2 : Steps 1
              ⟨.D, .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2, .s1,
                .s0 :: .s0 :: ones v ++ .s0 :: enc suf⟩
              ⟨.E, .s0 :: .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2, .s0,
                .s0 :: ones v ++ .s0 :: enc suf⟩ :=
            Steps.single rfl
          have s3 : Steps 1
              ⟨.E, .s0 :: .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2, .s0,
                .s0 :: ones v ++ .s0 :: enc suf⟩
              ⟨.F, .s0 :: .s0 :: .s0 :: .s1 :: ones q0' ++ .s0 :: enc t2, .s0,
                ones v ++ .s0 :: enc suf⟩ :=
            Steps.single rfl
          exact ((s1.trans s2).trans s3).trans (finish_from_F4 q0' v t2 suf)
        exact ⟨3 * m + (3 + (5 + q0' + 2)), by omega, hsweep.trans hpost⟩
      · simp only [hh, ↓reduceIte, hk1, hkm, Option.some.injEq] at hfq
        subst hfq
        by_cases hk0 : k = 0
        · have hm0 : m = 0 := by omega
          have hp0_eq : p0 = a + 2 := by
            dsimp only [p0, l1]
            simp [hm0]
          have htail_eq : tail = ls := by
            dsimp only [tail, l1]
            simp [hm0]
          have her : (if k = 0 then p0 - 2 else p0) = a := by
            simp [hk0, hp0_eq]
          have hl1_sym : enc l1 = .s1 :: .s1 :: ones a ++ .s0 :: enc tail := by
            rw [hl1_cons, hp0_eq, enc_cons]
            simp [ones, List.replicate_succ]
          have hR : ones k ++ .s0 :: Rtail = .s0 :: .s0 :: ones v ++ .s0 :: enc suf := by
            rw [hk0, hRtail]
            rfl
          have hpost :
              Steps (3 + (4 + a + 2)) (mkCfg .C (enc l1) (ones k ++ .s0 :: Rtail))
                (mkCfg .C (enc ((tail.headD 0 + 2) :: tail.tail))
                  (enc (List.replicate (if k = 0 then p0 - 2 else p0) 0 ++ (v + 3) :: suf))) := by
            rw [hl1_sym, hR, her]
            have s1 : Steps 1
                (mkCfg .C (.s1 :: .s1 :: ones a ++ .s0 :: enc tail)
                  (.s0 :: .s0 :: ones v ++ .s0 :: enc suf))
                ⟨.D, .s1 :: ones a ++ .s0 :: enc tail, .s1,
                  .s0 :: .s0 :: ones v ++ .s0 :: enc suf⟩ :=
              Steps.single rfl
            have s2 : Steps 1
                ⟨.D, .s1 :: ones a ++ .s0 :: enc tail, .s1,
                  .s0 :: .s0 :: ones v ++ .s0 :: enc suf⟩
                ⟨.E, .s0 :: .s1 :: ones a ++ .s0 :: enc tail, .s0,
                  .s0 :: ones v ++ .s0 :: enc suf⟩ :=
              Steps.single rfl
            have s3 : Steps 1
                ⟨.E, .s0 :: .s1 :: ones a ++ .s0 :: enc tail, .s0,
                  .s0 :: ones v ++ .s0 :: enc suf⟩
                ⟨.F, .s0 :: .s0 :: .s1 :: ones a ++ .s0 :: enc tail, .s0,
                  ones v ++ .s0 :: enc suf⟩ :=
              Steps.single rfl
            exact ((s1.trans s2).trans s3).trans (finish_from_F3 a v tail suf)
          exact ⟨3 * m + (3 + (4 + a + 2)), by omega, hsweep.trans hpost⟩
        · have hk2 : k = 2 := by omega
          have her : (if k = 0 then p0 - 2 else p0) = p0 := by
            simp [hk0]
          have hl1_sym : enc l1 = ones p0 ++ .s0 :: enc tail := by
            rw [hl1_cons, enc_cons]
          have hR : ones k ++ .s0 :: Rtail = .s1 :: .s1 :: .s0 :: .s0 :: ones v ++ .s0 :: enc suf := by
            rw [hk2, hRtail]
            rfl
          have hpost :
              Steps (3 + (4 + p0 + 2)) (mkCfg .C (enc l1) (ones k ++ .s0 :: Rtail))
                (mkCfg .C (enc ((tail.headD 0 + 2) :: tail.tail))
                  (enc (List.replicate (if k = 0 then p0 - 2 else p0) 0 ++ (v + 3) :: suf))) := by
            rw [hl1_sym, hR, her]
            have s1 : Steps 1
                (mkCfg .C (ones p0 ++ .s0 :: enc tail)
                  (.s1 :: .s1 :: .s0 :: .s0 :: ones v ++ .s0 :: enc suf))
                ⟨.D, .s1 :: ones p0 ++ .s0 :: enc tail, .s1,
                  .s0 :: .s0 :: ones v ++ .s0 :: enc suf⟩ :=
              Steps.single rfl
            have s2 : Steps 1
                ⟨.D, .s1 :: ones p0 ++ .s0 :: enc tail, .s1,
                  .s0 :: .s0 :: ones v ++ .s0 :: enc suf⟩
                ⟨.E, .s0 :: .s1 :: ones p0 ++ .s0 :: enc tail, .s0,
                  .s0 :: ones v ++ .s0 :: enc suf⟩ :=
              Steps.single rfl
            have s3 : Steps 1
                ⟨.E, .s0 :: .s1 :: ones p0 ++ .s0 :: enc tail, .s0,
                  .s0 :: ones v ++ .s0 :: enc suf⟩
                ⟨.F, .s0 :: .s0 :: .s1 :: ones p0 ++ .s0 :: enc tail, .s0,
                  ones v ++ .s0 :: enc suf⟩ :=
              Steps.single rfl
            exact ((s1.trans s2).trans s3).trans (finish_from_F3 p0 v tail suf)
          exact ⟨3 * m + (3 + (4 + p0 + 2)), by omega, hsweep.trans hpost⟩

end OMA.P_bb6_travelling_counter_R1_H1

theorem OMA.solution : OMA.R_bb6_travelling_counter_R1.H1 :=
  OMA.P_bb6_travelling_counter_R1_H1.solve_H1
