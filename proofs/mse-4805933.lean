import OMAStatements.S_mse_4805933

-- Credit: @zebramaster
-- Source: https://math.stackexchange.com/questions/4805933/galois-theory-in-combinatorics
-- This proves the specified obstruction for unlabeled simple graphs.
namespace GraphFormula
open OMA.S_mse_4805933 SimpleGraph Filter Polynomial

/- Each Boolean square matrix gives a different labelled bipartite graph.
If n is odd the final unmatched vertex is isolated. -/
private def matrixGraph (n : ℕ) (M : Fin (n/2) → Fin (n/2) → Bool) :
    SimpleGraph (Fin n) :=
  fromRel fun a b => ∃ i j : Fin (n/2), a.val = i.val ∧ b.val = n/2+j.val ∧ M i j = true

private theorem labelled_lower (n : ℕ) :
    2^((n/2)*(n/2)) ≤ Nat.card (SimpleGraph (Fin n)) := by
  let L : Fin (n/2) → Fin n := fun i => ⟨i.val, by omega⟩
  let R : Fin (n/2) → Fin n := fun j => ⟨n/2+j.val, by omega⟩
  have bit (M : Fin (n/2) → Fin (n/2) → Bool) (i j : Fin (n/2)) :
      (matrixGraph n M).Adj (L i) (R j) ↔ M i j = true := by
    rw [matrixGraph,fromRel_adj]
    dsimp only [L,R]
    constructor
    · rintro ⟨_,(⟨a,b,h1,h2,h⟩|⟨a,b,h1,h2,h⟩)⟩
      · have ia : i = a := Fin.ext h1
        have jb : j = b := Fin.ext (by omega)
        rwa [ia,jb]
      · omega
    · intro h
      refine ⟨?_, Or.inl ⟨i,j,rfl,rfl,h⟩⟩
      intro eq
      have hv := congrArg Fin.val eq
      dsimp at hv
      omega
  have inj : Function.Injective (matrixGraph n) := by
    intro M M' eq
    funext i j
    apply Bool.eq_iff_iff.mpr
    rw [← bit, ← bit, eq]
  have h := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fun, Nat.card_fun, ← pow_mul] at h
  simpa using h

/-- Every labelled graph can be recovered from a representative and a
permutation. No hypothesis about its automorphism group is needed. -/
private theorem labelled_upper (n : ℕ) :
    Nat.card (SimpleGraph (Fin n)) ≤ graphCount n * n.factorial := by
  classical
  let relabel : Quotient (graphIso n) × Equiv.Perm (Fin n) → SimpleGraph (Fin n) :=
    fun x => x.1.out.comap x.2
  have surj : Function.Surjective relabel := by
    intro G
    let c : Quotient (graphIso n) := Quotient.mk _ G
    have hiso : Nonempty (G ≃g c.out) :=
      Quotient.exact (s:=graphIso n) (Quotient.out_eq c).symm
    obtain ⟨e⟩ := hiso
    refine ⟨(c,e.toEquiv),?_⟩
    apply SimpleGraph.ext
    funext i j
    exact propext e.map_rel_iff
  have h := Nat.card_le_card_of_surjective relabel surj
  rw [Nat.card_prod,Nat.card_perm,Nat.card_fin] at h
  exact h

private lemma eventually_pow (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n+2)^k < 2^n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2*k) (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop 2] with n h hn
  change (n:ℝ)^(2*k) / 2^n < 1 at h
  rw [div_lt_iff₀ (by positivity),one_mul] at h
  have h' : n^(2*k) < (2:ℕ)^n := by exact_mod_cast h
  rw [pow_mul] at h'
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (by nlinarith : n+2 ≤ n^2) k) h'

/-- The number of classes outgrows every fixed power of (n+2)^(n+1). -/
theorem graph_growth (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n+2)^(C*(n+1)) < graphCount n := by
  filter_upwards [eventually_pow (8*(C+1)), eventually_ge_atTop 4] with n h hn
  have expo : n*(n+1) ≤ 8*((n/2)*(n/2)) := by
    have h1 : n ≤ 2*(n/2)+1 := by omega
    have h2 : 2 ≤ n/2 := by omega
    nlinarith [Nat.mul_le_mul h1 (Nat.add_le_add_right h1 1)]
  have hbig : (n+2)^((C+1)*(n+1)) < 2^((n/2)*(n/2)) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (8:ℕ) ≠ 0)).mp
    calc
      _ = ((n+2)^(8*(C+1)))^(n+1) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ < (2^n)^(n+1) := Nat.pow_lt_pow_left h (by omega)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm ((n/2)*(n/2))]
        exact Nat.pow_le_pow_right (by decide) expo
  have fact : n.factorial ≤ (n+2)^(n+1) :=
    (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left (by omega : n ≤ n+2) n).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  apply Nat.lt_of_mul_lt_mul_right (a := n.factorial)
  calc
    _ ≤ (n+2)^(C*(n+1)) * (n+2)^(n+1) := Nat.mul_le_mul_left _ fact
    _ = (n+2)^((C+1)*(n+1)) := by rw [← pow_add,Nat.add_mul,one_mul]
    _ < 2^((n/2)*(n/2)) := hbig
    _ ≤ _ := (labelled_lower n).trans (labelled_upper n)

private theorem absorb (a n : ℕ) : a ≤ (n+2)^a :=
  (Nat.lt_two_pow_self (n:=a)).le.trans (Nat.pow_le_pow_left (by omega) a)

private theorem poly_bound (p : ℤ[X]) :
    ∃ C : ℕ, ∀ n : ℕ, (p.eval (n:ℤ)).natAbs ≤ (n+2)^C := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨a+b+1, fun n => ?_⟩
    rw [eval_add]
    have l : (p.eval (n:ℤ)).natAbs ≤ (n+2)^(a+b) :=
      (ha n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have r : (q.eval (n:ℤ)).natAbs ≤ (n+2)^(a+b) :=
      (hb n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    apply (Int.natAbs_add_le _ _).trans
    rw [pow_succ]
    exact (Nat.add_le_add l r).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))
  | monomial k a =>
    refine ⟨a.natAbs+k, fun n => ?_⟩
    rw [eval_monomial,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul (absorb a.natAbs n) (Nat.pow_le_pow_left (by omega) k)

/-- Clear the leading integer coefficient by using its absolute value
at least one, then apply the recurrence one step at a time. -/
theorem recurrence_growth {a : ℕ → ℤ} (ha : PRecursive a) :
    ∃ C : ℕ, ∀ n : ℕ, (a n).natAbs ≤ (n+2)^(C*(n+1)) := by
  obtain ⟨k,p,q,hk,hrec⟩ := ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hrec
  choose b hb using (fun i : Fin k => poly_bound (q i))
  let B := Finset.univ.sup b
  let A := (Finset.range (N+k)).sup fun i => (a i).natAbs
  let C := A + k + B
  refine ⟨C, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases start : m < N+k
    · have top : (a m).natAbs ≤ A :=
        Finset.le_sup (f:=fun i => (a i).natAbs) (Finset.mem_range.mpr start)
      apply top.trans
      apply (absorb A m).trans
      apply Nat.pow_le_pow_right (by omega)
      rw [Nat.mul_add,Nat.mul_one]
      dsimp [C]
      omega
    let n := m-k
    have mn : n+k = m := by dsimp [n]; omega
    have nm : n ≤ m := by omega
    obtain ⟨nz,eq⟩ := hN n (by omega)
    rw [mn] at eq
    have lead : (a m).natAbs ≤ (p.eval (n:ℤ) * a m).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nz)
    apply lead.trans
    rw [eq]
    apply (Int.natAbs_sum_le _ _).trans
    have term (i : Fin k) :
        ((q i).eval (n:ℤ) * a (n+i.val)).natAbs ≤ (m+2)^B * (m+2)^(C*m) := by
      have prev : n + i.val < m := by omega
      rw [Int.natAbs_mul]
      apply Nat.mul_le_mul
      · apply (hb i n).trans
        apply (Nat.pow_le_pow_left (by omega : n+2 ≤ m+2) (b i)).trans
        exact Nat.pow_le_pow_right (by omega) (Finset.le_sup (f:=b) (Finset.mem_univ i))
      · apply (ih (n+i.val) prev).trans
        apply (Nat.pow_le_pow_left (by omega : n+i.val+2 ≤ m+2) _).trans
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ prev)
    calc
      _ ≤ ∑ _i : Fin k, (m+2)^B * (m+2)^(C*m) := Finset.sum_le_sum (fun i _ => term i)
      _ = k * ((m+2)^B * (m+2)^(C*m)) := by simp
      _ ≤ (m+2)^k * ((m+2)^B * (m+2)^(C*m)) := Nat.mul_le_mul_right _ (absorb k m)
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        apply Nat.pow_le_pow_right (by omega)
        rw [Nat.mul_add,Nat.mul_one]
        dsimp [C]
        omega

/-- Integer coefficients strictly smaller than the base in absolute value
cannot give a nontrivial zero, even if the coefficients have mixed signs. -/
private theorem zero_digits (d b : ℕ) (c : ℕ → ℤ)
    (small : ∀ i < d, (c i).natAbs < b)
    (eq : ∑ i ∈ Finset.range d, c i * (b : ℤ)^i = 0) :
    ∀ i < d, c i = 0 := by
  induction d generalizing c with
  | zero => intro i hi; omega
  | succ d ih =>
    have sm := small 0 (Nat.succ_pos _)
    have hb : (b : ℤ) ≠ 0 := by omega
    have split : (∑ i ∈ Finset.range d, c (i+1) * (b:ℤ)^i) * b + c 0 = 0 := by
      rw [Finset.sum_range_succ'] at eq
      simpa only [Finset.sum_mul, pow_succ, ← mul_assoc, pow_zero, mul_one] using eq
    have div : (b : ℤ) ∣ c 0 := by
      refine ⟨-(∑ i ∈ Finset.range d, c (i+1) * (b:ℤ)^i), ?_⟩
      rw [mul_neg, mul_comm]
      exact (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact split))
    have zero : c 0 = 0 := by
      by_contra nz
      exact sm.not_ge (Int.natAbs_le_of_dvd_ne_zero div nz)
    rw [zero,add_zero] at split
    have tail := (mul_eq_zero.mp split).resolve_right hb
    intro i hi
    cases i with
    | zero => exact zero
    | succ i =>
      exact ih (fun j => c (j+1)) (fun j hj => small (j+1) (by omega)) tail i (by omega)

/-- The obstruction applies to any counting sequence satisfying the
growth condition, without an assumption on signs or a fixed leading term. -/
theorem growth_obstruction {u : ℕ → ℕ}
    (fast : ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, (n+2)^(C*(n+1)) < u n) : ¬ HasFormula u := by
  rintro ⟨d,c,recurs,nontriv,eq⟩
  have small : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range d, (c i n).natAbs < u n := by
    apply (eventually_all_finset (Finset.range d)).2
    intro i hi
    obtain ⟨C,hC⟩ := recurrence_growth (recurs i (Finset.mem_range.mp hi))
    filter_upwards [fast C] with n hn
    exact lt_of_le_of_lt (hC n) hn
  obtain ⟨n,⟨i,hi,ne⟩,bounds,hn⟩ := (nontriv.and_eventually (small.and eq)).exists
  exact ne (zero_digits d (u n) (fun j => c j n)
    (fun j hj => bounds j (Finset.mem_range.mpr hj)) hn i hi)

/-- The chosen class includes every integer-valued P-recursive count
via the degree-one relation u(n) - a(n) = 0. -/
theorem hasFormula_of_pRecursive {u : ℕ → ℕ} (h : PRecursive (fun n => (u n : ℤ))) :
    HasFormula u := by
  have minusOne : PRecursive (fun _ => -1) := by
    refine ⟨1,1,fun _ => 1,by decide,?_⟩
    exact Eventually.of_forall (fun n => by simp)
  let c : ℕ → ℕ → ℤ := fun i n => if i = 0 then u n else -1
  refine ⟨2,c,?_,?_,?_⟩
  · intro i hi
    by_cases e : i = 0
    · simpa [c,e] using h
    · simpa [c,e] using minusOne
  · apply Eventually.frequently
    exact Eventually.of_forall (fun n => ⟨1,by decide,by simp [c]⟩)
  · exact Eventually.of_forall (fun n => by simp [c,Finset.sum_range_succ])

theorem not_pRecursive : ¬ PRecursive (fun n => (graphCount n : ℤ)) :=
  fun h => growth_obstruction graph_growth (hasFormula_of_pRecursive h)

/-- An explicit consequence. No fixed positive power of the graph count
can be given by a quotient of two P-recursive sequences with nonvanishing
denominator. Even an identity valid only eventually is impossible. -/
theorem no_radical_quotient {a b : ℕ → ℤ} (ha : PRecursive a) (hb : PRecursive b)
    (nonzero : ∃ᶠ n : ℕ in atTop, b n ≠ 0) {k : ℕ} (hk : 0 < k) :
    ¬ (∀ᶠ n : ℕ in atTop, b n * (graphCount n : ℤ)^k = a n) := by
  intro eq
  apply growth_obstruction graph_growth
  have negB : PRecursive (fun n => -b n) := by
    obtain ⟨l,p,q,hl,recb⟩ := hb
    refine ⟨l,p,q,hl,?_⟩
    filter_upwards [recb] with n ht
    exact ⟨ht.1, by simp only [mul_neg, Finset.sum_neg_distrib, ht.2]⟩
  have zero : PRecursive (fun _ => 0) :=
    ⟨1,1,fun _ => 0,by decide,Eventually.of_forall (fun _ => by simp)⟩
  let c : ℕ → ℕ → ℤ := fun i n => if i = 0 then a n else if i = k then -b n else 0
  refine ⟨k+1,c,?_,?_,?_⟩
  · intro i _
    by_cases hi : i = 0
    · simpa [c,hi] using ha
    by_cases he : i = k
    · simpa [c,he,hk.ne'] using negB
    · simpa [c,hi,he] using zero
  · exact nonzero.mono (fun n hn => ⟨k,by omega,by simp [c,hk.ne',hn]⟩)
  · filter_upwards [eq] with n hn
    have low : (∑ i ∈ Finset.range k, c i n * (graphCount n : ℤ)^i) = a n := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk)]
      · simp [c]
      · intro j hj ne
        simp [c,ne,(Finset.mem_range.mp hj).ne]
    rw [Finset.sum_range_succ,low]
    simp [c,hk.ne',hn]

end GraphFormula

theorem OMA.solution : type_of% @OMA.S_mse_4805933.main :=
  GraphFormula.growth_obstruction GraphFormula.graph_growth
