import OMAReductions.R_oeis_a109812_R2_H1_R2
import Mathlib

open Finset OMA.S_oeis_a109812 OMA.R_oeis_a109812_R2
open scoped FinsetFamily
/-!
The dyadic block approach is inspired by @koganei's A109812 work described
in the PR for oeis-a109812.R2.H1.R1. The key strengthening here is to
track a bound for complementary pairs in any two blocks, then use that
same bound to control each right half. If the inverse coefficient is s ≥ 1,
the next inverse coefficient is at least (1+s)^2/2. This yields geometric
decay in block units. For small thresholds we use the four functions theorem.
-/
namespace BitTail

private def bits (x : ℕ) := x.bitIndices.toFinset
private theorem inj : Function.Injective bits := by
  intro a b e
  apply Nat.eq_of_testBit_eq
  intro i
  have h : i ∈ bits a ↔ i ∈ bits b := by rw [e]
  simpa [bits] using h

private lemma diff (x y : ℕ) :
    ∃ d, bits d = bits x \ bits y ∧ d &&& x = d ∧ d &&& y = 0 := by
  let d := x ^^^ (x &&& y)
  refine ⟨d, ?_, ?_, ?_⟩
  · ext i
    simp only [bits, List.mem_toFinset,Nat.mem_bitIndices,mem_sdiff,d,
      Nat.testBit_xor,Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> decide
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [d,Nat.testBit_xor,Nat.testBit_and,Nat.zero_testBit]
    cases x.testBit i <;> cases y.testBit i <;> decide


private def valid (n : ℕ) := {m : ℕ | 1 ≤ m ∧ m ∉ terms n ∧ m &&& (terms n).getLast! = 0}
private noncomputable def pick (n : ℕ) := sInf (valid n)
private lemma step (n : ℕ) : terms (n+1) = terms n ++ [pick n] := rfl

private lemma fresh (n : ℕ) : pick n ∈ valid n := by
  apply Nat.sInf_mem
  let k := (terms n).sum + (terms n).getLast! + 1
  have h : (terms n).sum < 2^k ∧ (terms n).getLast! < 2^k := by
    have := Nat.lt_two_pow_self (n := k)
    unfold k at *
    omega
  refine ⟨2^k,Nat.one_le_two_pow,fun hm => ?_,?_⟩
  · exact (not_le.mpr h.1) (List.single_le_sum (fun a _ => Nat.zero_le a) _ hm)
  · rw [Nat.two_pow_and,Nat.testBit_eq_false_of_lt h.2]
    simp

private lemma smaller (n d : ℕ) (hd : d < pick n) (he : d &&& (terms n).getLast! = 0) :
    d = 0 ∨ d ∈ terms n := by
  by_contra! h
  exact hd.not_ge (Nat.sInf_le (s := valid n) ⟨by omega,h.2,he⟩)

private lemma down (n y d : ℕ) (hy : y ∈ terms n) (hd : d &&& y = d) :
    d = 0 ∨ d ∈ terms n := by
  have le : d ≤ y := hd ▸ (Nat.and_le_right (n := d) (m := y))
  induction n with
  | zero => simp [terms] at hy ⊢; omega
  | succ n ih =>
    rw [step] at hy ⊢
    simp only [List.mem_append,List.mem_singleton] at hy ⊢
    rcases hy with h|rfl
    · exact (ih h).imp_right Or.inl
    rcases le.eq_or_lt with e|e
    · exact .inr (.inr e)
    have dis : d &&& (terms n).getLast! = 0 := by
      calc
        _ = (d &&& pick n) &&& (terms n).getLast! := by rw [hd]
        _ = 0 := by rw [Nat.and_assoc,(fresh n).2.2]; simp
    exact (smaller n d e dis).imp_right Or.inl


private noncomputable def S (n : ℕ) := insert 0 (terms n).toFinset
private def cut (A : Finset ℕ) (k : ℕ) (b : Bool) := A.filter fun x => x.testBit k = b
@[simp] private lemma memcut {A : Finset ℕ} {k x : ℕ} {b : Bool} :
    x ∈ cut A k b ↔ x ∈ A ∧ x.testBit k = b := mem_filter

private lemma splitC (A : Finset ℕ) (k : ℕ) :
    (cut A k false).card + (cut A k true).card = A.card := by
  simpa [cut] using card_filter_add_card_filter_not (s := A) (fun x => x.testBit k = false)

private def Block (n k : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ S n ∧ ∀ x ∈ A, ∀ z ∈ S n, (∀ i ≥ k, z.testBit i = x.testBit i) → z ∈ A

private lemma whole (n k : ℕ) : Block n k (S n) :=
  ⟨Subset.rfl,fun _ _ _ hz _ => hz⟩

private lemma half {n k : ℕ} {A : Finset ℕ} (h : Block n (k+1) A) (b : Bool) :
    Block n k (cut A k b) := by
  refine ⟨fun x hx => h.1 (memcut.mp hx).1,?_⟩
  intro x hx z hz e
  obtain ⟨ha,hb⟩ := memcut.mp hx
  exact memcut.mpr ⟨h.2 x ha z hz (fun i hi => e i (by omega)),(e k le_rfl).trans hb⟩

private lemma mono {n k : ℕ} {A : Finset ℕ} (h : Block n (k+1) A) :
    (cut A k true).card ≤ (cut A k false).card := by
  apply card_le_card_of_injOn (fun x => x ^^^ (2^k))
  · intro x hx
    obtain ⟨ha,hb⟩ := memcut.mp hx
    have hx' := h.1 ha
    simp only [S,mem_insert,List.mem_toFinset] at hx'
    have hx'' : x ∈ terms n := hx'.resolve_left (by intro e; simp [e] at hb)
    have sub : (x ^^^ 2^k) &&& x = x ^^^ 2^k := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : k = i
      · subst i; simp [Nat.testBit_and,Nat.testBit_xor,hb]
      simp [Nat.testBit_and,Nat.testBit_xor,e]
    refine memcut.mpr ⟨h.2 x ha _ (by simpa [S] using down n x _ hx'' sub) ?_,?_⟩
    · intro i hi
      simp [Nat.testBit_xor,show k ≠ i by omega]
    · simp [Nat.testBit_xor,hb]
  · intro x _ y _ e
    simpa using congrArg (fun z : ℕ => z ^^^ 2^k) e

private def Covers (k : ℕ) (B : Finset ℕ) (y : ℕ) : Prop :=
  ∃ z ∈ B, ∀ i < k, z.testBit i ≠ y.testBit i

private lemma complement {n k x y : ℕ} {A : Finset ℕ} (h : Block n (k+1) A)
    (hx : x ∈ cut A k true) (dis : x &&& y = 0)
    (low : ∀ z < x, z &&& y = 0 → z ∈ S n) : Covers k (cut A k false) y := by
  obtain ⟨ha,hb⟩ := memcut.mp hx
  let z := ((x >>> (k+1)) <<< (k+1)) ||| ((2^k-1) ^^^ (y % 2^k))
  have bits (i : ℕ) : z.testBit i =
      if i < k then !(y.testBit i) else if i = k then false else x.testBit i := by
    simp only [z,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
    rcases lt_trichotomy i k with l|rfl|g
    · simp [l,show ¬i ≥ k+1 by omega]
    · simp
    · simp [g.ne',show i ≥ k+1 by omega,show k+1+(i-(k+1))=i by omega,g.not_gt]
  have eq : ∀ i ≥ k+1, z.testBit i = x.testBit i := by
    intro i hi; simp [bits,show ¬ i < k by omega,show i ≠ k by omega]
  have f : z.testBit k = false := by simp [bits]
  have hz : z ∈ S n := by
    apply low z (Nat.lt_of_testBit k f hb eq)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit]
    rcases lt_trichotomy i k with l|rfl|g
    · simp [bits,l]
    · simp [f]
    · rw [eq i g,← Nat.testBit_and,dis,Nat.zero_testBit]
  exact ⟨z,memcut.mpr ⟨h.2 x ha z hz eq,f⟩,fun i hi => by simp [bits,hi]⟩

private lemma parents (n : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (p0 : ¬ P 0) (p1 : ¬ P 1)
    (edge : ∀ j < n, P (pick j) → Q (terms j).getLast!) :
    ((S n).filter P).card ≤ ((S n).filter Q).card := by
  suffices aux : ∀ j ≤ n, ∃ Y : Finset ℕ,
      ((S j).filter P).card ≤ Y.card ∧ (terms j).getLast! ∉ Y ∧ Y ⊆ (S j).filter Q by
    obtain ⟨_,a,_,b⟩ := aux n le_rfl
    exact a.trans (card_le_card b)
  intro j
  induction j with
  | zero => intro _; exact ⟨∅,by simp [S,terms,filter_insert,p0,p1,filter_singleton],by simp,empty_subset _⟩
  | succ j ih =>
    intro hj
    obtain ⟨Y,hc,hl,hy⟩ := ih (by omega)
    let v := (terms j).getLast!
    have hv : v ∈ terms j := by rw [show v = _ from indexed_last j]; exact indexed_mem j
    have old : pick j ∉ Y := by
      intro h
      have hh := (mem_filter.mp (hy h)).1
      simp [S,Nat.ne_of_gt (show 0 < pick j from (fresh j).1),(fresh j).2.1] at hh
    have last : (terms (j+1)).getLast! = pick j := by simp [step,List.getLast!_eq_getLast?_getD]
    have up : S (j+1) = insert (pick j) (S j) := by simp [S,step,insert_comm]
    have sub : Y ⊆ (S (j+1)).filter Q := hy.trans (filter_subset_filter Q (by rw [up]; exact subset_insert _ _))
    by_cases big : P (pick j)
    · refine ⟨insert v Y,?_,?_,insert_subset ?_ sub⟩
      · rw [up,filter_insert,if_pos big,card_insert_of_notMem (show v ∉ Y from hl)]
        exact (card_insert_le _ _).trans (Nat.succ_le_succ hc)
      · rw [last,mem_insert]
        exact not_or.mpr ⟨fun e => (fresh j).2.1 (e.symm ▸ hv),old⟩
      · exact mem_filter.mpr ⟨by rw [up]; simp [S,hv],edge j hj big⟩
    · exact ⟨Y,by rwa [up,filter_insert,if_neg big],last.symm ▸ old,sub⟩

private lemma inc {i j : ℕ} (h : i ≤ j) : S i ⊆ S j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    apply ih.trans
    intro x hx
    simp [S,step] at hx ⊢
    tauto

open scoped Classical
private def Rate (n k : ℕ) (s : ℝ) : Prop :=
  ∀ A B, Block n k A → Block n k B →
    (n+2 : ℝ) * s * ((A.filter (Covers k B)).card : ℝ) ≤ (A.card : ℝ) * B.card

private lemma ratio {n k : ℕ} {s : ℝ} (r : Rate n k s) (hs : 0 ≤ s)
    {A : Finset ℕ} (ha : Block n (k+1) A) :
    s * ((cut A k true).card : ℝ) ≤ (cut A k false).card := by
  by_cases hk : k = 0
  · subst k
    by_cases h : s ≤ 1
    · exact le_trans (mul_le_of_le_one_left (by positivity) h) (by exact_mod_cast mono ha)
    have one : (1:ℕ) ∈ S n := inc (Nat.zero_le n) (by simp [S,terms])
    have u := r (S n) (S n) (whole n 0) (whole n 0)
    have e : (S n).filter (Covers 0 (S n)) = S n :=
      filter_true_of_mem fun _ _ => ⟨1,one,by simp⟩
    rw [e] at u
    have hp : (0:ℝ) < (S n).card := by exact_mod_cast card_pos.mpr ⟨1,one⟩
    have size : (S n).card ≤ n+2 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ
        ((terms n).toFinset_card_le.trans_eq (length_terms n)))
    have size' : ((S n).card : ℝ) ≤ n+2 := by exact_mod_cast size
    have a := le_of_mul_le_mul_right u hp
    exfalso
    nlinarith
  have u := r (S n) _ (whole n k) (half ha false)
  have size : ((S n).card : ℝ) ≤ (n+2 : ℝ) := by
    exact_mod_cast (show (S n).card ≤ n+2 from
      (card_insert_le _ _).trans (Nat.succ_le_succ
        ((terms n).toFinset_card_le.trans_eq (length_terms n))))
  have count : (cut A k true).card ≤ ((S n).filter (Covers k (cut A k false))).card := by
    have e : (S n).filter (fun x => x ∈ cut A k true) = cut A k true := by
      ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => ha.1 (memcut.mp h).1)
    apply le_trans (le_of_eq (congrArg card e.symm))
    apply parents
    · simp
    · have h1 : (1:ℕ).testBit k = false :=
        Nat.testBit_eq_false_of_lt (one_lt_pow₀ (by decide) hk)
      simp [h1]
    intro j hj h
    apply complement ha h (fresh j).2.2
    intro z hz he
    apply inc hj.le
    simpa [S] using smaller j z hz he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+2 by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by positivity)).trans
    (u.trans (mul_le_mul_of_nonneg_right size (by positivity)))

private lemma algebra {a b c d s : ℝ} (_b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (ab : b ≤ a) (cd : d ≤ c) (hs : 1 ≤ s) (hb : s*b ≤ a) (hd : s*d ≤ c) :
    ((s+1)^2/2)*(a*d+b*c) ≤ s*((a+b)*(c+d)) := by
  have p : (s-1)*(a+b) ≤ (s+1)*(a-b) := by linarith
  have q : (s-1)*(c+d) ≤ (s+1)*(c-d) := by linarith
  have l := mul_le_mul p q (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))
  linarith only [l]

private lemma grow {n k : ℕ} {s : ℝ} (r : Rate n k s) (hs : 0 < s) :
    Rate n (k+1) (if s < 1 then 2*s else (s+1)^2/2) := by
  intro A B ha hb
  let a := cut A k false
  let b := cut A k true
  let c := cut B k false
  let d := cut B k true
  let T := A.filter (Covers (k+1) B)
  have part (v : Bool) : cut T k v ⊆ (cut A k v).filter (Covers k (cut B k (!v))) := by
    intro y hy
    obtain ⟨hy,e⟩ := memcut.mp hy
    obtain ⟨hy,z,hz,comp⟩ := mem_filter.mp hy
    have f := comp k (Nat.lt_succ_self _)
    rw [e] at f
    refine mem_filter.mpr ⟨memcut.mpr ⟨hy,e⟩,z,memcut.mpr ⟨hz,?_⟩,fun i hi => comp i (by omega)⟩
    cases v <;> simpa using f
  have u (v : Bool) : (n+2 : ℝ) * s * ((cut T k v).card : ℝ) ≤
      ((cut A k v).card : ℝ) * (cut B k (!v)).card :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (part v)) (by positivity))
      (r _ _ (half ha v) (half hb (!v)))
  have v : (n+2 : ℝ) * s * (T.card : ℝ) ≤ (a.card : ℝ)*d.card + b.card*(c.card : ℝ) := by
    rw [← splitC T k,Nat.cast_add,mul_add]
    exact add_le_add (u false) (u true)
  rw [← splitC A k,← splitC B k,Nat.cast_add,Nat.cast_add]
  change _ * (T.card : ℝ) ≤ ((a.card : ℝ)+b.card)*((c.card : ℝ)+d.card)
  have ab : (b.card : ℝ) ≤ a.card := by exact_mod_cast mono ha
  have cd : (d.card : ℝ) ≤ c.card := by exact_mod_cast mono hb
  split
  · nlinarith only [v,mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr cd)]
  · rename_i h
    have w := algebra (by positivity) (by positivity) ab cd (le_of_not_gt h)
      (ratio r hs.le ha) (ratio r hs.le hb)
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (s+1)^2/2 by positivity),
      w]


private lemma weaker {n k : ℕ} {a b : ℝ} (r : Rate n k a) (e : b ≤ a) : Rate n k b := by
  intro A B ha hb
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity))
    (by positivity)) (r _ _ ha hb)

private lemma dyadic (n k : ℕ) : Rate n k (2^k/(n+2 : ℝ)) := by
  induction k with
  | zero =>
    intro A B _ _
    rw [pow_zero,mul_one_div_cancel (by positivity : (n+2 : ℝ) ≠ 0),one_mul]
    by_cases e : B = ∅
    · simp [e,Covers]
    have p : 1 ≤ (B.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    exact le_trans (by exact_mod_cast card_filter_le A (Covers 0 B))
      (le_mul_of_one_le_right (by positivity) p)
  | succ k ih =>
    apply weaker (grow ih (by positivity))
    rw [pow_succ,mul_div_right_comm]
    split
    · exact le_of_eq (mul_comm _ _)
    · nlinarith [sq_nonneg (2^k/(n+2 : ℝ)-1)]

private lemma squareRate {n k : ℕ} {s : ℝ} (r : Rate n k s) (hs : 1 ≤ s) :
    Rate n (k+1) ((s+1)^2/2) := by
  simpa only [if_neg hs.not_gt] using grow r (by linarith)


private lemma chord (x : ℝ) (lo : 1 ≤ x) (hi : x ≤ 2) :
    (2:ℝ) ^ (4*x/3) ≤ ((((x+1)^2/2)+1)/2)^2+1/2 := by
  have ends (z b : ℝ) (p : (2:ℝ)^(z*3) ≤ b^3) : (2:ℝ)^z ≤ b := by
    apply le_of_not_gt
    intro h
    rw [show z*3 = z*(↑(3:ℕ) : ℝ) by norm_num,Real.rpow_mul_natCast (by norm_num)] at p
    exact (not_lt.mpr p) ((show Odd 3 by decide).strictMono_pow h)
  have e1 : (2:ℝ)^(4/3:ℝ) ≤ 13/5 := by
    apply ends; rw [show (4/3:ℝ)*3 = ↑(4:ℕ) by norm_num,Real.rpow_natCast]; norm_num
  have e2 : (2:ℝ)^(8/3:ℝ) ≤ 32/5 := by
    apply ends; rw [show (8/3:ℝ)*3 = ↑(8:ℕ) by norm_num,Real.rpow_natCast]; norm_num
  have h := convexOn_exp.2 (Set.mem_univ (Real.log 2*(4/3)))
    (Set.mem_univ (Real.log 2*(8/3))) (show 0 ≤ 2-x by linarith)
    (show 0 ≤ x-1 by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (2-x)*(Real.log 2*(4/3))+(x-1)*(Real.log 2*(8/3)) =
    Real.log 2*(4*x/3) by ring] at h
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at e1 e2 ⊢
  apply h.trans
  have u : 0 ≤ x-1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left e1 (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left e2 u, sq_nonneg (35*(x-1)-8),pow_nonneg u 3,pow_nonneg u 4]

private lemma rapid (n k : ℕ) (x : ℝ) (ex : x = 2^k/(n+2:ℝ))
    (lo : 1 ≤ x) (hi : x ≤ 2) (j : ℕ) :
    Rate n (k+1+j) (((2:ℝ)^(2*x/3))^(2^j:ℕ)) := by
  let q := (2:ℝ)^(2*x/3)
  let s := (x+1)^2/2
  have hq : 1 ≤ q := Real.one_le_rpow (by norm_num) (by linarith)
  have hs : 2 ≤ s := by unfold s; nlinarith
  have h2 : q^2 ≤ ((s+1)/2)^2+1/2 := by
    unfold q
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (2*x/3)*(↑(2:ℕ) : ℝ) = 4*x/3 by push_cast; ring]
    exact chord x lo hi
  have r : Rate n (k+1) s := squareRate (ex.symm ▸ dyadic n k : Rate n k x) lo
  cases j with
  | zero =>
    simp only [Nat.add_zero,pow_zero,pow_one]
    exact weaker r (show q ≤ s by nlinarith)
  | succ j =>
    suffices aux : ∀ i : ℕ, Rate n (k+1+i.succ) (2*q^(2^i.succ:ℕ)-1) by
      exact weaker (aux j) (by change q^(2^j.succ:ℕ) ≤ _; linarith [one_le_pow₀ hq (n := 2^j.succ)])
    intro i
    induction i with
    | zero =>
      apply weaker (squareRate r (by linarith))
      norm_num
      linarith
    | succ i ih =>
      have p := one_le_pow₀ hq (n := 2^i.succ)
      apply weaker (squareRate ih (by linarith))
      rw [pow_succ 2 i.succ,pow_mul]
      nlinarith


private def above (A : Finset ℕ) (k m : ℕ) := A.filter fun x => m ≤ x % 2^k

private lemma digit (x k : ℕ) :
    x % 2^(k+1) = x % 2^k + if x.testBit k then 2^k else 0 := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^k) with e|e <;> simp [e]

private lemma first (A : Finset ℕ) (k m : ℕ) (h : m ≤ 2^k) :
    (above A (k+1) m).card =
      (above (cut A k false) k m).card + (cut A k true).card := by
  rw [← splitC (above A (k+1) m) k]
  congr 1
  · apply congrArg card
    ext x
    simp only [memcut,above,mem_filter,digit]
    cases x.testBit k <;> simp
  · apply congrArg card
    ext x
    simp only [memcut,above,mem_filter,digit]
    cases x.testBit k <;> simp [h.trans (Nat.le_add_left _ _)]

private lemma second (A : Finset ℕ) (k m : ℕ) (h : 2^k ≤ m) :
    above A (k+1) m = above (cut A k true) k (m-2^k) := by
  ext x
  simp only [above,mem_filter,memcut,digit]
  have t := Nat.mod_lt x (show 0 < 2^k by positivity)
  cases x.testBit k <;> simp
  omega

private lemma tail {n b : ℕ} {q : ℝ} (hq : 1 < q)
    (rate : ∀ j : ℕ, Rate n (b+j) (q^(2^j:ℕ))) (j m : ℕ)
    (hm : m ≤ 2^j) (A : Finset ℕ) (ha : Block n (b+j) A) :
    (q^(2^j:ℕ)-1)*((above A (b+j) (2^b*m)).card : ℝ) ≤
      (q^(2^j-m:ℕ)-1)*(A.card : ℝ) := by
  induction j generalizing A m with
  | zero =>
    rw [pow_zero] at hm
    interval_cases m
    · simp [above]
    · have e : above A b (2^b) = ∅ := by
        ext x
        simp [above, Nat.mod_lt x (show 0 < 2^b by positivity)]
      simp [e]
  | succ j ih =>
    let L := cut A (b+j) false
    let R := cut A (b+j) true
    have ratio' : q^(2^j:ℕ) * (R.card : ℝ) ≤ L.card :=
      ratio (rate j) (pow_nonneg (by linarith) _) ha
    have c : (A.card : ℝ) = L.card + (R.card : ℝ) := by
      exact_mod_cast (splitC A (b+j)).symm
    have pos : 0 ≤ q^(2^j:ℕ)+1 := by have : 0 < q := by linarith
                                     positivity
    rw [c,pow_succ 2 j,pow_mul q]
    rw [pow_succ] at hm
    by_cases h : m ≤ 2^j
    · have h' : 2^b*m ≤ 2^(b+j) := by rw [pow_add]; exact Nat.mul_le_mul_left _ h
      rw [show b+j.succ = b+j+1 from rfl,first A _ _ h',Nat.cast_add,
        show 2^j*2-m = 2^j + (2^j-m) by omega,pow_add q]
      have a := ih m h L (half ha false)
      have u : q^(2^j-m:ℕ) ≤ q^(2^j:ℕ) :=
        pow_le_pow_right₀ hq.le (Nat.sub_le _ _)
      change _ * (((above L _ _).card : ℝ) + R.card) ≤ _
      linarith only [mul_le_mul_of_nonneg_left a pos,
        mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr ratio')]
    · have h' : 2^(b+j) ≤ 2^b*m := by rw [pow_add]; exact Nat.mul_le_mul_left _ (by omega)
      rw [show b+j.succ = b+j+1 from rfl,second A _ _ h',
        show 2^b*m-2^(b+j) = 2^b*(m-2^j) by rw [pow_add,Nat.mul_sub],
        show 2^j*2-m = 2^j-(m-2^j) by omega]
      have a := ih (m-2^j) (by omega) R (half ha true)
      have u : 1 ≤ q^(2^j-(m-2^j):ℕ) := one_le_pow₀ hq.le
      change _ * ((above R _ _).card : ℝ) ≤ _
      linarith only [mul_le_mul_of_nonneg_left a pos,
        mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr ratio')]


private lemma globalTail {n b : ℕ} {q : ℝ} (hq : 1 < q)
    (rate : ∀ j : ℕ, Rate n (b+j) (q^(2^j:ℕ))) (m : ℕ) :
    q^m * (((S n).filter fun x => 2^b*m ≤ x).card : ℝ) ≤ (n+2:ℝ) := by
  let j := (S n).sum id + m
  have hj := Nat.lt_two_pow_self (n := j)
  have hm : m ≤ 2^j := le_trans (Nat.le_add_left _ _) hj.le
  have e : above (S n) (b+j) (2^b*m) = (S n).filter fun x => 2^b*m ≤ x := by
    apply filter_congr
    intro x hx
    have v : x ≤ j := le_trans (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx)
      (Nat.le_add_right _ _)
    rw [Nat.mod_eq_of_lt ((v.trans_lt hj).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))]
  have h := tail hq rate j m hm (S n) (whole _ _)
  rw [e] at h
  have size : ((S n).card : ℝ) ≤ (n+2 : ℝ) := by
    exact_mod_cast (show (S n).card ≤ n+2 from
      (card_insert_le _ _).trans (Nat.succ_le_succ
        ((terms n).toFinset_card_le.trans_eq (length_terms n))))
  apply le_trans _ size
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (one_lt_pow₀ hq (show (2:ℕ)^j ≠ 0 by positivity)))
  have w : q^m*(q^(2^j-m:ℕ)-1) ≤ q^(2^j:ℕ)-1 := by
    rw [mul_sub,← pow_add,Nat.add_sub_of_le hm,mul_one]
    exact sub_le_sub_left (one_le_pow₀ hq.le) _
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w (by positivity))

private lemma largeTail (n t : ℕ) (ht : 5 ≤ t) (hn : 4*t ≤ n+1) :
    2^t * ((terms n).toFinset.filter fun x => 4*(n+1)*t ≤ x).card ≤ n+1 := by
  let k := Nat.log 2 (n+2)+1
  let b := k+1
  let m := 4*(n+1)*t / 2^b
  let x := (2:ℝ)^k/(n+2:ℝ)
  let q := (2:ℝ)^(2*x/3)
  have hk : n+2 < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have ku : 2^k ≤ (n+2)*2 := by
    unfold k
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))
  have lo : 1 ≤ x := by
    rw [show x = _ from rfl,one_le_div (by positivity : (0:ℝ) < n+2)]
    exact_mod_cast hk.le
  have hi : x ≤ 2 := by
    unfold x
    rw [div_le_iff₀ (by positivity),mul_comm (2:ℝ)]
    exact_mod_cast ku
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have u := globalTail hq (b := b) (rapid n k x rfl lo hi) m
  have hm : 3*(n+2)*t < 2^b*m := by
    have r := Nat.mod_lt (4*(n+1)*t) (show 0 < 2^b by positivity)
    have d := Nat.mod_add_div (4*(n+1)*t) (2^b)
    have w : 2^b ≤ (n+2)*4 := by unfold b; rw [pow_succ]; omega
    have a : (n+2)*4+4*t < (n+2)*t := by nlinarith
    unfold m
    nlinarith only [a,w,r,d]
  have lt : (2:ℝ)^t < q^m := by
    unfold q x
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    unfold b at hm
    rw [pow_succ] at hm
    have hh : 3*((n:ℝ)+2)*t < (2:ℝ)^k*2*m := by exact_mod_cast hm
    field_simp
    linarith
  let F := (terms n).toFinset.filter fun x => 4*(n+1)*t ≤ x
  have sub : F ⊆ (S n).filter fun x => 2^b*m ≤ x := by
    intro y hy
    obtain ⟨h,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_insert_of_mem h,(Nat.mul_div_le _ _).trans e⟩
  change 2^t*F.card ≤ n+1
  by_cases empty : F.card = 0
  · simp [empty]
  have pos : (0:ℝ) < F.card := by exact_mod_cast Nat.pos_of_ne_zero empty
  have hw : (2:ℝ)^t * F.card < n+2 :=
    (mul_lt_mul_of_pos_right lt pos).trans_le
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sub)
        (pow_nonneg (by linarith) _)).trans u)
  exact Nat.le_of_lt_succ (by exact_mod_cast hw)

private lemma witness (n m : ℕ) (hm : 1 < m) :
    ∃ Y : Finset ℕ, ((terms n).toFinset.filter fun x => m ≤ x).card ≤ Y.card ∧
      (terms n).getLast! ∉ Y ∧ ∀ y ∈ Y, y ∈ terms n ∧
        ∀ d < m, d &&& y = 0 → d = 0 ∨ d ∈ terms n := by
  induction n with
  | zero => exact ⟨∅,by simpa [terms] using hm,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨Y,hc,hl,hy⟩ := ih
    let v := (terms n).getLast!
    have hv : v ∈ terms n := by rw [show v = _ from indexed_last n]; exact indexed_mem n
    have old : pick n ∉ Y := fun h => (fresh n).2.1 (hy _ h).1
    have last : (terms (n+1)).getLast! = pick n := by
      simp [step,List.getLast!_eq_getLast?_getD]
    have sub (y) (h : y ∈ Y) : y ∈ terms (n+1) ∧
        ∀ d < m, d &&& y = 0 → d = 0 ∨ d ∈ terms (n+1) := by
      simp only [step,List.mem_append]
      exact ⟨.inl (hy y h).1,fun d hd e => ((hy y h).2 d hd e).imp_right Or.inl⟩
    by_cases big : m ≤ pick n
    · refine ⟨insert v Y,?_,?_,?_⟩
      · simp [step,filter_insert,big,show v ∉ Y from hl]
        exact (card_insert_le _ _).trans (Nat.succ_le_succ hc)
      · rw [last,mem_insert]
        exact not_or.mpr ⟨fun e => (fresh n).2.1 (e.symm ▸ hv),old⟩
      · intro y h
        rcases mem_insert.mp h with rfl|h
        · simp only [step,List.mem_append]
          exact ⟨.inl hv,fun d hd e => (smaller n d (hd.trans_le big) e).imp_right Or.inl⟩
        exact sub _ h
    · refine ⟨Y,?_,last.symm ▸ old,sub⟩
      simpa [step,big,filter_insert] using hc

private lemma estimate (n m : ℕ) (Y : Finset ℕ) (hy : ∀ y ∈ Y, y ∈ terms n ∧
    ∀ d < m, d &&& y = 0 → d = 0 ∨ d ∈ terms n) :
    Y.card * m ≤ (n+2)^2 := by
  let S := (insert 0 (terms n).toFinset).image bits
  have size : S.card ≤ n+2 :=
    card_image_le.trans ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((terms n).toFinset_card_le.trans_eq (length_terms n))))
  have inc (d : ℕ) (h : d = 0 ∨ d ∈ terms n) : bits d ∈ S :=
    mem_image_of_mem _ (by simpa using h : d ∈ insert 0 (terms n).toFinset)
  let A := Y.image bits
  let B := (range m).image bits
  have left : A \\ B ⊆ S := by
    intro u hu
    obtain ⟨_,ha,_,hb,rfl⟩ := mem_diffs.mp hu
    obtain ⟨y,h, rfl⟩ := mem_image.mp ha
    obtain ⟨z,_, rfl⟩ := mem_image.mp hb
    obtain ⟨d,e,f,_⟩ := diff y z
    rw [← e]
    exact inc _ (down n y d (hy y h).1 f)
  have right : B \\ A ⊆ S := by
    intro u hu
    obtain ⟨_,hb,_,ha,rfl⟩ := mem_diffs.mp hu
    obtain ⟨y,h,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨d,e,f,g⟩ := diff z y
    rw [← e]
    have le : d ≤ z := by simpa only [f] using (Nat.and_le_right (n := d) (m := z))
    exact inc _ ((hy y h).2 d (le.trans_lt (mem_range.mp hz)) g)
  have h := A.le_card_diffs_mul_card_diffs B
  rw [show A.card = Y.card from card_image_of_injective _ inj,
    show B.card = m by simp [B,card_image_of_injective _ inj]] at h
  rw [sq]
  exact h.trans (Nat.mul_le_mul
    ((card_le_card left).trans size) ((card_le_card right).trans size))

theorem bound (n m : ℕ) (hm : 1 < m) :
    ((terms n).toFinset.filter fun x => m ≤ x).card * m ≤ (n+1)^2 := by
  cases n with
  | zero => simp [terms,Finset.filter_eq_empty_iff.mpr (show ∀ a ∈ ({1} : Finset ℕ), ¬ m ≤ a by simp [hm])]
  | succ n =>
    obtain ⟨Y,hc,hl,hy⟩ := witness n m hm
    by_cases big : m ≤ pick n
    · let v := (terms n).getLast!
      have hv : v ∈ terms n := by rw [show v = _ from indexed_last n]; exact indexed_mem n
      refine le_trans (Nat.mul_le_mul_right m ?_) (estimate n m (insert v Y) ?_)
      · simp [step,filter_insert,big,show v ∉ Y from hl]
        exact (card_insert_le _ _).trans (Nat.succ_le_succ hc)
      · intro y h
        rcases mem_insert.mp h with rfl|h
        · exact ⟨hv,fun d hd e => smaller n d (hd.trans_le big) e⟩
        exact hy _ h
    · refine le_trans (Nat.mul_le_mul_right m ?_) (estimate n m Y hy)
      simpa [step,big,filter_insert] using hc

theorem firstFour (n t : ℕ) (ht : t ≤ 4) :
    2^t * ((terms n).toFinset.filter fun x => 4*(n+1)*t ≤ x).card ≤ n+1 := by
  by_cases e : t = 0
  · subst t
    simpa using ((terms n).toFinset_card_le.trans_eq (length_terms n))
  have ht' : 2^t ≤ 4*t := by interval_cases t <;> norm_num at *
  have h := bound n (4*(n+1)*t) (by nlinarith [show 1 ≤ t by omega])
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1 by omega)
  rw [sq] at h
  exact (Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_right _ ht')).trans
    (le_trans (by apply le_of_eq; ring) h)

theorem exponential (n t : ℕ) :
    2^t * ((terms n).toFinset.filter fun x => 4*(n+1)*t ≤ x).card ≤ n+1 := by
  by_cases ht : t ≤ 4
  · exact firstFour n t ht
  by_cases hn : 4*t ≤ n+1
  · exact largeTail n t (by omega) hn
  have h := bound n (4*(n+1)*t) (by nlinarith)
  have e : ((terms n).toFinset.filter fun x => 4*(n+1)*t ≤ x).card = 0 := by
    by_contra! pos
    have le := (Nat.le_mul_of_pos_left (4*(n+1)*t) (Nat.pos_of_ne_zero pos)).trans h
    nlinarith
  simp [e]

end BitTail

theorem OMA.solution : OMA.R_oeis_a109812_R2_H1_R2.H1 := BitTail.exponential
