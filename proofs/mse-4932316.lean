import OMAStatements.S_mse_4932316

-- Credit: @zebramaster
open OMA.S_mse_4932316
namespace UnitColors

def Q (u v : ℝ) := u^2 + u*v + v^2

lemma posQ (u v : ℝ) : 0 ≤ Q u v := by
  unfold Q
  nlinarith [sq_nonneg (u+v)]

/-- The weighted mean of the three squared distances is at most 1/3. -/
lemma triangle (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1) :
    Q u v ≤ 1/3 ∨ Q (u-1) v ≤ 1/3 ∨ Q u (v-1) ≤ 1/3 := by
  by_contra! hn
  obtain ⟨ha,hb,hc⟩ := hn
  have hw : (1-u-v)*(1/3) + u*(1/3) + v*(1/3) <
      (1-u-v)*Q u v + u*Q (u-1) v + v*Q u (v-1) := by
    by_cases hp : 0 < u
    · linarith only [mul_le_mul_of_nonneg_left ha.le (show 0 ≤ 1-u-v by linarith),
        mul_lt_mul_of_pos_left hb hp, mul_le_mul_of_nonneg_left hc.le hv]
    · have hz : u = 0 := by linarith
      by_cases hq : 0 < v
      · linarith only [mul_le_mul_of_nonneg_left ha.le (show 0 ≤ 1-u-v by linarith),
          mul_le_mul_of_nonneg_left hb.le hu, mul_lt_mul_of_pos_left hc hq]
      · have ht : v = 0 := by linarith
        rw [hz,ht] at ha
        norm_num [Q] at ha
  unfold Q at hw
  have hh := posQ (u-1/3) (v-1/3)
  unfold Q at hh
  linarith

lemma cover (u v : ℝ) : ∃ a b : ℤ, Q (u-a) (v-b) ≤ 1/3 := by
  let a := ⌊u⌋
  let b := ⌊v⌋
  have hu : (a:ℝ) ≤ u := Int.floor_le _
  have hv : (b:ℝ) ≤ v := Int.floor_le _
  by_cases h : u-a+(v-b) ≤ 1
  · rcases triangle (u-a) (v-b) (by linarith) (by linarith) h with h1|h2|h3
    · exact ⟨a,b,h1⟩
    · refine ⟨a+1,b,?_⟩
      push_cast
      convert h2 using 2; ring
    · refine ⟨a,b+1,?_⟩
      push_cast
      convert h3 using 2; ring
  · have ha : u < (a:ℝ)+1 := Int.lt_floor_add_one _
    have hb : v < (b:ℝ)+1 := Int.lt_floor_add_one _
    rcases triangle (a+1-u) (b+1-v) (by linarith) (by linarith) (by linarith) with h1|h2|h3
    · refine ⟨a+1,b+1,?_⟩
      push_cast
      unfold Q at *
      linarith
    · refine ⟨a,b+1,?_⟩
      push_cast
      unfold Q at *
      linarith
    · refine ⟨a+1,b,?_⟩
      push_cast
      unfold Q at *
      linarith

lemma lattice (a b : ℤ) (h : (7:ℤ) ∣ a+3*b) (hi : Q a b < 7) : Q a b = 0 := by
  obtain ⟨t,ht⟩ := h
  have hd : (7:ℤ) ∣ a^2+a*b+b^2 := by
    refine ⟨t*(a-2*b)+b^2,?_⟩
    linear_combination (a-2*b)*ht
  have hl : (0:ℤ) ≤ a^2+a*b+b^2 := by
    have hp := posQ a b
    unfold Q at hp
    exact_mod_cast hp
  unfold Q at hi ⊢
  have hu : a^2+a*b+b^2 < 7 := by exact_mod_cast hi
  exact_mod_cast (show a^2+a*b+b^2 = 0 by omega)


noncomputable section
def u (x : Space 2) := (6*x 0 - 2*Real.sqrt 3*x 1)/5
def v (x : Space 2) := 4*Real.sqrt 3*x 1/5

lemma scale (x y : Space 2) :
    Q (u x-u y) (v x-v y) = 36/25 * distSq x y := by
  simp only [Q,u,v,distSq,Fin.sum_univ_two]
  linear_combination (12/25 * (x 1-y 1)^2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma diffQ (x y a b : ℝ) : Q (x-a) (y-b) ≤ 2*Q x y + 2*Q a b := by
  have h := posQ (x+a) (y+b)
  unfold Q at *
  linarith

lemma seven : ∃ c : Space 2 → Fin 7, ∀ x y, 15/16 ≤ distSq x y →
    distSq x y ≤ 3/2 → c x ≠ c y := by
  choose a b h using fun x : Space 2 => cover (u x) (v x)
  refine ⟨fun x => (ZMod.finEquiv 7).symm ((↑(a x + 3*b x) : ZMod 7)), ?_⟩
  intro x y hl hh he
  have ht := (ZMod.finEquiv 7).symm.injective he
  have hd := ((ZMod.intCast_eq_intCast_iff _ _ 7).mp ht.symm).dvd
  have hd' : (7:ℤ) ∣ (a x-a y)+3*(b x-b y) := by
    convert hd using 1 <;> norm_num
    ring
  let A : ℝ := a x - (a y:ℝ)
  let B : ℝ := b x - (b y:ℝ)
  let X := u x-u y
  let Y := v x-v y
  have hr : Q (X-A) (Y-B) ≤ 4/3 := by
    have ht' := diffQ (u x-a x) (v x-b x) (u y-a y) (v y-b y)
    have hx := h x
    have hy := h y
    unfold X A Y B
    unfold Q at hx hy ht' ⊢
    linarith
  have hu : Q X Y = 36/25 * distSq x y := scale x y
  have ha : Q A B < 7 := by
    have hf := diffQ X Y (X-A) (Y-B)
    rw [sub_sub_cancel,sub_sub_cancel] at hf
    linarith
  have hz : Q A B = 0 := by
    have hz := lattice _ _ hd' (by push_cast; exact ha)
    push_cast at hz
    exact hz
  have hab : A = 0 ∧ B = 0 := by
    unfold Q at hz
    constructor <;> nlinarith [sq_nonneg (A+B), sq_nonneg A, sq_nonneg B]
  rw [hab.1,hab.2,sub_zero,sub_zero] at hr
  linarith
end

lemma finitePalette (n : ℕ) : ∃ k, colorable n k := by
  let E := Fintype.equivFin (Fin n → ZMod (n+3))
  refine ⟨_, fun x => E (fun i => (⌊((n:ℝ)+1)*x i⌋ : ZMod (n+3))), ?_⟩
  intro x y hd he
  unfold distSq at hd
  have H (i : Fin n) : ((n:ℝ)+1)^2 * (x i-y i)^2 ≤ 1 := by
    have ht : (x i-y i)^2 ≤ 1 := by
      rw [← hd]
      exact Finset.single_le_sum (f := fun j => (x j-y j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have ha : -1 ≤ x i-y i := by nlinarith
    have hb : x i-y i ≤ 1 := by nlinarith
    have hm := ((ZMod.intCast_eq_intCast_iff _ _ (n+3)).mp
      (congrFun (E.injective he) i)).dvd
    let a := ((n:ℝ)+1)*x i
    let b := ((n:ℝ)+1)*y i
    have h1 : a-b ≤ (n:ℝ)+1 := by
      unfold a b
      nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (n:ℝ)+1 by positivity)]
    have h2 : b-a ≤ (n:ℝ)+1 := by
      unfold a b
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (n:ℝ)+1 by positivity)]
    have hf : ⌊b⌋ = ⌊a⌋ := by
      obtain ⟨k,hk⟩ := hm
      change ⌊b⌋ - ⌊a⌋ = _ at hk
      have h3 : (⌊b⌋:ℝ) - ⌊a⌋ < n+3 := by linarith [Int.floor_le b, Int.lt_floor_add_one a]
      have h4 : (⌊a⌋:ℝ) - ⌊b⌋ < n+3 := by linarith [Int.floor_le a, Int.lt_floor_add_one b]
      have h5 : ⌊b⌋ - ⌊a⌋ < ((n:ℤ)+3) := by exact_mod_cast h3
      have h6 : ⌊a⌋ - ⌊b⌋ < ((n:ℤ)+3) := by exact_mod_cast h4
      push_cast at hk
      rcases lt_trichotomy k 0 with hn|hn|hn
      · nlinarith [show k ≤ -1 by omega]
      · simp [hn] at hk; omega
      · nlinarith [show 1 ≤ k by omega]
    have h3 := Int.floor_le b
    have h4 := Int.lt_floor_add_one b
    rw [hf] at h3 h4
    have h5 : (a-b)^2 ≤ 1 := by
      have hl : -1 ≤ a-b := by linarith [Int.floor_le a]
      have hh : a-b ≤ 1 := by linarith [Int.lt_floor_add_one a]
      nlinarith
    rw [← mul_pow, mul_sub]
    exact h5
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => H i)
  rw [← Finset.mul_sum, hd] at h
  simp at h
  nlinarith [show (0:ℝ) ≤ n by positivity]

lemma spec (n k : ℕ) : chromatic n ≤ k ↔ colorable n k := by
  constructor
  · intro h
    have hs : colorable n (chromatic n) :=
      Nat.sInf_mem (s := {k | colorable n k}) (finitePalette n)
    obtain ⟨c,hc⟩ := hs
    exact ⟨fun x => Fin.castLE h (c x), fun x y hd he =>
      hc x y hd (Fin.ext (congrArg (fun i : Fin k => i.val) he))⟩
  · exact fun h => Nat.sInf_le (s := {k | colorable n k}) h

lemma lineColor : chromatic 1 = 2 := by
  apply le_antisymm
  · apply (spec _ _).mpr
    refine ⟨fun x => (ZMod.finEquiv 2).symm (⌊x 0⌋ : ZMod 2), ?_⟩
    intro x y hd he
    simp [distSq] at hd
    have h := ((ZMod.intCast_eq_intCast_iff _ _ 2).mp
      ((ZMod.finEquiv 2).symm.injective he)).dvd
    norm_num at h
    rcases hd with h1|h1
    · rw [show x 0 = y 0 + 1 by linarith, Int.floor_add_one] at h
      omega
    · rw [show y 0 = x 0 + 1 by linarith, Int.floor_add_one] at h
      omega
  · by_contra! h
    obtain ⟨c,hc⟩ := (spec 1 1).mp (by omega)
    exact hc (fun _ => 0) (fun _ => 1) (by norm_num [distSq]) (Subsingleton.elim _ _)

/-- Each diamond of the Moser spindle forces its tips to agree in three colors. -/
lemma diamond (c : Space 2 → Fin 3) (hc : ∀ x y, distSq x y = 1 → c x ≠ c y)
    (x y : ℝ) (h : x^2+y^2 = 3) : c ![0,0] = c ![x,y] := by
  let t := Real.sqrt 3 / 3
  have ht : t^2 = 1/3 := by
    unfold t
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  let a : Space 2 := ![(x-t*y)/2,(y+t*x)/2]
  let b : Space 2 := ![(x+t*y)/2,(y-t*x)/2]
  have hu : (x^2+y^2)*(1+t^2) = 4 := by rw [h,ht]; norm_num
  have hv : (x^2+y^2)*t^2 = 1 := by rw [h,ht]; norm_num
  have ha := hc ![0,0] a (by simp [a,distSq,Fin.sum_univ_two]; linear_combination hu/4)
  have hb := hc ![0,0] b (by simp [b,distSq,Fin.sum_univ_two]; linear_combination hu/4)
  have hx := hc ![x,y] a (by simp [a,distSq,Fin.sum_univ_two]; linear_combination hu/4)
  have hy := hc ![x,y] b (by simp [b,distSq,Fin.sum_univ_two]; linear_combination hu/4)
  have hab := hc a b (by simp [a,b,distSq,Fin.sum_univ_two]; linear_combination hv)
  omega

lemma spindle : 4 ≤ chromatic 2 := by
  by_contra! h
  obtain ⟨c,hc⟩ := (spec 2 3).mp (by omega)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h33 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have ha := diamond c hc (Real.sqrt 3) 0 (by simp [h3])
  have hb := diamond c hc (5*Real.sqrt 3/6) (Real.sqrt 33/6)
    (by linear_combination 25/36*h3 + 1/36*h33)
  apply hc _ _ _ (ha.symm.trans hb)
  simp [distSq,Fin.sum_univ_two]
  linear_combination 1/36*h3 + 1/36*h33

end UnitColors
open UnitColors

theorem OMA.solution : type_of% @OMA.S_mse_4932316.main := by
  refine ⟨spec, ?_, lineColor, spindle, ?_, seven⟩
  · apply le_antisymm
    · exact (spec 0 1).mpr ⟨fun _ => 0, fun x y h => by simp [distSq] at h⟩
    · by_contra! h
      obtain ⟨c,_⟩ := (spec 0 0).mp (by omega)
      exact Fin.elim0 (c 0)
  · obtain ⟨c,h⟩ := seven
    exact (spec 2 7).mpr ⟨c, fun x y he => h x y (by linarith) (by linarith)⟩
