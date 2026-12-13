-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Normal

namespace Golay.TN

def labs : Graph → Finset Wire
  | [] => ∅
  | e :: r => e.lab ∪ labs r

def dropPin (v : ℕ) (l : List ℕ) := l.filter fun u => u != v

def merge (v : ℕ) (A : Graph) : Edge := ⟨dropPin v (pins A), labs A⟩

lemma length_dropPin (v : ℕ) (l : List ℕ) :
    (dropPin v l).length + l.count v = l.length := by
  induction l with
  | nil => simp [dropPin]
  | cons a l ih =>
    by_cases h : a = v
    · subst a; simp [dropPin] at *; omega
    · simp [dropPin, h] at *; omega

lemma labs_freq (A : Graph) (i : Wire) : i ∈ labs A ↔ 0 < freq A i := by
  induction A with
  | nil => simp [labs]
  | cons e r ih => by_cases hi : i ∈ e.lab <;> simp [labs,hi,ih]

lemma run_off (L : Graph) : Run L (fun _ => false) ∅ 0 := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons e r ih =>
    have eq : pay (fun _ => false) false e.pins = 0 := by
      generalize e.pins = l
      induction l <;> simp_all [pay,bit]
    exact ⟨false,∅,0,by simp [pick],by simp [eq],ih⟩

lemma pay_on (l : List ℕ) : pay (fun _ => false) true l = l.length := by
  induction l <;> simp_all [pay,bit, Nat.add_comm]

lemma pay_congr {c d : Color} {p : Bool} {l : List ℕ} (h : ∀ i ∈ l, c i = d i) :
    pay c p l = pay d p l := by
  unfold pay
  exact congrArg List.sum (List.map_congr_left fun i hi => by rw [h i hi])

lemma run_congr {L c d s n} (r : Run L c s n) (h : ∀ i ∈ pins L, c i = d i) :
    Run L d s n := by
  induction L generalizing s n with
  | nil => exact r
  | cons e l ih =>
    obtain ⟨p,t,k,rfl,rfl,ht⟩ := r
    refine ⟨p,t,k,rfl,?_,ih ht (fun i hi => h i (by simp [hi]))⟩
    rw [pay_congr (c:=c) (d:=d) (p:=p) (l:=e.pins) (fun i hi => h i (by simp [hi]))]

lemma run_uniform (A R : Graph) (c : Color) (p : Bool) {s n} (h : Run R c s n) :
    Run (A ++ R) c (pick p (labs A) ∪ s) (pay c p (pins A) + n) := by
  induction A with
  | nil => simpa [labs,pick,pay] using h
  | cons e l ih =>
    rw [List.cons_append]
    refine ⟨p,_,_,?_,?_,ih⟩
    · cases p <;> simp [pick,labs, Finset.union_assoc]
    · simp [pay,pins,Nat.add_assoc]

lemma pay_drop (l : List ℕ) (v : ℕ) (c : Color) (p : Bool) :
    pay (Function.update c v p) p l = pay c p (dropPin v l) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    by_cases ha : a = v
    · subst a; simp [pay,dropPin,bit] at *; exact ih
    · simp [pay,dropPin,ha] at *; exact ih

theorem merge_sound {ψ : State} {A R : Graph} {v : ℕ}
    (hv : v ∉ pins R) (h : ∀ c s n, Run (A++R) c s n → HasCut ψ s n)
    (c s n) (r : Run (merge v A :: R) c s n) : HasCut ψ s n := by
  obtain ⟨p,t,k,rfl,rfl,rt⟩ := r
  have hh := run_congr (d:=Function.update c v p) rt (by
    intro i hi
    have hne : i ≠ v := by rintro rfl; contradiction
    simp [hne])
  have hp := run_uniform A R _ p hh
  rw [pay_drop] at hp
  exact h _ _ _ hp

theorem small_lab {ψ : State} {R : Graph} {e : Edge} (strong : Strong ψ)
    (h : ∀ c s n, Run (e::R) c s n → HasCut ψ s n) (he : e.lab.card ≤ 6)
    (hl : e.pins.length ≤ 2) : e.lab.card ≤ e.pins.length := by
  have hcut : HasCut ψ e.lab e.pins.length :=
    h (fun _ => false) _ _ ⟨true,∅,0,by simp [pick],by simp [pay_on],run_off _⟩
  have := strong.small _ _ hcut
  omega

end Golay.TN
