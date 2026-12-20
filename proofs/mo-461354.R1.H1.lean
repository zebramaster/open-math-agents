import OMAReductions.R_mo_461354_R1
import Mathlib

-- Credit: @zebramaster
-- Step H1 of the reduction by @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_461354_R1.H1 := by
  intro f p x he hx hroot
  constructor
  · omega
  · rcases le_total x (p - x) with h | h
    · rw [min_eq_left h]
      exact hroot
    · rw [min_eq_right h, Nat.cast_sub hx.le]
      -- Compare p - x with -x, where evenness gives the original value.
      have hd := Polynomial.sub_dvd_eval_sub ((p : ℤ) - x) (-(x : ℤ)) f
      have hneg : f.eval (-(x : ℤ)) = f.eval (x : ℤ) := he (x : ℤ)
      rw [sub_neg_eq_add, sub_add_cancel, hneg] at hd
      simpa only [sub_add_cancel] using dvd_add hd hroot
