-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Normalize
import Golay.ToCore
import Golay.Paths
import Golay.Charge
import Golay.Wire
import Golay.RawStart
import Golay.AttachSound
import Golay.Code

namespace Golay
namespace TN

theorem fits_control {ψ : State} {m : ℕ} {i j : Wire} (ne : i ≠ j) (h : Fits ψ m) :
    Fits (cnot i j ψ) (m+1) := by
  obtain ⟨V,L,ok,raw,cost⟩ := h
  obtain ⟨a,b,R,ha,hb,p⟩ := extract_two ok raw i j ne
  change L.Perm (before i j a b R) at p
  have old := ok.perm p
  have oldraw : Raw (before i j a b R) := fun e he => raw e (p.mem_iff.mpr he)
  obtain ⟨x,hx⟩ := V.exists_notMem
  obtain ⟨y,hy⟩ := (insert x V).exists_notMem
  simp only [Finset.mem_insert,not_or] at hy
  have hxy : x ≠ y := Ne.symm hy.1
  refine ⟨insert x (insert y V), after i j a b x y R,
    after_valid old hx hy.2 hxy ha hb (attach_sound old ne x y),raw_after oldraw x y,?_⟩
  rw [after_fee old hx hy.2 hxy ha hb, ← fee_perm p]
  omega

theorem fits_of_built {ψ m} (h : Built ψ m) : Fits ψ m := by
  induction h with
  | start a => exact raw_input a (cut_input a)
  | localOp i u _ ih => exact raw_local i u ih (fun _ _ h => cut_local h i u)
  | control i j ne _ ih => exact fits_control ne ih

end TN

/-- The sole property needed of the output is a family of cut lower bounds. -/
theorem strong_lower_bound {ψ m} (s : Strong ψ) (h : Built ψ m) : 36 ≤ m := by
  obtain ⟨V,L,ok,_,cost⟩ := TN.fits_of_built h
  obtain ⟨W,R,reg,le⟩ := TN.normalize s V L ok
  obtain ⟨G,eq,cuts,fee⟩ := TN.toCore s reg
  have b := G.account (G.rules_of_cuts cuts)
  rw [eq] at b
  omega

/-- Exact preparation of any nonzero multiple of the logical zero state. -/
theorem golay_lower_bound {a : ℂ} (ha : a ≠ 0) {m : ℕ}
    (h : Built (target a) m) : 36 ≤ m := strong_lower_bound (strong_target a ha) h

end Golay
