-- SPDX-License-Identifier: Apache-2.0
-- Formalized by @zebramaster with Codex.

import Golay.Raw

namespace Golay.TN

def cord (x : ℕ) (a : List ℕ) : List ℕ := if a = [] then [] else x::a

def before (i j : Wire) (a b : List ℕ) (R : Graph) : Graph :=
  ⟨a, {i}⟩ :: ⟨b, {j}⟩ :: R

def after (i j : Wire) (a b : List ℕ) (x y : ℕ) (R : Graph) : Graph :=
  ⟨[x], {i}⟩ :: ⟨[y], {j}⟩ :: ⟨[x,y], ∅⟩ :: ⟨cord x a, ∅⟩ :: ⟨cord y b, ∅⟩ :: R

end Golay.TN
