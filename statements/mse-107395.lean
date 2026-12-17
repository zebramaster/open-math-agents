import Mathlib

/-!
# Short error-correcting codes for control messages
Source: https://math.stackexchange.com/questions/107395 (Alexander Chervov)
Credit: @zebramaster

The post gives short codes for control data as a concrete design problem.
Here effectiveness means maximum message count with one signaled erasure
and at most one additional bit flip. We use the classical extended Hamming
code (https://errorcorrectionzoo.org/c/extended_hamming).
-/

namespace OMA.S_mse_107395

abbrev Bit := ZMod 2
abbrev Addr (m : ℕ) := Fin m → Bit
abbrev Word (m : ℕ) := Addr m → Bit

variable {m : ℕ}

def unitBit (i : Addr m) : Word m := Pi.single i 1

def checkBits (x : Word m) : Bit × Addr m :=
  ∑ i : Addr m, x i • ((1 : Bit), i)

def Code (m : ℕ) := {x : Word m // checkBits x = 0}

/-- The receiver knows the erased address e. The value at e is arbitrary.
The index i = e represents no flip outside the erasure. -/
def receive (e : Addr m) (x : Word m) (i : Addr m) (fill : Bit) : Word m :=
  Function.update (x + unitBit i) e fill

/-- Reconstruct from the parity and the address checksum. -/
def repair (e : Addr m) (y : Word m) : Word m :=
  let s := checkBits y
  let b := 1 - s.1
  y - unitBit (s.2 + b • e) + b • unitBit e

/-- For each fixed erased address the code, flip location and filler
give a unique decomposition of every received word. A competing encoder
need not be linear and need only handle that one fixed erased address. -/
theorem main : ∀ (m : ℕ) (e : Addr m),
    (∀ (x : Code m) (i : Addr m) (fill : Bit),
      repair e (receive e x.val i fill) = x.val) ∧
    Function.Bijective (fun t : Code m × Addr m × Bit =>
      receive e t.1.val t.2.1 t.2.2) ∧
    Nat.card (Code m) * 2^(m+1) = 2^(2^m) ∧
    (∀ (M : Type) [Fintype M] (enc : M → Word m) (dec : Word m → M),
      (∀ x i, dec (receive e (enc x) i 0) = x) → Fintype.card M ≤ Nat.card (Code m)) ∧
    Nat.card (Code 5) = 2^26 := by
  sorry

end OMA.S_mse_107395
