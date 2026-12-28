# At least 36 CNOTs for the 23-qubit Golay logical zero

**Exact preparation on 23 wires requires at least 36 CNOTs, at any depth.**
The proof allows arbitrary product inputs and arbitrary complex one-qubit linear maps.
A separate corollary starts in the all-zero basis state and counts CNOTs in disjoint
layers interleaved with lists of H and S gates.

The motivation is [Open Quantum Problems A50](https://openquantumproblems.com/p/A50)
and the [Left to Solve problem](https://lefttosolve.com/physics/p/golay-logical-zero-five-cnot-layers).
Those ask whether **five layers with at most 44 CNOTs** suffice. This lower bound rules
out 35 or fewer. It leaves the range 36 through 44 undecided. It makes no claim
about ancillary wires, approximation, or the attainability of 36.

## Reproduce

Run these commands in this directory with Lean 4.33.1 and Lake. The manifest pins
Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and pins its dependencies.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Golay
```

The first command retrieves the dependency cache. The last command is an optional
kernel replay of the project declarations. [Audit.lean](Audit.lean) prints both
circuit statements and the transitive axiom dependencies of seven results. Each
uses only `propext`, `Classical.choice`, and `Quot.sound`. The finite code check uses
`decide +kernel`. No external solver certificate or precomputed distance table is assumed.

## What to review

* [Layers.lean](Golay/Layers.lean) gives `Golay.layered_lower_bound`. Each layer
  consists of local H/S operations and an ordered list of control-target pairs.
  The concatenated endpoint list has no duplicates. There may be more local
  operations after the last layer. `Circuit.count` identifies the total number of
  pairs with the count in the serialized gate list.
* [Program.lean](Golay/Program.lean) gives `Golay.logical_zero_lower_bound` for any
  gate list. It starts with amplitude one at the zero string and zero elsewhere.
  [Circuit.lean](Golay/Circuit.lean) defines a CNOT by replacing the target
  coordinate by its sum with the control in the amplitude argument. This is the
  inverse action on basis strings because CNOT is an involution.
* [Bound.lean](Golay/Bound.lean) proves `Golay.golay_lower_bound` for any nonzero
  common amplitude on the dual code and any product input. Its only premises
  are a nonzero amplitude and the inductive derivation of the circuit output.
  The two public circuit corollaries need only a unit phase and the output equation.

[CodeDistance.lean](Golay/CodeDistance.lean) defines the binary matrix $G$ with
rows $x^j(1+x^2+x^4+x^5+x^6+x^{10}+x^{11})$ for $0\leq j\leq 11$, with columns
in increasing degree order. The output equation requires amplitude
$z/\sqrt{2048}$ when $Gx=0$ and zero otherwise, with $z\bar z=1$.
[Golay.lean](Golay.lean) proves the kernel has exactly 2048 elements.

## Proof outline

1. **Code and cuts.** [CodeCheck](Golay/CodeCheck.lean) checks all 4096 messages.
   [CodeDistance](Golay/CodeDistance.lean) connects the bit computation to the
   matrix, proves full row rank and derives distance lower bounds 7 and 8 for the
   row code and its dual. [CodeBounds](Golay/CodeBounds.lean) proves bounds for
   shortened codes by counting nonzero coordinates. [Code](Golay/Code.lean)
   uses common syndromes of the two halves of a cut to exhibit a diagonal
   submatrix of the amplitude matrix. Consequently a sum of $2^b$ product terms
   across a cut $S$ needs $b\geq\min(6,|S|,23-|S|)$. A seven-site cut with
   $b=6$ supports a weight-seven row-code word. Two such sets sharing at least
   four sites must coincide.
2. **Circuit to graph.** [Net](Golay/Net.lean) tracks a graph with output labels
   on edges. A choice of colors on the vertices and edges selects a cut.
   Each disagreement at an incidence costs one bit. [Gates](Golay/Gates.lean)
   and [AttachSound](Golay/AttachSound.lean) propagate the product expansion for
   every coloring. [Wire](Golay/Wire.lean) shows that one CNOT increases the
   quantity `TN.fee` by two. It starts at zero. The quantity sums the positive
   part of degree minus two over vertices, plus the number of output labels
   counted at each incident endpoint.
3. **Reduction.** [Normalize](Golay/Normalize.lean) eliminates empty edges and
   suppresses irregular vertices, preserving cut bounds without increasing the
   quantity above. [ToCore](Golay/ToCore.lean) obtains a loopless cubic
   multigraph with $t$ vertices. The 23 labels now count twice each, so
   $t+46\leq 2m$ for $m$ CNOTs.
4. **Uniqueness.** [Paths](Golay/Paths.lean) derives every local inequality and
   the extension uniqueness rule in [Core](Golay/Core.lean) from those cuts.
   An admissible extension of a tight pair yields seven labels behind six bits.
   Two extensions share the four labels of the pair. Their label sets thus
   coincide, and the cut inequalities force the same path.
5. **Counting.** [ChargeFlow](Golay/ChargeFlow.lean) defines directed transfers.
   [ChargeLoads](Golay/ChargeLoads.lean) and [ChargeTwo](Golay/ChargeTwo.lean)
   prove that the net outgoing transfer at a vertex of incident load $s$ is
   at least $27s-51$. Transfers cancel in pairs. [Charge](Golay/Charge.lean)
   sums the inequalities to obtain $51t\geq27\cdot46=1242$.
   Thus $t\geq25$ and $2m\geq71$, so the integer $m$ is at least 36.

## Credit

This independent formalization builds on the 35-CNOT network argument in
Left to Solve desk notes 2386974 and 2387171 for the linked problem.
The seven-site overlap rule and its use in the transfer argument yield the
36-CNOT bound here. Prepared by @zebramaster with Codex. Licensed under Apache-2.0.
