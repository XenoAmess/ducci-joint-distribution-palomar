# Local Smith forms for two cyclic shifts and modular Ducci systems

Jin Xu. [Zenodo preprint v1](https://doi.org/10.5281/zenodo.25603187).

This proof snapshot supplements the Lean module archived with the paper.
It includes subsequent proofs of claims in the same preprint. The exact
statements for comparison appear in Challenge.lean. See [the index](targets.md)
for their links to the article and the Lean proofs.

From the root, use the pinned Lean toolchain and run

    lake exe cache get
    lake build

The independent challenge contains statement placeholders required for
comparison. Solution.lean imports the actual proofs and does not import
the challenge. The proofs allow only propext, Classical.choice and Quot.sound.
The workflow runs the official full Palomar mechanical preflight. A workflow
run is separate from permanent registration.

## Scope

This comparison covers Corollary 8.3, the exact support of the joint
table by Frobenius orbits, and the example at length fifteen modulo
eight. See the [previous comparison](https://github.com/XenoAmess/ducci-joint-distribution-palomar/tree/8760e1f0aacd85b52793b3ff31b932c89b0956d3)
for the slope and recovery results and links to earlier comparisons.
The full paper contains further assertions.

Jin Xu is the responsible maintainer. OpenAI Codex assisted with the
mathematics, formalization and verification setup. The original proof
code and this snapshot are licensed under the MIT License.
