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

This comparison covers the joint distribution from Smith factors, the divisor formulas and the cost per cell.
See the [preceding comparison](https://github.com/XenoAmess/ducci-joint-distribution-palomar/tree/80541cb0a553e92f4bb8855d84adad0c1af5131d)
for earlier results. Further claims in the article lie outside this comparison.

Jin Xu is the responsible maintainer. OpenAI Codex assisted with the
mathematics, formalization and verification setup. The original proof
code and this snapshot are licensed under the MIT License.
