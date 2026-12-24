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

## Proof index

The [index for version 1](MAP-v1.md) lists the fixed source and
mechanical run for each batch. For the last verified comparison, see
[the frozen source](https://github.com/XenoAmess/ducci-joint-distribution-palomar/tree/9a7894228775b4c207cb8ac63d26eedce4937768).
The index and this note were added after those runs.

## Scope

This comparison covers the full truncated Smith lists of the four sampling families in Section 9.
See the [preceding comparison](https://github.com/XenoAmess/ducci-joint-distribution-palomar/tree/cb8e78c67a333450a0d991f1c11e7dad68053a9d)
for earlier results. Further claims in the article lie outside this comparison.

Jin Xu is the responsible maintainer. OpenAI Codex assisted with the
mathematics, formalization and verification setup. The original proof
code and this snapshot are licensed under the MIT License.
