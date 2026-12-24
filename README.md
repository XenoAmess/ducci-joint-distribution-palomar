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

This comparison covers Theorem 1.1, Corollary 1.2 and Theorem 5.1.
It includes linear coordinates over the inverse limit, time elimination
and the complete binary return table for positive lengths and times.
The [preceding set of 60 targets](https://github.com/XenoAmess/ducci-joint-distribution-palomar/tree/84393e88a4d6d83eea18a2acc7e4fb3233e94893)
is available at its own revision. The paper has further assertions
outside these comparisons.

Jin Xu is the responsible maintainer. OpenAI Codex assisted with the
mathematics, formalization and verification setup. The original proof
code and this snapshot are licensed under the MIT License.
