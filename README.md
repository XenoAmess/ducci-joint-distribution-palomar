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

This comparison covers Theorem 5.2, including the local contact
calculation, the correction at three and the sum over orbits. The
comparison for [Theorems 1.1 and 5.1 and Corollary 1.2](https://github.com/XenoAmess/ducci-joint-distribution-palomar/tree/65f4dd9ae49b24456904209090f30b77dda67fdd)
and the [first 60 targets](https://github.com/XenoAmess/ducci-joint-distribution-palomar/tree/84393e88a4d6d83eea18a2acc7e4fb3233e94893)
remain available at their respective revisions. Further assertions in
the paper are outside these comparisons.

Jin Xu is the responsible maintainer. OpenAI Codex assisted with the
mathematics, formalization and verification setup. The original proof
code and this snapshot are licensed under the MIT License.
