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

This is a partial formalization. The numerical criterion for the support
of the joint distribution holds for all positive lengths and moduli.
The separate orbit criterion assumes the local fixed-count product.
The two-shift theorem takes compatible coefficient coordinates and a
splitting family of residue roots as input. Its diagonal comparison
applies to every supplied system of Smith coordinates. The lifting and
tangency targets specify the input maps and recurrences they require.
The full prime-by-prime return classification, all examples and the
experimental checks are outside the scope of this comparison.

Jin Xu is the responsible maintainer. OpenAI Codex assisted with the
mathematics, formalization and verification setup. The original proof
code and this snapshot are licensed under the MIT License.
