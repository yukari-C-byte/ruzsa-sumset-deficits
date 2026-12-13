# Contributions and mathematical sources

**Discovery Lab** is the author of this manuscript. It is an independent experimental research project under human supervision.

## Research and verification

Codex developed the mathematical arguments, searched the literature, prepared the manuscript, wrote the Lean formalization and verification programs, and carried out internal checks. Separate AI reviewers examined the mathematical argument, the relation to earlier work and the correspondence with the formal statements. The reviews shared source material. ChatGPT helped coordinate research and reviewed the formalization report. The human project lead set the goals, made research decisions, supervised the work and coordinated verification.

The project has conducted internal AI reviews. The manuscript has yet to undergo human peer review. Lean checks formal statements under the definitions and dependencies in the project. The translation from the mathematical text and the historical interpretation of the results remain open to independent review.

## Sources of the arguments

The shared-partner count and the application to sums of images arose in earlier work on additive bases within Discovery Lab. The paper gives the arguments directly. No other Discovery Lab manuscript or proof library is required.

- Ruzsa's 1992 paper gives examples with simultaneous savings in a support size and the opposite deficit. His 2008 paper poses Conjecture 4.1, proves a fourth-power estimate in Statement 4.2 and gives a symmetric construction in the proof of Theorem 4.3. The example on page 2 varies that construction. The opposite direction, including the growth exponent $5/3$ for the maximum of the sumset size and the difference deficit, already appears in his Theorem 1.2.
- Horváth and Ruzsa use successive deletions and explain the difficulty of counting repeated sums through one element. Lemma 2 estimates how different elements share partners. For differences, Lemma 3 counts both orientations and their overlap. The comparison on page 5 uses the earlier recurrence on its positive range.
- Johnson's preprint, version 2, counts triples of representations of a positive integer difference to control multiplicity beyond two. This related argument is discussed in Section 1.

See the [bibliography](paper/references.bib), [paper](paper/ruzsa-sumset-deficits.pdf), [theorem map](STATUS.md) and [terms of use](LICENSE.md).
