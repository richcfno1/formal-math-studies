# Source and scope

Russell Jay Hendel. The Fibonacci Quarterly 56 (2018), 142–152. [Towards Formulating a Tagiuri Generating Method Conjecture, Conjecture 5.1 on p. 148](https://www.fq.math.ca/Papers1/56-2/hendel01202018Mar1218.pdf#page=7).

## Formal claim

The target is Hendel's unconditional 2018 statement. In the one-substitution family the auxiliary counts required by the 2019 theorem need not stay bounded. The construction leaves that conditional result intact.

See `Tagiuri.journal`, `Tagiuri.sharp`, `Tagiuri.bridge`, `Tagiuri.nested`, `Tagiuri.no_bound` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Compared the 2018 question to the 2019 paper bearing the title Proof of the Tagiuri Histogram Conjecture. Theorem 15.1 there assumes additional bounded counts. Searches for the unconditional statement, TGM, TGIWS and histogram counterexamples located no earlier full disproof among the records checked.

- [Russell Jay Hendel, Proof of the Tagiuri Histogram Conjecture, The Fibonacci Quarterly 57 (2019), Theorem 15.1](https://www.fq.math.ca/Papers1/57-5/hendel.pdf#page=10) A conditional result requiring additional bounds on three auxiliary counts.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
