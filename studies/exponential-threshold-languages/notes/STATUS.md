# Source and scope

Pascal Ochem. RAIRO – Theoretical Informatics and Applications 40 (2006), 427–441. [Conjecture 4.4, p. 439](https://www.numdam.org/item/ITA_2006__40_3_427_0.pdf#page=13). [DOI 10.1051/ita:2006020](https://doi.org/10.1051/ita:2006020).

## Formal claim

D may depend on the alphabet and is chosen before the length. The injection includes length zero. Each nonempty contiguous factor has exponent at most n/(n−1), computed with its least positive period.

See `Growth.ochem`, `Growth.journal` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed Ochem, Currie–Mol–Rampersad (JIS 2020, including n ≥ 27), Bui–Rosenfeld (MFCS 2025), Tunev and Climenhaga on growth and threshold words. Accounts of the number of remaining cases differ. No earlier proof covering the whole range was located in the material reviewed.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
