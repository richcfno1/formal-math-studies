# Source and scope

P. Barry. Journal of Integer Sequences 16 (2013), Article 13.5.4. [Conjecture 31, Section 6, p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry2/barry231.pdf#page=19).

## Formal claim

The kernel is defined by the divided difference of adjacent Riordan row polynomials. The proof preserves the prescribed variable order, works with zero divisors and needs no parameter inversion.

See `Barry.conjecture31`, `Barry.uniqueSource`, `Barry.rank31` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched for Barry, Conjecture 31, Pascal kernels and determinants. The Trureturing entry barry2013riordanpascal explicitly targets Conjecture 32. Ulas (DOI 10.1007/s10998-020-00369-4) supplies a related resultant method over fields. No direct solution of 31 was identified, and a general theorem may imply it.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
