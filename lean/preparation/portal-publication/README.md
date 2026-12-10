# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrence for one-defect three-colorings of a 3 × n strip (OEIS A229536)

## Original statement

    For each positive integer $n$, consider a $3\times n$ array with entries in $\{0,1,2\}$. Two cells are connected when their column indices differ by one and their row indices differ by at most one. These are the horizontal and both diagonal connections between adjacent columns.
    
    Scan each row from left to right, taking the rows from top to bottom. Require that the colors used in the array first occur in the order $0,1,2$, stopping after the last color used. Let $a_n$ count the arrays satisfying this rule for which exactly one connected pair has equal entries.
    
    Is the following recurrence valid for every integer $n\ge 9$?
    $$
    a_n=6a_{n-1}-a_{n-2}-28a_{n-3}-4a_{n-4}+16a_{n-5}-4a_{n-6}.
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229536. Entry dated 25 September 2013, bibkey hardin2013a229536. A229536, FORMULA, first line beginning “Empirical: a(n) = 6*a(n-1)” and ending “for n>8.” The NAME field defines the count and its row-major normalization.

## Definitions and assumptions

    Columns and rows have open boundaries. Colors are $0,1,2$, with first occurrences ordered by the row-major scan. Count exactly one monochromatic connected pair and interpret the recurrence in $\mathbb Z$.
