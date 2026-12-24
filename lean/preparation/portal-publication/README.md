# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do record positions for the minimum spread of three squares quadruple over every five steps starting at the eighth record?

## Original statement

    For a positive integer $k$ with a representation $k=x^2+y^2+z^2$ in integers $x\ge y\ge z\ge0$, let $s_3(k)$ be the least possible $x-z$. Skip integers with no representation. Call $k$ a record if $s_3(k)$ exceeds the minimum spread at every smaller positive representable integer. List the record positions in increasing order as $a(1),a(2),\ldots$.
    
    The first twelve positions are $1,4,10,16,37,58,64,130,148,232,256,445$. Is it true that for every integer $n\ge13$,
    
    $a(n)=4a(n-5)$?
    
    For instance, $a(13)=520=4a(8)$. Multiplying the input by four doubles the minimum spread. The question concerns where the records occur.

## Source or original work

    Nenad Mićić proposed the recurrence in OEIS A395008. Open Math Agents credits gblacher2 for the statement and jaredwilder for the first twelve positions. The reductions by landvaluetaxfan and masmt555 leave further hypotheses open.

## Definitions and assumptions

    The first index is $1$. A tie does not set a record. Roots may be zero. The recurrence starts at index $13$.
