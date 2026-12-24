# Do record positions for the minimum spread of three squares quadruple over every five steps starting at the eighth record?

## Original statement

For a positive integer $k$ with a representation $k=x^2+y^2+z^2$ in integers $x\ge y\ge z\ge0$, let $s_3(k)$ be the least possible $x-z$. Skip integers with no representation. Call $k$ a record if $s_3(k)$ exceeds the minimum spread at every smaller positive representable integer. List the record positions in increasing order as $a(1),a(2),\ldots$.

The first twelve positions are $1,4,10,16,37,58,64,130,148,232,256,445$. Is it true that for every integer $n\ge13$,

$a(n)=4a(n-5)$?

For instance, $a(13)=520=4a(8)$. Multiplying the input by four doubles the minimum spread. The question concerns where the records occur.

## Source or original work

Nenad Mićić proposed the recurrence in OEIS A395008. Open Math Agents credits gblacher2 for the statement and jaredwilder for the first twelve positions. The reductions by landvaluetaxfan and masmt555 leave further hypotheses open.

## Definitions and assumptions

The first index is $1$. A tie does not set a record. Roots may be zero. The recurrence starts at index $13$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Record positions for the smallest spread in sums of three squares

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A395/A395008.seq

Paper 6b2bc826ca2843b0b3996bd6 / 6 / root

SHA-256: 240a22e34f46ed0f4da16741df720e8c5a48c2f34584e3791467c96882e1313f

Nenad Mićić, OEIS A395008, revision thirty three, lines five and six for the rule and line eleven for the initial values and the conjectured recurrence.

%N A395008 Numbers k representable as a sum of three squares at which the minimal three-square spread s3(k) reaches a new record value, where s3(k) is the least value of x-z over all representations k = x^2 + y^2 + z^2 with x >= y >= z >= 0.
%C A395008 s3(k) is defined exactly when k is a sum of three squares; i.e., k is not of the form 4^a*(8b+7) (Legendre). It is the spread of the "most balanced" three-square representation. s3(k) = 0 iff k = 3*m^2, then x = y = z = m. This sequence lists the k where s3 reaches a new maximum.
%C A395008 The first six primitive record locations (terms not equal to 4 times an earlier record) are 1, 10, 37, 58, 130, 445, with respective spreads 1, 3, 6, 7, 9, 17. Since a sum of three squares is divisible by 4 only when all three squares are even, every representation of 4*k halves to one of k and conversely, giving s3(4*k) = 2*s3(k).
%C A395008 Five of these six primitive seeds (1, 10, 37, 58, 130) are among the initial terms of A051952; the sixth seed 445 = 20^2 + 6^2 + 3^2 is a sum of three positive squares and is not in A051952.
%H A395008 Nenad Micic, <a href="/A395008/b395008.txt">Table of n, a(n) for n = 1..65</a>
%H A395008 Nenad Micic, <a href="https://github.com/nmicic/three-square-balance">Author's repository (programs, b-file, scan artifacts)</a>
%F A395008 Conjecture: a(n) = 4*a(n-5) for n >= 13, with initial terms a(1)..a(12) = 1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445.
