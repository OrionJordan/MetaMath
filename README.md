This is my collection of databases for the proof-assistant Metamath.

## Propositional Logic - propositional.mm

This database formalizes propositional logic, taken from set.mm with references to setvars removed.

## First Order Logic with Equality - fol-eq.mm

This database formalizes first order logic with equality. It was taken from set.mm with references to classes removed.

## Elementary Geometry

Formalizing Elementary Geometry. Chapters 1-8 Formalized.

## A3 is Dependent

Axiom A3 from Tarskis axioms can be proved from the other axioms. The formalization was done by Claude, and large swaths of the proofs. Effort is currently underway to reduce the size of proofs / theorems needed by hand writing proofs (In fact, the overall size of the file has been nearly halfed over the last few days). The general steps are as follows

1. If Cong ( b c b b ) then b = c. This follows from creating a point `d` with A4 such that Cong ( c d b b). We use A8 to choose some point `q` on the opposite side of `b.` Using A5 we can show that `b`, `c` and `q` are equidistant from `b` and `d` and thus are colinear. Uniqueness of segment construction yields `b = c`.

2. Define Null ( a b ) to mean the points `a` and `b` have the same null length, that is, Cong ( a a b b ). We then show by repeated application of A5 and A4 that Cong ( o a o b ) implies Null ( a b ) for all points `o`.

3. We then construct a rectangle on a segment `ab` such that `ab` is the diagonal and the rectangle has opposite sides. We use A7 to show that the two diagonals of the quadrilateral intersect at some point `m`. A10 shows that this point is the midpoint of `ab`.

4. Since every segment `ab` has a midpoint, we have Null ( a b ) for all points. Then Cong ( a a c c ) is always true, we have Cong ( a b c c ) implies Cong ( a b a a ) and thus a = b.

Claude proved many of these steps and intermediary lemmas, and Vampire was used for smaller lemmas.  
