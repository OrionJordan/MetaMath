$(
###############################################################################
  ELEMENTARY GEOMETRY
###############################################################################
$)

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Primitive notions
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare constants and variables. The constant Cong is for congruence and Bet for betweenness. $)

$c Cong Bet $.
$v a b c d e f g h i j k m n o p q r s a2 b2 c2 d2 e2 f2 a3 b3 c3 d3 $.

$( Assign each variable as a setvar (analogous to point). $)

pointa $f setvar a $.
pointb $f setvar b $.
pointc $f setvar c $.
pointd $f setvar d $.
pointe $f setvar e $.
pointf $f setvar f $.
pointg $f setvar g $.
pointh $f setvar h $.
pointi $f setvar i $.
pointj $f setvar j $.
pointk $f setvar k $.
pointm $f setvar m $.
pointn $f setvar n $.
pointo $f setvar o $.
pointp $f setvar p $.
pointq $f setvar q $.
pointr $f setvar r $.
points $f setvar s $.
pointa2 $f setvar a2 $.
pointb2 $f setvar b2 $.
pointc2 $f setvar c2 $.
pointd2 $f setvar d2 $.
pointe2 $f setvar e2 $.
pointf2 $f setvar f2 $.
pointa3 $f setvar a3 $.
pointb3 $f setvar b3 $.
pointc3 $f setvar c3 $.
pointd3 $f setvar d3 $.

$( Assign syntax to predicates. $)

wffcong $a wff Cong ( a b c d ) $.
wffbetw $a wff Bet ( a b c ) $.

$( Equality axioms of predicates. $)

ax-predC1 $a |- ( x = y -> ( Cong ( x b c d ) -> Cong ( y b c d ) ) ) $.
ax-predC2 $a |- ( x = y -> ( Cong ( a x c d ) -> Cong ( a y c d ) ) ) $.
ax-predC3 $a |- ( x = y -> ( Cong ( a b x d ) -> Cong ( a b y d ) ) ) $.
ax-predC4 $a |- ( x = y -> ( Cong ( a b c x ) -> Cong ( a b c y ) ) ) $.

ax-predB1 $a |- ( x = y -> ( Bet ( x b c ) -> Bet ( y b c ) ) ) $.
ax-predB2 $a |- ( x = y -> ( Bet ( a x c ) -> Bet ( a y c ) ) ) $.
ax-predB3 $a |- ( x = y -> ( Bet ( a b x ) -> Bet ( a b y ) ) ) $.

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Axioms
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( These axioms are from SST, with the dimension axioms added for the second dimension. A3 is independent in dimensionless SST. $)

${
    $( Axiom 1: Pseudo-reflexivity of Congruence. A segment is congruent to its reversal. $)
    ax-A1 $a |- Cong ( a b b a ) $.
$}

${
    $( Axiom 2: Transitivity of Congruence. This axiom differs from normal transitivity in that ` a ` ` b ` appear on the left side of both conjuncts. $)
    ax-A2 $a |- ( ( Cong ( a b p q ) /\ Cong ( a b r s ) ) -> Cong ( p q r s ) ) $.
$}

${
    $d q x $.
    $d a x $.
    $d b x $.
    $d c x $.
    $( Axiom 4: Segment Construction. Any segment can be extended in the direction of ` q ` by a length congruent to a given segment. $)
    ax-A4 $a |- E. x ( Bet ( q a x ) /\ Cong ( a x b c ) ) $.
$}

${
    $( Axiom 5: Five-Segment Axiom. Given a specific configuration of two triangles with four segments congruent, their fifth segments are congruent. $)
    ax-A5 $a |- ( ( ( ( ( ( ( Bet ( a b c ) /\ Bet ( e f g ) ) /\ Cong ( a b e f ) ) /\ Cong ( b c f g ) ) /\ Cong ( a d e h ) ) /\ Cong ( b d f h ) ) /\ -. a = b ) -> Cong ( c d g h ) ) $.
$}

${
    $( Axiom 6: Identity of Betweenness. The only point on the null segment is the point itself. $)
    ax-A6 $a |- ( Bet ( a b a ) -> a = b ) $.
$}

${
    $d a x $.
    $d b x $.
    $d p x $.
    $d q x $.
    $( Axiom 7: Axiom of Pasch (Inner Form). Given any triangle, the segments connecting any two vertices to their opposite sides intersect. $)
    ax-A7 $a |- ( ( Bet ( a p c ) /\ Bet ( b q c ) ) -> E. x ( Bet ( p x b ) /\ Bet ( q x a ) ) ) $.
$}

${
    $d a b c $.
    $( Axiom 8: Lower Dimension Axiom. There are three points of which none lies between the other two. $)
    ax-A8 $a |- E. a E. b E. c ( ( -. Bet ( a b c ) /\ -. Bet ( b c a ) ) /\ -. Bet ( c a b ) ) $.
$}

${
    $( Axiom 9: Upper Dimension Axiom. Three points, each equidistant from two distinct points ` p ` and ` q ` , lie on a line. $)
    ax-A9 $a |- ( ( ( ( Cong ( a p a q ) /\ Cong ( b p b q ) ) /\ Cong ( c p c q ) ) /\ -. p = q ) -> ( ( Bet ( a b c ) \/ Bet ( b c a ) ) \/ Bet ( c a b ) ) ) $.
$}

${
    $d a x y $.
    $d b x y $.
    $d c x y $.
    $d t x y $.
    $( Axiom 10: Axiom of Euclid. This axiom ensures that our space is Euclidean. $)
    ax-A10 $a |- ( ( ( Bet ( a d t ) /\ Bet ( b d c ) ) /\ -. a = d ) -> E. x E. y ( ( Bet ( a b x ) /\ Bet ( a c y ) ) /\ Bet ( x t y ) ) ) $.
$}

${
    $d a ph $.
    $d b ph $.
    $d y ph $.
    $d a ps $.
    $d b ps $.
    $d x ps $.
    $d a x y $.
    $d b x y $.
    $( Axiom 11: Axiom Schema of Continuity. If every definable point ` x ` from a formula ` ph ` comes before every definable point ` y ` from the formula ` ps ` then some point ` b ` lies after every point ` x ` and before every point ` y `. $)
    ax-A11 $a |- ( E. a A. x A. y ( ( ph /\ ps ) -> Bet ( a x y ) ) -> E. b A. x A. y ( ( ph /\ ps ) -> Bet ( x b y ) ) ) $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Properties of Congruence
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Basic properties of the congruence relation: reflexivity, symmetry, transitivity, and permutations. $)

${
    $( The Congruence relation is Reflexive. Theorem 2.1 of [SST]. $)
    cong-ref
        $p |- Cong ( a b a b )
        $= ( wffcong ax-A1 ax-A2 mp2an ) BAABCZGABABCBADZHBAABABEF $.
$}

${
    cong-sym-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    $( The Congruence relation is Symmetric. Theorem 2.2 of [SST]. $)
    cong-sym-d
        $p |- ( ph -> Cong ( c d a b ) )
        $= ( wffcong wa cong-ref a1i jca ax-A2 syl ) ABCDEGZBCBCGZHDEBCGANOFOABCIJKBCDEBCLM $.
$}

${
    cong-trans-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-trans-d.2 $e |- ( ph -> Cong ( c d e f ) ) $.
    $( The Congruence relation is Transitive. Theorem 2.3 of [SST]. $)
    cong-trans-d
        $p |- ( ph -> Cong ( a b e f ) )
        $= ( wffcong wa cong-sym-d jca ax-A2 syl ) ADEBCJZDEFGJZKBCFGJAPQABCDEHLIMDEBCFGNO $.
$}

${
    cong-lhs-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    $( The Left-Hand-Side of the Congruence relation is commutative. Theorem 2.4 of [SST]. $)
    cong-lhs-d
        $p |- ( ph -> Cong ( b a c d ) )
        $= ( wffcong ax-A1 a1i cong-trans-d ) ACBBCDECBBCGACBHIFJ $.
$}

${
    cong-rhs-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    $( The Right-Hand-Side of the Congruence relation is commutative. Theorem 2.5 of [SST]. $)
    cong-rhs-d
        $p |- ( ph -> Cong ( a b d c ) )
        $= 
      ( wffcong ax-A1 a1i cong-trans-d ) ABCDEEDFDEEDGADEHIJ $.
$}

${
    cong-2143-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    $( A permutation of the Congruence relation. $)
    cong-2143-d
        $p |- ( ph -> Cong ( b a d c ) )
        $= 
      ( cong-lhs-d cong-rhs-d )
      ACBDEABCDEFGH $.
$}

${
    cong-3421-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    $( A permutation of the Congruence relation. $)
    cong-3421-d
        $p |- ( ph -> Cong ( c d b a ) )
        $= 
      ( cong-sym-d cong-rhs-d )
      ADEBCABCDEFGH $.
$}

${
    cong-4312-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    $( A permutation of the Congruence relation. $)
    cong-4312-d
        $p |- ( ph -> Cong ( d c a b ) )
        $= 
      ( cong-sym-d cong-lhs-d )
      ADEBCABCDEFGH $.
$}

${
    cong-4321-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    $( A permutation of the Congruence relation. $)
    cong-4321-d
        $p |- ( ph -> Cong ( d c b a ) )
        $= 
      ( cong-sym-d cong-2143-d )
      ADEBCABCDEFGH $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Deriving A3
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Axiom 3 is not needed as an axiom. This chapter proves it from ax-A1, ax-A2, ax-A4, ax-A5, ax-A6, ax-A7, ax-A8, ax-A9 and ax-A10. The result is theorem A3 at the end of the chapter; continuity (ax-A11) is not used.

   Both dimension axioms are needed. Keep the usual betweenness and call any two pairs of points congruent. Then the real line satisfies the other axioms and ax-A9, but not ax-A8 and not A3. The real plane satisfies the other axioms and ax-A8, but not ax-A9 and not A3.

   Outline of the proof. Call two points a, b of the same kind if the null segments aa and bb are congruent.
   (1) If bc is congruent to bb, then b = c ( a3-null-d ). This uses ax-A8 and ax-A9. More generally, if ab is congruent to cc and a and c are of the same kind, then a = b ( a3-nullk-d ).
   (2) If some point m is equidistant from a and b, then a and b are of the same kind ( a3-kindeq-d ). So it is enough to find such a point m for any two points a and b.
   (3) Connectivity of betweenness, point reflections, and the midpoint of the base of an isosceles triangle do not need A3.
   (4) Take a point d off the line ab with bd congruent to ba, and let f be the reflection of d in b. Let x be the midpoint of ad, and g the midpoint of af. The segments ab and xg cross in a point m.
   (5) The line bg does not meet the line ax, and the line bx does not meet the line ag ( a3-midline-d ).
   (6) By ax-A10 , ma is then congruent to mb ( a3-diagonal-d ). So m is the point needed in (2), and A3 follows from (1).

   ( Proofs generated by Claude Opus 5.6 ) $)

$( Declare Col symbol $)
$c Col $.

$( Extend wff notation to include Colinearity $)
wffcol $a wff Col ( a b c ) $.

df-col $a |- ( Col ( a b c ) <-> ( Bet ( a b c ) \/ ( Bet ( b c a ) \/ Bet ( c a b ) ) ) ) $.

$( Introduction of ` Col `. $)
col-intro
    $p |- ( ( Bet ( a b c ) \/ ( Bet ( b c a ) \/ Bet ( c a b ) ) ) -> Col ( a b c ) )
    $= ( wffcol wffbetw wo df-col biimpri ) ABCDABCEBCAECABEFFABCGH $.

${
    col-intro-1-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    $( Introduction of ` Col ` , first case. $)
    col-intro-1-d
        $p |- ( ph -> Col ( a b c ) )
        $= ( wffbetw wo wffcol orcd col-intro syl ) ABCDFZCDBFDBCFGZGBCDHALMEIBCDJK $.
$}

${
    col-intro-2-d.1 $e |- ( ph -> Bet ( b c a ) ) $.
    $( Introduction of ` Col ` , second case. $)
    col-intro-2-d
        $p |- ( ph -> Col ( a b c ) )
        $= ( wffbetw wo wffcol orcd olcd col-intro syl ) ABCDFZCDBFZDBCFZGZGBCDHAPMANOEIJBCDKL $.
$}

${
    col-intro-3-d.1 $e |- ( ph -> Bet ( c a b ) ) $.
    $( Introduction of ` Col ` , third case. $)
    col-intro-3-d
        $p |- ( ph -> Col ( a b c ) )
        $= ( wffbetw wo wffcol olcd col-intro syl ) ABCDFZCDBFZDBCFZGZGBCDHAOLANMEIIBCDJK $.
$}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Equality substitution, and the axioms in deduction form
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

${
    $( Equality substitution in place 1 of ` Bet `. $)
    eq-betw-1
        $p |- ( e = f -> ( Bet ( e b c ) <-> Bet ( f b c ) ) )
        $= ( weq wffbetw ax-predB1 wi equcomi syl impbid ) CDEZCABFZDABFZCDABGLDCENMHCDIDCABGJK $.
$}

${
    $( Equality substitution in place 2 of ` Bet `. $)
    eq-betw-2
        $p |- ( e = f -> ( Bet ( a e c ) <-> Bet ( a f c ) ) )
        $= ( weq wffbetw ax-predB2 wi equcomi syl impbid ) CDEZACBFZADBFZCDABGLDCENMHCDIDCABGJK $.
$}

${
    $( Equality substitution in place 3 of ` Bet `. $)
    eq-betw-3
        $p |- ( e = f -> ( Bet ( a b e ) <-> Bet ( a b f ) ) )
        $= ( weq wffbetw ax-predB3 wi equcomi syl impbid ) CDEZABCFZABDFZCDABGLDCENMHCDIDCABGJK $.
$}

${
    $( Equality substitution in place 1 of ` Cong `. $)
    eq-cong-1
        $p |- ( e = f -> ( Cong ( e b c d ) <-> Cong ( f b c d ) ) )
        $= ( weq wffcong ax-predC1 wi equcomi syl impbid ) DEFZDABCGZEABCGZDEABCHMEDFONIDEJEDABCHKL $.
$}

${
    $( Equality substitution in place 2 of ` Cong `. $)
    eq-cong-2
        $p |- ( e = f -> ( Cong ( a e c d ) <-> Cong ( a f c d ) ) )
        $= ( weq wffcong ax-predC2 wi equcomi syl impbid ) DEFZADBCGZAEBCGZDEABCHMEDFONIDEJEDABCHKL $.
$}

${
    $( Equality substitution in place 3 of ` Cong `. $)
    eq-cong-3
        $p |- ( e = f -> ( Cong ( a b e d ) <-> Cong ( a b f d ) ) )
        $= ( weq wffcong ax-predC3 wi equcomi syl impbid ) DEFZABDCGZABECGZDEABCHMEDFONIDEJEDABCHKL $.
$}

${
    $( Equality substitution in place 4 of ` Cong `. $)
    eq-cong-4
        $p |- ( e = f -> ( Cong ( a b c e ) <-> Cong ( a b c f ) ) )
        $= ( weq wffcong ax-predC4 wi equcomi syl impbid ) DEFZABCDGZABCEGZDEABCHMEDFONIDEJEDABCHKL $.
$}

${
    $( Equality substitution in place 1 of ` Col `. $)
    eq-col-1
        $p |- ( e = f -> ( Col ( e b c ) <-> Col ( f b c ) ) )
        $=
          ( weq wffbetw wo wffcol eq-betw-1 eq-betw-3 eq-betw-2 orbi12d df-col 3bitr4g )
          CDEZCABFZABCFZBCAFZGZGDABFZABDFZBDAFZGZGCABHDABHOPTSUCABCDIOQUARUBABCDJBACDKLLCA
          BMDABMN $.
$}

${
    $( Equality substitution in place 2 of ` Col `. $)
    eq-col-2
        $p |- ( e = f -> ( Col ( a e c ) <-> Col ( a f c ) ) )
        $=
          ( weq wffbetw wo wffcol eq-betw-2 eq-betw-1 eq-betw-3 orbi12d df-col 3bitr4g )
          CDEZACBFZCBAFZBACFZGZGADBFZDBAFZBADFZGZGACBHADBHOPTSUCABCDIOQUARUBBACDJBACDKLLAC
          BMADBMN $.
$}

${
    $( Equality substitution in place 3 of ` Col `. $)
    eq-col-3
        $p |- ( e = f -> ( Col ( a b e ) <-> Col ( a b f ) ) )
        $=
          ( weq wffbetw wo wffcol eq-betw-3 eq-betw-2 eq-betw-1 orbi12d df-col 3bitr4g )
          CDEZABCFZBCAFZCABFZGZGABDFZBDAFZDABFZGZGABCHABDHOPTSUCABCDIOQUARUBBACDJABCDKLLAB
          CMABDMN $.
$}

${
    a3-five-segment-d.1 $e |- ( ph -> -. a = b ) $.
    a3-five-segment-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    a3-five-segment-d.3 $e |- ( ph -> Bet ( a2 b2 c2 ) ) $.
    a3-five-segment-d.4 $e |- ( ph -> Cong ( a b a2 b2 ) ) $.
    a3-five-segment-d.5 $e |- ( ph -> Cong ( b c b2 c2 ) ) $.
    a3-five-segment-d.6 $e |- ( ph -> Cong ( a d a2 d2 ) ) $.
    a3-five-segment-d.7 $e |- ( ph -> Cong ( b d b2 d2 ) ) $.
    $( Five-segment axiom ax-A5 in deduction form. $)
    a3-five-segment-d
        $p |- ( ph -> Cong ( c d c2 d2 ) )
        $=
          ( wffbetw wa wffcong weq wn jca ax-A5 syl )
          ABCDQZFGHQZRZBCFGSZRZCDGHSZRZBEFISZRZCEGISZRZBCTUAZRDEHISAUOUPAUMUNAUKULAUIUJAUG
          UHAUEUFKLUBMUBNUBOUBPUBJUBBCDEFGHIUCUD $.
$}

${
    upper-dim-d.1 $e |- ( ph -> -. p = q ) $.
    upper-dim-d.2 $e |- ( ph -> Cong ( a p a q ) ) $.
    upper-dim-d.3 $e |- ( ph -> Cong ( b p b q ) ) $.
    upper-dim-d.4 $e |- ( ph -> Cong ( c p c q ) ) $.
    $( Upper dimension axiom ax-A9 in deduction form. $)
    upper-dim-d
        $p |- ( ph -> ( Bet ( a b c ) \/ ( Bet ( b c a ) \/ Bet ( c a b ) ) ) )
        $=
          ( wffbetw wo wffcong wa weq wn jca ax-A9 syl orass sylib )
          ABCDKZCDBKZLDBCKZLZUBUCUDLLABEBFMZCECFMZNZDEDFMZNZEFOPZNUEAUJUKAUHUIAUFUGHIQJQGQ
          BCDEFRSUBUCUDTUA $.
$}

${
    $d a b c $.
    $( Lower dimension axiom ax-A8: there are three points that are not collinear. $)
    lower-dim-col
        $p |- E. a E. b E. c -. Col ( a b c )
        $=
          ( wffcol wn wex wffbetw wa ax-A8 wo df-col notbii ioran anbi2i 3bitri anass
          bitr4i 3exbii mpbir )
          ABCDZEZCFBFAFABCGZEZBCAGZEZHCABGZEZHZCFBFAFABCIUAUHABCUAUCUEUGHZHZUHUAUBUDUFJZJZ
          EUCUKEZHUJTULABCKLUBUKMUMUIUCUDUFMNOUCUEUGPQRS $.
$}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Betweenness, and segments congruent to their own null segment
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

${
    $d ph m n o $.
    $d x m n o $.
    $d y m n o $.
    a3-unique-segcon-d.1 $e |- ( ph -> -. q = a ) $.
    a3-unique-segcon-d.2 $e |- ( ph -> Bet ( q a x ) ) $.
    a3-unique-segcon-d.3 $e |- ( ph -> Bet ( q a y ) ) $.
    a3-unique-segcon-d.4 $e |- ( ph -> Cong ( a x a y ) ) $.
    $( Uniqueness of segment construction when both points are at the same distance. Otherwise every point would be equidistant from x and y, and the plane would be a line. $)
    a3-unique-segcon-d
        $p |- ( ph -> x = y )
        $=
          ( pointm pointn pointo wffcol wn wex weq lower-dim-col wa wffbetw wo simpr
          wffcong cong-ref a1i a3-five-segment-d cong-2143-d ad2antrr upper-dim-d df-col
          sylibr simplr pm2.21fal efald ex exlimdvv exlimdv mpi )
          AJKLMZNZLOKOZJOBCPZJKLQAUTVAJAUSVAKLAUSVAAUSRZVAVBVANZRZURVDJKLSKLJSLJKSTTURVDJK
          LBCVBVCUAAJBJCUBUSVCABJCJAEDBJEDCJFGHEDEDUBAEDUCUDZIEJEJUBAEJUCUDDJDJUBADJUCUDUE
          UFUGAKBKCUBUSVCABKCKAEDBKEDCKFGHVEIEKEKUBAEKUCUDDKDKUBADKUCUDUEUFUGALBLCUBUSVCAB
          LCLAEDBLEDCLFGHVEIELELUBAELUCUDDLDLUBADLUCUDUEUFUGUHJKLUIUJAUSVCUKULUMUNUOUPUQ $.
$}

${
    $d p x y $.
    $( Trivial Betweenness identity using A4, A6 and A7. ( Orion Jordan ) $)
    a3-betwid
        $p |- Bet ( p p p )
        $= ( vy wffbetw wa weq ax-A6 equcomd ax-predB2 mpcom adantr vx wex ax-A7 wffcong ax-A4 pm4.24 birani eximii exlimiiv ) ABACZTDZAAACZBTUBTBAETUBTABABFGBAAAHIJAAKCZUCDZUAB LKBAAKAAMUCAKAANZDUDKKAAAAOUCUDUEUCPQRSS $.
$}

${
    $d ph x $.
    $d x a $.
    $d x b $.
    $d x d $.
    l1-betw-sym-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    l1-betw-sym-d.2 $e |- ( ph -> Bet ( b d c ) ) $.
    $( Lemma for betw-sym-d: a consequence of Pasch ( ax-A7 ) and ax-A6. With d = c it reverses a betweenness. $)
    l1-betw-sym-d
        $p |- ( ph -> Bet ( d b a ) )
        $=
          ( vx wffbetw wa wex ax-A7 syl2anc weq simprl ax-A6 syl equcomd simprr
          ax-predB2 sylc exlimddv )
          ACHCIZEHBIZJZECBIZHABCDICEDIUEHKFGHBCDCELMAUEJZHCNUDUFUGCHUGUCCHNAUCUDOCHPQRAUCU
          DSHCEBTUAUB $.
$}

${
    l1-a3-null-d.1 $e |- ( ph -> -. p = q ) $.
    l1-a3-null-d.2 $e |- ( ph -> Cong ( a p a q ) ) $.
    l1-a3-null-d.3 $e |- ( ph -> Cong ( b p b q ) ) $.
    $( Lemma for a3-null-d: if a and b are both equidistant from two different points, then a lies between a and b. This is ax-A9 for the points a, a, b. $)
    l1-a3-null-d
        $p |- ( ph -> Bet ( a a b ) )
        $=
          ( wffbetw wo simpr wa weq ax-A6 syl a3-betwid ax-predB3 sylc mpjaodan
          a1i l1-betw-sym-d upper-dim-d )
          ABBCIZUCBCBIZCBBIZJZAUCKAUFLZUDUCUEUGUDLZBCMZBBBIZUCUHUDUIUGUDKBCNOUJUHBPZTBCBBQ
          RUGUELZCBBBUGUEKUJULUKTUAAUFKSABBCDEFGGHUBS $.
$}

${
    $d ph d e $.
    $d b d e $.
    $d c d e $.
    $d q d e $.
    l2-a3-null-d.1 $e |- ( ph -> -. q = b ) $.
    l2-a3-null-d.2 $e |- ( ph -> Bet ( q b c ) ) $.
    l2-a3-null-d.3 $e |- ( ph -> Cong ( b c b b ) ) $.
    $( Lemma for a3-null-d: the case where a point q different from b lies before b. If b and c were different, extend bc to d. Then b and c, and so also q, are equidistant from b and d, and l1-a3-null-d gives Bet ( q b b ), against the uniqueness of segment construction. $)
    l2-a3-null-d
        $p |- ( ph -> b = c )
        $=
          ( pointd pointe weq wn wa wffbetw wffcong ad3antrrr a3-five-segment-d
          a1i adantr cong-ref l1-betw-sym-d wfal wex ax-A4 simplr simpr equcomd
          simprl ax-predB3 ax-A6 syl mtand a3-betwid ad2antrr simprr cong-lhs-d
          sylc cong-sym-d equcomi nsyl cong-trans-d a3-unique-segcon-d exlimddv
          l1-a3-null-d pm2.21fal efald )
          ABCJZAVFKZLZBCHMZCHBBNZLZUAHVKHUBVHHCBBBUCQVHVKLZCBIMZBIBBNZLZUAIVOIUBVLIBBBCUCQ
          VLVOLZVFVPBCBDADBJKVGVKVOEOVPBBDDVPBDBHVLBHJZKVOVLVQVFAVGVKUDZVLVQLZBCBMZVFVSHBJ
          VIVTVSBHVLVQUEUFVLVIVQVHVIVJUGZRHBBCUHUPBCUIUJUKRZVLBBBHNVOVLBHBBVLHBBBVLBCHBBBB
          BVRWABBBMVLBULQABCBBNVGVKGUMZVHVIVJUNZBBBBNVLBBSQVLBCBBWCUOZPUOUQRZVPCBDBCBDHVHC
          BJZKVKVOVHVFWGAVGUECBURUSUMZVPDBCCADBCMVGVKVOFOZVPCCIBVPCIBHWBVLCBCHNVOVLCBBBCHW
          EVLCHBBWDUQUTRZVPCBIBCBIHWHVLVMVNUGZWKCBCBNVPCBSQZBIBINVPBISQWJWFPVCWKTTZWMWLBDB
          DNVPBDSQWJWFPZVCVPDDCBVPDCBHWBWNWJVCWITTWIABBBCNVGVKVOABCBBGUQOVAVLVGVOVRRVDVBVB
          VE $.
$}

${
    $d x a $.
    $d x b $.
    $( Theorem 3.1 of [SST]. $)
    betw-id
        $p |- Bet ( a b b )
        $=
          ( wffbetw wtru weq wa simpr a3-betwid a1i ax-predB2 sylc ax-predB3 wn vx wffcong
          wex ax-A4 simplr simprl simprr l2-a3-null-d equcomd exlimddv pm2.61dan mptru )
          ABBCZDABEZUFDUGFZUGABACZUFDUGGZUHUGAAACZUIUJUKUHAHIABAAJKABABLKDUGMZFZABNCZBNBBO
          ZFZUFNUPNPUMNBBBAQIUMUPFZNBEUNUFUQBNUQBNADULUPRUMUNUOSZUMUNUOTUAUBURNBABLKUCUDUE $.
$}

${
    betw-sym-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    $( Theorem 3.2 of [SST]. $)
    betw-sym-d
        $p |- ( ph -> Bet ( c b a ) )
        $= ( wffbetw betw-id a1i l1-betw-sym-d ) ABCDDECDDFACDGHI $.
$}

${
    $( Theorem 3.3 of [SST]. $)
    betw-id2
        $p |- Bet ( a a b )
        $= ( wffbetw wtru betw-id a1i betw-sym-d mptru ) AABCDBAABAACDBAEFGH $.
$}

${
    $d x y z v u a c m n o $.
    $d x y z v u b c m n o $.
    $( Every segment ab can be extended beyond b by a segment that is not null. Otherwise all segments would be congruent, and the plane would be a line. Theorem 3.14 of [SST]. $)
    a3-extend
        $p |- E. c ( Bet ( a b c ) /\ -. b = c )
        $=
          ( wffbetw weq wn wa wex wtru pointm pointn pointo wffcol lower-dim-col vx
          wffcong ax-A4 a1i vy vz vu vv wo simp-11r simpr equcomd betw-id2 ax-predB1 sylc
          col-intro-1-d mtand simprr ad5antr ax-predC2 cong-sym-d ad3antrrr cong-trans-d
          adantr cong-4321-d ad4antr ad2antrr upper-dim-d df-col sylibr pm2.21dd simprl
          jca eq-betw-3 equequ2 notbid anbi12d biimprd spimevw syl pm2.61dan exlimddv ex
          exlimdvv exlimdv mpi mptru )
          ABCDZBCEZFZGZCHZIJKLMZFZLHKHZJHWFJKLNIWIWFJIWHWFKLIWHWFIWHGZABODZBOJKPZGZWFOWMOH
          WJOBJKAQRWJWMGZABSDZBSLJPZGZWFSWQSHWNSBLJAQRWNWQGZABTDZBTLKPZGZWFTXATHWRTBLKAQRW
          RXAGZABUADZBUAJJPZGZWFUAXEUAHXBUABJJAQRXBXEGZABUBDZBUBKKPZGZWFUBXIUBHXFUBBKKAQRX
          FXIGZBOEZWFXJXKGZBSEZWFXLXMGZBTEZWFXNXOGZBUAEZWFXPXQGZBUBEZWFXRXSGZWGWFXTJKLDZKL
          JDLJKDUCUCWGXTJKLJKXTJKEZWGIWHWMWQXAXEXIXKXMXOXQXSUDZXTYBGZJKLYDKJEKKLDZYAYDJKXT
          YBUEUFYEYDKLUGRKJKLUHUIUJUKXRJJJKPXSXRJJBBJKXRBBJJXRUABEXDBBJJPXRBUAXPXQUEUFXFXD
          XIXKXMXOXQXBXCXDULUMUABBJJUNUIUOXLBBJKPZXMXOXQXLOBEWLYFXLBOXJXKUEUFWNWLWQXAXEXIX
          KWJWKWLULUMOBBJKUNUIZUPUQURXTKJBBKKXLKJBBPXMXOXQXSXLBBJKYGUSUTXTUBBEXHBBKKPXTBUB
          XRXSUEUFXJXHXKXMXOXQXSXFXGXHULUMUBBBKKUNUIUQXPLJLKPXQXSXPLJBBLKXNLJBBPXOXNBBLJXN
          SBEWPBBLJPXNBSXLXMUEUFWRWPXAXEXIXKXMWNWOWPULUMSBBLJUNUIUOURXPTBEWTBBLKPXPBTXNXOU
          EUFXBWTXEXIXKXMXOWRWSWTULUMTBBLKUNUIUQVAVBJKLVCVDYCVEXRXSFZGZXGYHGZWFYIXGYHXJXGX
          KXMXOXQYHXFXGXHVFUMXRYHUEVGYJWECUBCUBEZWEYJYKWBXGWDYHABCUBVHYKWCXSCUBBVIVJVKVLVM
          VNVOXPXQFZGZXCYLGZWFYMXCYLXFXCXIXKXMXOYLXBXCXDVFUMXPYLUEVGYNWECUACUAEZWEYNYOWBXC
          WDYLABCUAVHYOWCXQCUABVIVJVKVLVMVNVOXNXOFZGZWSYPGZWFYQWSYPXBWSXEXIXKXMYPWRWSWTVFU
          MXNYPUEVGYRWECTCTEZWEYRYSWBWSWDYPABCTVHYSWCXOCTBVIVJVKVLVMVNVOXLXMFZGZWOYTGZWFUU
          AWOYTWRWOXAXEXIXKYTWNWOWPVFUMXLYTUEVGUUBWECSCSEZWEUUBUUCWBWOWDYTABCSVHUUCWCXMCSB
          VIVJVKVLVMVNVOXJXKFZGZWKUUDGZWFUUEWKUUDWNWKWQXAXEXIUUDWJWKWLVFUMXJUUDUEVGUUFWECO
          COEZWEUUFUUGWBWKWDUUDABCOVHUUGWCXKCOBVIVJVKVLVMVNVOVPVPVPVPVPVQVRVSVTWA $.
$}

${
    $d ph x $.
    $d x b $.
    $d x c $.
    a3-null-d.1 $e |- ( ph -> Cong ( b c b b ) ) $.
    $( First main step: a segment congruent to its OWN null segment is null. So A3 can only fail if two null segments ` a a ` and ` b b ` are not congruent, that is, if there are points of different kinds ( df-kind ). $)
    a3-null-d
        $p |- ( ph -> b = c )
        $=
          ( vx wffbetw weq wn wa wex a3-extend a1i simprr equcomi nsyl simprl betw-sym-d
          wffcong adantr l2-a3-null-d exlimddv )
          ACBEFZBEGZHZIZBCGEUEEJACBEKLAUEIZBCEUFUCEBGAUBUDMEBNOUFCBEAUBUDPQABCBBRUEDSTUA $.
$}

${
    a3-null2-d.1 $e |- ( ph -> Cong ( b c c c ) ) $.
    $( The theorem a3-null-d for the other end point. $)
    a3-null2-d
        $p |- ( ph -> b = c )
        $= ( cong-lhs-d a3-null-d equcomd ) ACBACBABCCCDEFG $.
$}

${
    $d ph x $.
    $d x a $.
    $d x b $.
    $d x c $.
    betw-134-d.1 $e |- ( ph -> Bet ( a b d ) ) $.
    betw-134-d.2 $e |- ( ph -> Bet ( b c d ) ) $.
    $( Theorem 3.5(1) of [SST]. $)
    betw-134-d
        $p |- ( ph -> Bet ( a b c ) )
        $=
          ( vx wffbetw wa wex ax-A7 syl2anc weq simprl ax-A6 syl equcomd simprr ax-predB2
          sylc betw-sym-d exlimddv )
          ACHCIZDHBIZJZBCDIHABCEICDEIUFHKFGHBCECDLMAUFJZDCBUGHCNUEDCBIUGCHUGUDCHNAUDUEOCHP
          QRAUDUESHCDBTUAUBUC $.
$}

${
    betw-241-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-241-d.2 $e |- ( ph -> Bet ( a c d ) ) $.
    $( Theorem 3.6(1) of [SST]. $)
    betw-241-d
        $p |- ( ph -> Bet ( b c d ) )
        $= ( betw-sym-d betw-134-d ) AEDCAEDCBABDEGHABCDFHIH $.
$}

${
    $d ph x $.
    $d x a $.
    $d x c $.
    $d x d $.
    betw-142-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-142-d.2 $e |- ( ph -> Bet ( b c d ) ) $.
    betw-142-d.3 $e |- ( ph -> -. b = c ) $.
    $( Theorem 3.7(1) of [SST]. $)
    betw-142-d
        $p |- ( ph -> Bet ( a c d ) )
        $=
          ( vx wffbetw wffcong wa wex ax-A4 a1i weq wn adantr simprl betw-241-d simprr
          a3-unique-segcon-d ax-predB3 sylc exlimddv )
          ABDIJZDIDEKZLZBDEJZIUHIMAIDDEBNOAUHLZIEPUFUIUJIEDCACDPQUHHRUJBCDIABCDJUHFRAUFUGS
          ZTACDEJUHGRAUFUGUAUBUKIEBDUCUDUE $.
$}

${
    betw-132-d.1 $e |- ( ph -> Bet ( b c d ) ) $.
    betw-132-d.2 $e |- ( ph -> Bet ( a b d ) ) $.
    $( Theorem 3.5(2) of [SST]. $)
    betw-132-d
        $p |- ( ph -> Bet ( a c d ) )
        $=
          ( weq wffbetw wa simpr adantr ax-predB2 sylc wn betw-134-d betw-142-d pm2.61dan
          )
          ACDHZBDEIZASJSBCEIZTASKAUASGLCDBEMNASOZJBCDEABCDIUBABCDEGFPLACDEIUBFLAUBKQR $.
$}

${
    betw-143-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-143-d.2 $e |- ( ph -> Bet ( b c d ) ) $.
    betw-143-d.3 $e |- ( ph -> -. b = c ) $.
    $( Theorem 3.7(2) of [SST]. $)
    betw-143-d
        $p |- ( ph -> Bet ( a b d ) )
        $= ( betw-sym-d weq equcomi nsyl betw-142-d ) AECBAEDCBACDEGIABCDFIACDJDCJHDCKLMI $.
$}

${
    betw-243-d.1 $e |- ( ph -> Bet ( a c d ) ) $.
    betw-243-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    $( Theorem 3.6(2) of [SST]. $)
    betw-243-d
        $p |- ( ph -> Bet ( a b d ) )
        $= ( betw-sym-d betw-132-d ) AECBAEDCBABCDGHABDEFHIH $.
$}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Points of the same kind
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

$( Declare Kind symbol $)
$c Kind $.

$( Extend wff notation to include Kind (points of the same kind). $)
wffkind $a wff Kind ( a b ) $.

${
    $( Two points are of the same kind if their null segments are congruent. By A3 all points are of the same kind; the theorems of this section show it without A3. $)
    df-kind $a |- ( Kind ( a b ) <-> Cong ( a a b b ) ) $.
$}

${
    $( Equality substitution in place 1 of ` Kind `. $)
    eq-kind-1
        $p |- ( e = f -> ( Kind ( e b ) <-> Kind ( f b ) ) )
        $=
          ( weq wffcong wffkind eq-cong-1 eq-cong-2 bitrd df-kind 3bitr4g )
          BCDZBBAAEZCCAAEZBAFCAFLMCBAAENBAABCGCAABCHIBAJCAJK $.
$}

${
    $( Every point is of the same kind as itself. $)
    a3-kind-1
        $p |- Kind ( a a )
        $= ( wffkind wtru wffcong cong-ref a1i df-kind sylibr mptru ) AABZCAAAADZJKCAAEFAAGHI $.
$}

${
    a3-kind-2-d.1 $e |- ( ph -> Kind ( a b ) ) $.
    $( Being of the same kind is symmetric. $)
    a3-kind-2-d
        $p |- ( ph -> Kind ( b a ) )
        $= ( wffcong wffkind df-kind sylib cong-sym-d sylibr ) ACCBBECBFABBCCABCFBBCCEDBCGHICBGJ $.
$}

${
    a3-nullk-d.1 $e |- ( ph -> Kind ( a c ) ) $.
    a3-nullk-d.2 $e |- ( ph -> Cong ( a b c c ) ) $.
    $( The statement of A3 when a and c are of the same kind. $)
    a3-nullk-d
        $p |- ( ph -> a = b )
        $=
          ( wffkind wffcong df-kind sylib cong-sym-d cong-trans-d a3-null-d )
          ABCABCDDBBFABBDDABDGBBDDHEBDIJKLM $.
$}

${
    a3-segadd-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    a3-segadd-d.2 $e |- ( ph -> Bet ( f g h ) ) $.
    a3-segadd-d.3 $e |- ( ph -> Kind ( a f ) ) $.
    a3-segadd-d.4 $e |- ( ph -> Cong ( a b f g ) ) $.
    a3-segadd-d.5 $e |- ( ph -> Cong ( b c g h ) ) $.
    $( Segment addition, Theorem 2.11 of [SST], for segments that start at points of the same kind. $)
    a3-segadd-d
        $p |- ( ph -> Cong ( a c f h ) )
        $=
          ( weq wffcong wa wffkind a3-kind-2-d adantr simpr equcomd ax-predC2 sylc
          cong-sym-d a3-nullk-d ax-predC1 ax-predC3 wn wffbetw df-kind sylib cong-2143-d
          a3-five-segment-d pm2.61dan )
          ABCMZBDEGNZAUNOZFEMBDFGNZUOUPEFUPEFBAEBPUNABEJQRUPBBEFUPCBMZBCEFNZBBEFNUPBCAUNST
          ZAUSUNKRCBBEFUAUBUCUDTUPURCDFGNZUQUTAVAUNLRCBDFGUEUBFEBDGUFUBAUNUGZOZDBGEVCBCDBE
          FGEAVBSABCDUHVBHRAEFGUHVBIRAUSVBKRAVAVBLRABBEENZVBABEPVDJBEUIUJRACBFENVBABCEFKUK
          RULUKUM $.
$}

${
    $d ph x y m q $.
    $d x y a m q $.
    $d x y b m q $.
    $d x y g m q $.
    $d x y f $.
    a3-kindtr-d.1 $e |- ( ph -> Kind ( a f ) ) $.
    a3-kindtr-d.2 $e |- ( ph -> Cong ( a b f g ) ) $.
    $( If two congruent segments start at points of the same kind, they end at points of the same kind. $)
    a3-kindtr-d
        $p |- ( ph -> Kind ( b g ) )
        $=
          ( pointm wffbetw weq wn wa wffkind wex a3-extend a1i pointq vx wffcong ax-A4 vy
          simprr ad3antrrr simpr equcomd simprl ax-predB3 sylc ax-A6 syl mtand equcomi
          nsyl simplrl simplrr betw-143-d betw-sym-d ad2antrr ad5antr ax-predC2 cong-sym-d
          a3-nullk-d ad4antr adantr a3-segadd-d cong-2143-d a3-five-segment-d df-kind
          sylibr exlimddv )
          ACBHIZBHJZKZLZCEMZHVNHNACBHOPAVNLZBHQIZHQJKZLZVOQVSQNVPBHQOPVPVSLZEDRIZDRBHSZLZV
          ORWCRNVTRDBHETPVTWCLZDRUAIZRUAHQSZLZVOUAWGUANWDUARHQDTPWDWGLZCCEESVOWHQBCCUADEEW
          HBQJZQBJZWHWIVLVPVMVSWCWGAVKVMUBUCZWHWILZBHBIZVLWLWJVQWMWLBQWHWIUDUEVTVQWCWGWIVP
          VQVRUFZUCQBBHUGUHBHUIUJUKQBULUMVTQBCIWCWGVTCBQVTQBCVTCBQVTCBHQAVKVMVSUNWNAVKVMVS
          UOUPUQUQUQURZWHEDUAWHUADEWHEDUAWHEDRUAVTWAWBWGUNWDWEWFUFZWHDRJZVLWKWHWQLZBHDABDM
          ZVNVSWCWGWQFUSWRDDBHWRRDJWBDDBHSWRDRWHWQUDUEWDWBWGWQVTWAWBUBZURRDDBHUTUHVAVBUKUP
          UQUQUQZWHBQDUAWHBHQDRUAVTVQWCWGWNURZWPAWSVNVSWCWGFVCWDBHDRSWGWDDRBHWTVAVDZWHRUAH
          QWDWEWFUBVAZVEZVFZABCDESVNVSWCWGGVCZWHQBCUADEWOXAWHQQUAUASQUAMWHBHQQDRUAUAWKXBWP
          XCXDXEXDVGQUAVHVIXFXGVEXGVGCEVHVIVJVJVJVJ $.
$}

${
    a3-kindeq-d.1 $e |- ( ph -> Cong ( o a o b ) ) $.
    $( Two points are of the same kind if some point is equidistant from them. $)
    a3-kindeq-d
        $p |- ( ph -> Kind ( a b ) )
        $= ( wffkind a3-kind-1 a1i a3-kindtr-d ) ADBDCDDFADGHEI $.
$}

${
    $d ph e e2 $.
    $d a e e2 $.
    $d b e e2 $.
    $d c e e2 $.
    $d d e e2 $.
    $d e b2 e2 $.
    $d e d2 e2 $.
    $d a2 e2 $.
    $d c2 e2 $.
    a3-inner-five-segment-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    a3-inner-five-segment-d.2 $e |- ( ph -> Bet ( a2 b2 c2 ) ) $.
    a3-inner-five-segment-d.3 $e |- ( ph -> Kind ( a a2 ) ) $.
    a3-inner-five-segment-d.4 $e |- ( ph -> Cong ( a c a2 c2 ) ) $.
    a3-inner-five-segment-d.5 $e |- ( ph -> Cong ( b c b2 c2 ) ) $.
    a3-inner-five-segment-d.6 $e |- ( ph -> Cong ( a d a2 d2 ) ) $.
    a3-inner-five-segment-d.7 $e |- ( ph -> Cong ( c d c2 d2 ) ) $.
    $( Inner five-segment theorem, Theorem 4.2 of [SST], with a condition on the kinds. $)
    a3-inner-five-segment-d
        $p |- ( ph -> Cong ( b d b2 d2 ) )
        $=
          ( weq wffcong wa wffbetw simpr equcomd adantr ax-predB3 sylc ax-A6 syl wffkind
          a3-kind-2-d ax-predC2 cong-sym-d a3-nullk-d ax-predC3 ax-predC1 wn pointe wex
          a3-extend a1i pointe2 ax-A4 simprr equcomi nsyl ad2antrr simprl betw-241-d
          betw-sym-d ad3antrrr cong-4321-d cong-2143-d simpllr simplrl a3-five-segment-d
          exlimddv pm2.61dan )
          ABDQZCEGIRZAVQSZBCQZBEGIRZVRVSBCBTZVTVSDBQZBCDTZWBVSBDAVQUAUBZAWDVQJUCDBBCUDUEBC
          UFUGVSFGQZBEFIRZWAVSFGFTZWFVSHFQFGHTZWHVSFHVSFHBAFBUHVQABFLUIUCVSBBFHVSWCBDFHRZB
          BFHRWEAWJVQMUCDBBFHUJUEUKULUBAWIVQKUCHFFGUDUEFGUFUGAWGVQOUCFGBEIUMUEBCEGIUNUEAVQ
          UOZSZBDUPTZDUPQZUOZSZVRUPWPUPUQWLBDUPURUSWLWPSZFHUTTZHUTDUPRZSZVRUTWTUTUQWQUTHDU
          PFVAUSWQWTSZUPDCEUTHGIWQUPDQZUOWTWQWNXBWLWMWOVBUPDVCVDUCWQUPDCTWTWQCDUPWQUPDCWQC
          DUPWQBCDUPAWDWKWPJVEWLWMWOVFVGVHVHVHUCXAGHUTXAUTHGXAGHUTXAFGHUTAWIWKWPWTKVIWQWRW
          SVFZVGVHVHVHXAHUTDUPWQWRWSVBZVJADCHGRWKWPWTACDGHNVKVIXABDUPEFHUTIAWKWPWTVLWLWMWO
          WTVMXCAWJWKWPWTMVIXAHUTDUPXDUKAWGWKWPWTOVIADEHIRWKWPWTPVIZVNXEVNVOVOVP $.
$}

${
    $d x a b2 d2 e2 $.
    $d x b b2 d2 e2 $.
    $d x c b2 d2 e2 $.
    $d x a2 b2 d2 e2 $.
    $d x b2 c2 d2 e2 $.
    $d ph x d2 e2 $.
    a3-t45-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    a3-t45-d.2 $e |- ( ph -> Kind ( a a2 ) ) $.
    a3-t45-d.3 $e |- ( ph -> Cong ( a c a2 c2 ) ) $.
    $( Theorem 4.5 of [SST], with a condition on the kinds. $)
    a3-t45-d
        $p |- ( ph -> E. b2 ( Bet ( a2 b2 c2 ) /\ ( Cong ( a b a2 b2 ) /\ Cong ( b c b2 c2 ) ) ) )
        $=
          ( pointd2 wffbetw weq wn wa wffcong wex a3-extend a1i vx ax-A4 pointe2 simprr
          equcomi nsyl ad2antrr simprl simplrl betw-243-d betw-sym-d ad3antrrr betw-241-d
          wffkind cong-sym-d adantr a3-segadd-d cong-trans-d a3-unique-segcon-d ax-predB3
          sylc ax-predC2 jca eq-betw-2 eq-cong-4 eq-cong-3 anbi12d biimprd spimevw syl
          exlimddv )
          AGEKLZEKMZNZOZEFGLZBCEFPZCDFGPZOZOZFQZKVNKQAGEKRSAVNOZKETLZETBCPZOZVTTWDTQWATEBC
          KUASWAWDOZKTUBLZTUBCDPZOZVTUBWHUBQWEUBTCDKUASWEWHOZETGLZBCETPZCDTGPZOZOZVTWIWJWM
          WIUBGMZETUBLWJWIUBGEKWAKEMZNWDWHWAVLWPAVKVMUCKEUDUEUFWIUBEKWIKEUBWIKETUBWEWFWGUG
          ZWAWBWCWHUHZUIUJUJWAKEGLWDWHWAGEKAVKVMUGUJUFWIEUBBDEGWIBDEUBWIBCDETUBABCDLVNWDWH
          HUKWIUBTEWIETUBWIKETUBWRWQULUJUJZABEUMVNWDWHIUKWEWKWHWEETBCWAWBWCUCUNUOZWITUBCDW
          EWFWGUCZUNUPUNABDEGPVNWDWHJUKUQURZWSUBGETUSUTWIWKWLWTWITGCDWIWOWGTGCDPXBXAUBGTCD
          VAUTUNVBVBWNVSFTFTMZVSWNXCVOWJVRWMEGFTVCXCVPWKVQWLBCEFTVDCDGFTVEVFVFVGVHVIVJVJVJ $.
$}

${
    $d ph b3 $.
    $d a b3 $.
    $d b b3 $.
    $d c b3 $.
    $d a2 b3 $.
    $d b2 b3 $.
    $d c2 b3 $.
    a3-t46-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    a3-t46-d.2 $e |- ( ph -> Kind ( a a2 ) ) $.
    a3-t46-d.3 $e |- ( ph -> Cong ( a b a2 b2 ) ) $.
    a3-t46-d.4 $e |- ( ph -> Cong ( a c a2 c2 ) ) $.
    a3-t46-d.5 $e |- ( ph -> Cong ( b c b2 c2 ) ) $.
    $( Theorem 4.6 of [SST], with a condition on the kinds. $)
    a3-t46-d
        $p |- ( ph -> Bet ( a2 b2 c2 ) )
        $=
          ( pointb3 wffbetw wffcong wa a3-t45-d weq simprl wffkind a3-kind-1 a1i cong-ref
          simprr simpld cong-sym-d adantr cong-trans-d cong-4312-d simprd
          a3-inner-five-segment-d a3-null-d ax-predB2 sylc exlimddv )
          AEMGNZBCEMOZCDMGOZPZPZEFGNZMABCDEMGHIKQAUTPZMFRUPVAVBMFVBMMMFVBEMGMEMGFAUPUSSZVC
          EETVBEUAUBEGEGOVBEGUCUBMGMGOVBMGUCUBVBEMBCEFVBBCEMVBUQURAUPUSUDZUEUFABCEFOUTJUGU
          HVBGFMGVBGFCDMGAGFCDOUTACDFGLUIUGVBUQURVDUJUHUIUKUFULVCMFEGUMUNUO $.
$}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Collinearity and connectivity of betweenness
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

${
    $( Permutation of colinearity $)
    col-231
        $p |- ( Col ( a b c ) -> Col ( b c a ) )
        $=
          ( wffcol wffbetw wo wa simpr col-intro-3-d col-intro-1-d col-intro-2-d mpjaodan
          id df-col sylib )
          ABCDZABCEZBCADZBCAEZCABEZFZPQGBCAPQHIPUAGZSRTUBSGBCAUBSHJUBTGBCAUBTHKPUAHLPPQUAF
          PMABCNOL $.
$}

${
    $( Permutation of colinearity $)
    col-213
        $p |- ( Col ( a b c ) -> Col ( b a c ) )
        $=
          ( wffcol wffbetw wo wa simpr betw-sym-d col-intro-3-d col-intro-2-d
          col-intro-1-d mpjaodan id df-col sylib )
          ABCDZABCEZBACDZBCAEZCABEZFZQRGZBACUCABCQRHIJQUBGZTSUAUDTGZBACUEBCAUDTHIKUDUAGZBA
          CUFCABUDUAHILQUBHMQQRUBFQNABCOPM $.
$}

${
    $( Permutation of colinearity $)
    col-312
        $p |- ( Col ( a b c ) -> Col ( c a b ) )
        $= ( wffcol id col-231 syl ) ABCDZBCADZCABDHHIHEABCFGBCAFG $.
$}

${
    $( Permutation of colinearity $)
    col-321
        $p |- ( Col ( a b c ) -> Col ( c b a ) )
        $= ( wffcol id col-231 syl col-213 ) ABCDZBCADZCBADIIJIEABCFGBCAHG $.
$}

${
    $( Permutation of colinearity $)
    col-132
        $p |- ( Col ( a b c ) -> Col ( a c b ) )
        $= ( wffcol id col-312 syl col-213 ) ABCDZCABDZACBDIIJIEABCFGCABHG $.
$}

${
    $( Two points are always collinear. $)
    col-id
        $p |- Col ( a a b )
        $=
          ( wffcol wtru wffbetw betw-id a1i betw-sym-d col-intro-1-d mptru )
          AABCDAABDBAADAABDBAABAAEDBAFGHHHIJ $.
$}

${
    $( Two points are always collinear. $)
    col-id2
        $p |- Col ( a b b )
        $=
          ( wffcol wtru wffbetw betw-id2 a1i betw-sym-d col-intro-1-d mptru )
          ABBCDABBDBBADABBDBBABBAEDBAFGHHHIJ $.
$}

${
    $( Two points are always collinear. $)
    col-id3
        $p |- Col ( a b a )
        $=
          ( wffcol wtru wffbetw betw-id2 a1i betw-sym-d col-intro-2-d mptru )
          ABACDABADAABDBAADAABAABEDABFGHHHIJ $.
$}

${
    a3-l413-d.1 $e |- ( ph -> Col ( a b c ) ) $.
    a3-l413-d.2 $e |- ( ph -> Kind ( a a2 ) ) $.
    a3-l413-d.3 $e |- ( ph -> Cong ( a b a2 b2 ) ) $.
    a3-l413-d.4 $e |- ( ph -> Cong ( a c a2 c2 ) ) $.
    a3-l413-d.5 $e |- ( ph -> Cong ( b c b2 c2 ) ) $.
    $( Theorem 4.13 of [SST], with a condition on the kinds. $)
    a3-l413-d
        $p |- ( ph -> Col ( a2 b2 c2 ) )
        $=
          ( wffbetw wffcol wo wa simpr wffkind adantr wffcong a3-t46-d col-intro-1-d
          a3-kindtr-d ad2antrr cong-2143-d col-intro-2-d col-intro-3-d mpjaodan df-col
          sylib )
          ABCDMZEFGNZCDBMZDBCMZOZAUKPZEFGUPBCDEFGAUKQABERUKISABCEFTZUKJSABDEGTUKKSACDFGTZU
          KLSUAUBAUOPZUMULUNUSUMPZEFGUTCDBFGEUSUMQACFRUOUMABCEFIJUCUDAURUOUMLUDACBFETUOUMA
          BCEFJUEUDADBGETZUOUMABDEGKUEZUDUAUFUSUNPZEFGVCDBCGEFUSUNQADGRUOUNABDEGIKUCUDAVAU
          OUNVBUDADCGFTUOUNACDFGLUEUDAUQUOUNJUDUAUGAUOQUHABCDNUKUOOHBCDUIUJUH $.
$}

${
    line-cong-d.1 $e |- ( ph -> -. a = b ) $.
    line-cong-d.2 $e |- ( ph -> Col ( a b c ) ) $.
    line-cong-d.3 $e |- ( ph -> Cong ( a p a q ) ) $.
    line-cong-d.4 $e |- ( ph -> Cong ( b p b q ) ) $.
    $( If a is equidistant from p and q, and b is equidistant from p and q, all points on the line ab are equidistant from p and q. Theorem 4.17 of [SST]. $)
    line-cong-d
        $p |- ( ph -> Cong ( c p c q ) )
        $=
          ( wffbetw wffcong wo wa weq wn adantr simpr cong-ref a1i a3-five-segment-d
          wffkind a3-kind-1 ad2antrr a3-inner-five-segment-d equcomi nsyl betw-sym-d
          mpjaodan wffcol df-col sylib )
          ABCDKZDEDFLZCDBKZDBCKZMZAUMNZBCDEBCDFABCOZPUMGQAUMRZUTBCBCLURBCSTCDCDLURCDSTABEB
          FLZUMIQACECFLZUMJQUAAUQNZUOUNUPVCUONZCDBECDBFVCUORZVECCUBVDCUCTCBCBLZVDCBSZTDBDB
          LVDDBSTAVBUQUOJUDAVAUQUOIUDUEVCUPNZCBDECBDFACBOZPUQUPAUSVIGCBUFUGUDVHDBCVCUPRUHZ
          VJVFVHVGTBDBDLVHBDSTAVBUQUPJUDAVAUQUPIUDUAAUQRUIABCDUJUMUQMHBCDUKULUI $.
$}

${
    $d ph e p q r b2 c2 d2 b3 $.
    $d a e p q r b2 c2 d2 b3 $.
    $d c e p q r b2 c2 d2 b3 $.
    $d d e p q r b2 c2 d2 b3 $.
    $d b e p q r b2 b3 $.
    a3-conn-d.1 $e |- ( ph -> -. a = b ) $.
    a3-conn-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    a3-conn-d.3 $e |- ( ph -> Bet ( a b d ) ) $.
    $( Connectivity of betweenness, Theorem 5.1 of [SST]. $)
    a3-conn-d
        $p |- ( ph -> ( Bet ( a c d ) \/ Bet ( a d c ) ) )
        $=
          ( pointc2 wffbetw wffcong wa wo wex ax-A4 a1i pointd2 weq simpr equcomd simprl
          ad2antrr ax-predB3 sylc olcd simplrl orcd pointb2 pointb3 pointe betw-sym-d
          adantr ax-A7 syl2anc wn pointp wfal pointr pointq wffkind simprr cong-sym-d
          a3-kindeq-d simp-5r wffcol col-intro-3-d a3-kind-1 cong-ref ad3antrrr
          cong-4312-d ad4antr wb eq-kind-1 syl mpbid a3-kind-2-d ax-predC3 a3-nullk-d
          betw-243-d betw-241-d a3-kindtr-d cong-4321-d simplrr cong-3421-d cong-trans-d
          a3-segadd-d a3-unique-segcon-d ax-predC2 ax-predC4 ad5antr a3-five-segment-d
          pm2.61dan a3-inner-five-segment-d ad6antr ax-predC1 a3-null-d pm2.21dd simplr
          equequ1 mtbid pm2.21fal inegd mtand equcomi nsyl betw-134-d cong-rhs-d ad9antr
          ad8antr ax-A6 a3-null2-d simp-6r equequ2 col-intro-2-d ad7antr col-intro-1-d
          line-cong-d simp-4r exlimddv efald mpjaodan )
          ABEIJZEIDEKZLZBDEJZBEDJZMZIYDINAIEDEBOPAYDLZBDQJZDQDEKZLZYGQYKQNYHQDDEBOPYHYKLZD
          IRZYGEQRZYLYMLZYFYEYOIDRYBYFYODIYLYMSTYHYBYKYMAYBYCUAZUBIDBEUCUDUEYLYNLZYEYFYQQE
          RYIYEYQEQYLYNSTYHYIYJYNUFQEBDUCUDUGYLBIUHJZIUHDCKZLZYMYNMZUHYTUHNYLUHIDCBOPYLYTL
          ZBQUIJZQUIECKZLZUUAUIUUEUINUUBUIQECBOPUUBUUELZDUJIJZEUJQJZLZUUAUJYLUUIUJNZYTUUEY
          LQDBJIEBJZUUJYLBDQYHYIYJUAZUKYHUUKYKYHBEIYPUKULUJQIBDEUMUNUBUUFUUILZYMUUAUUMYMLY
          MYNUUMYMSUGUUMYMUOZLZYNYMUUOYNUUOYNUOZLZIDUPJZDUPDQKZLZUQUPUUTUPNUUQUPDDQIOPUUQU
          UTLZQDURJZDURDUJKZLZUQURUVDURNUVAURDDUJQOPUVAUVDLZUPURUSJZURUSURUPKZLZUQUSUVHUSN
          UVEUSURURUPUPOPUVEUVHLZYNUVIQEUVIQEUPUVAQUPUTUVDUVHUVAQUPDUVADUPDQUUQUURUUSVAZVB
          VCUBZUVIUSUPRQEUPUSKQEUPUPKUVIUPUSUVIUPUSUVIUPUPUPUSUVIDIUPUPUSUUMUUNUUPUUTUVDUV
          HVDUVADIUPVEUVDUVHUVADIUPUVAIDUPUUQUURUUSUAUKZVFUBUVIDUSDUPUVIDUSDEDUPUVIQUJRZDU
          SDEKZUVIUVMLZYNUVNUVOQEUVOQEUVOUJQRZQEUJQKZQEQQKUVOQUJUVIUVMSTZUVOUVPUJEUJQKZUVQ
          UVRUUMUVSUUNUUPUUTUVDUVHUVMUUMDUJIEDUJIQUUFUUGUUHUAZUVTDDUTUUMDVGPDIDIKUUMDIVHPU
          JIUJIKUUMUJIVHPYLDEDQKYTUUEUUIYLDQDEYHYIYJVAZVBZVIUUFIEIQKUUIUUFQIIEUUFQIEDIEUUF
          CDRZQIEDKZUUFUWCLZUWCQIECKZUWDUUFUWCSZUWEUHIRQUHECKZUWFUWEIUHUWEIUHCUWECIUWEDIUT
          ZCIUTZYHUWIYKYTUUEUWCYHDIEYHEIDEAYBYCVAZVJZVCVKUWEDCRZUWIUWJVLUWECDUWGTZIDCVMVNV
          OVPUWEUWMYSIUHCCKUWNUUBYSUUEUWCYLYRYSVAZUBDCIUHCVQUDVRTUUFUWHUWCUUFUIUHRZUUDUWHU
          UFUIUHCBABCRUOYDYKYTUUEFVKUUFUICBUUFBCUIUUFBCDUIUUFBDQUIUUBUUCUUDUAZYLYIYTUUEUUL
          UBVSABCDJZYDYKYTUUEGVKVSUKUKUUBBCUHJUUEUUBUHCBUUBBCUHUUBBCEUHUUBBEIUHYLYRYSUAZYH
          YBYKYTYPUBVSABCEJZYDYKYTHVIVSUKUKULUUFCUHUICUUFCIUHUIDCUUBCIUHJZUUEUUBUHICUUBCIU
          HUUBBCIUHYHBCIJYKYTYHBCEIYPAUWTYDHULZVSUBUWSVTUKUKZULUUFCDUIUUFUIDCUUFCDUIUUFCDQ
          UIUUFUIQCUUFCQUIUUFBCQUIYLBCQJYTUUEYLBCDQUULAUWRYDYKGUBZVSUBUWQVTUKUKZYLCDQJZYTU
          UEYLQDCYLCDQYLBCDQUXDUULVTUKUKZUBZVSUKUKUKUUFECQUIYLEQUTYTUUEYLEQDUWBVCUBUUFQUIE
          CUUBUUCUUDVAZVBWAZUUFCEIUIQDYHCEIJZYKYTUUEYHIECYHCEIYHBCEIUXBYPVTUKUKZVIUUFDQUIU
          UFUIQDUUFDQUIUUFCDQUIUXHUXEVTUKUKUKUXJUUFQUIECUXIWBYLEIQDKYTUUEYLEIDEQDAYBYCYKWC
          YLDQDEUWAWDWEUBWFZYLYRYSUUEWCWFVJWGZUXIUIUHQECWHUDULUHIQECWHUDCDQIEWIUDUUFUWCUOZ
          LCDQIUHIEDUUFUXOSYLUXFYTUUEUXOUXGVIUUBUHIEJUUEUXOUUBEIUHUUBUHIEUUBEIUHUUBCEIUHYH
          UXKYKYTUXLUBUXCVTUKUKUKUBUUBCDUHIKUUEUXOUUBIUHDCUWOWBUBYLDQIEKYTUUEUXOYLDQDEIEUW
          AYHDEIEKYKYHEIDEUWKWDULWEVIUUFCIUHDKZUXOUUFUWPCIUIDKUXPUXNUXMUIUHCIDVQUDULADIIDK
          YDYKYTUUEUXOAIDIDIDIDKAIDVHPVJWJWKWLZYHEDIEKYKYTUUEYHEIDEUWKWBVIWEWDULWMZWNUJQEU
          JQWOUDUJQQEQVQUDWPTUUOUUPUUTUVDUVHUVMVDWQUVIUVMUOZLZEDUSDUXTQUJEDUPURUSDUVIUXSSU
          UMQUJEJZUUNUUPUUTUVDUVHUXSUUMEUJQUUFUUGUUHVAZUKZWNUVEUVFUVGUXSUFUVEQUJUPURKZUVHU
          XSUVEURUPUJQUVEQDURUPUPDUJQUUQQDRZUOUUTUVDUUQDQRZUYEUUQUYFDERZUUQUYGUUQUYGLZUYFU
          YHDQUYHEDRZYJDQDDKUYHDEUUQUYGSTZYLYJYTUUEUUIUUNUUPUYGUWAWNEDDQDWIUDWPUYHYNUYFUUO
          UUPUYGWRUYHUYIYNUYFVLUYJEDQWSVNWTXAXBUUQUYFLZDEUYKDDDEUYKUYEYJDDDEKUYKDQUUQUYFST
          YLYJYTUUEUUIUUNUUPUYFUWAWNQDDDEWHUDVBWPXCZQDXDXEUBUVAUVBUVCUAZUVAUPDUJJUVDUVAUJD
          UPUVAUPDUJUVAUPDUJIUVLUUMUUGUUNUUPUUTUVTVIXFUKUKULUVAQDUPDKZUVDUVADUPDQUVJWBZULU
          VAUVBUVCVAZAQUPUPQKYDYKYTUUEUUIUUNUUPUUTUVDAQUPQUPQUPQUPKAQUPVHPXGXHUUQUURUUSUVD
          WCWKZWBZUBUVIUJEURUSKUXSUVIURUSUJEUVIURUSURUPUJEUVEUVFUVGVAZUVEURUPUJEKUVHUVEURU
          PUJQUJEUYQUUMUJQUJEKUUNUUPUUTUVDUUMUJEUJQUXRVBVKWEULWEVBZULUVAUYNUVDUVHUXSUYOVIU
          VEUJDURDKUVHUXSUVEDURDUJUYPWBUBWKWBWLUVADEDUPKUVDUVHUVADUPDEUVADUPDQDEUVJYLYJYTU
          UEUUIUUNUUPUUTUWAWNWEVBUBWEVBZUVICUHIUPUSUVICUHRZUVIVUBLZUWMVUCDCVUCCCDCVUCICRZI
          CDCKZCCDCKVUCCIVUCCICJZCIRVUCUHCRZUXAVUFVUCCUHUVIVUBSTZUUBUXAUUEUUIUUNUUPUUTUVDU
          VHVUBUXCXIUHCCIUCUDCIXJVNTZVUCVUGYSVUEVUHUUBYSUUEUUIUUNUUPUUTUVDUVHVUBUWOXIUHCID
          CWHUDICCDCWOUDVBXKVUCYMUWMUUMUUNUUPUUTUVDUVHVUBXLVUCVUDYMUWMVLVUIICDXMVNWTXAXBUU
          BCUHIVEUUEUUIUUNUUPUUTUVDUVHUUBCUHIUUBCIUHUXCUKXNXOUVIDQCUPUSUUQUYFUOUUTUVDUVHUY
          LVIZYLDQCVEYTUUEUUIUUNUUPUUTUVDUVHYLDQCUXGVFXIVUAUVIURDQUPUSUVIURDRZUVIVUKLZYMVU
          LDIVULDDDIVULUJDRZDDUJIKZDDDIKVULDUJVULDUJVULDDDUJVULVUKUVCDDDUJKUVIVUKSUVEUVCUV
          HVUKUYPUBURDDDUJWHUDVBWPTZVULVUMUJDUJIKZVUNVUOUUMVUPUUNUUPUUTUVDUVHVUKUUMEUJQDEU
          JQIUYBUYBEEUTUUMEVGPEQEQKUUMEQVHPUJQUJQKUUMUJQVHPYHEDEIKYKYTUUEUUIUWLVKUUFQDQIKU
          UIUUFQIDQUUFQIEDDQUXQYLEDDQKYTUUEYLDQDEUWAVJUBWEVJULWMWNUJDDUJIWOUDUJDDDIVQUDVBW
          PUUMUUNUUPUUTUVDUVHVUKXLXAXBUVEURDQVEUVHUVEURDQUVEQDURUYMUKXPULUVIURUSURUPUYSVBV
          UAXQZXQUVIDQUHUPUSVUJUUFDQUHVEUUIUUNUUPUUTUVDUVHUUFDQUHUUFUHQDUUFDQUHUUFCDQUHUXH
          UUFUWPCQUIJCQUHJUXNUXEUIUHCQUCUDVTUKUKXPWNVUAVUQXQXQXQVBWPTUVIQUJEUPURUSUUMUYAUU
          NUUPUUTUVDUVHUYCWJUVEUVFUVGUAUVKUVEUYDUVHUYRULUYTWFUSUPQEUPWIUDVRTUUOUUPUUTUVDUV
          HXRXAXSXSXSXTUEWLXSXSXSYAXSXS $.
$}

${
    connectivity-between-2-d.1 $e |- ( ph -> -. a = b ) $.
    connectivity-between-2-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    connectivity-between-2-d.3 $e |- ( ph -> Bet ( a b d ) ) $.
    $( Connectivity of betweenness, Theorem 5.2 of [SST]. $)
    connectivity-between-2-d
        $p |- ( ph -> ( Bet ( b c d ) \/ Bet ( b d c ) ) )
        $=
          ( wffbetw wo wa adantr simpr betw-241-d betw-sym-d orcd olcd a3-conn-d mpjaodan
          )
          ABDEIZCDEIZCEDIZJBEDIZATKZUAUBUDEDCUDCDEUDBCDEABCDITGLATMNOOPAUCKZUBUAUEDECUECED
          UEBCEDABCEIUCHLAUCMNOOQABCDEFGHRS $.
$}

${
    $d ph p $.
    $d a p $.
    $d b p $.
    $d c p $.
    $d d p $.
    connectivity-between-3-d.1 $e |- ( ph -> Bet ( a b d ) ) $.
    connectivity-between-3-d.2 $e |- ( ph -> Bet ( a c d ) ) $.
    $( Theorem 5.3 of [SST]. $)
    connectivity-between-3-d
        $p |- ( ph -> ( Bet ( a b c ) \/ Bet ( a c b ) ) )
        $=
          ( pointp wffbetw weq wn wa wo wex a3-extend a1i simprr equcomi nsyl simprl
          betw-sym-d adantr betw-134-d connectivity-between-2-d exlimddv )
          AEBHIZBHJZKZLZBCDIBDCIMHUIHNAEBHOPAUILZHBCDUJUGHBJAUFUHQHBRSUJCBHUJHBCUJHBCEUJEB
          HAUFUHTUAZABCEIUIFUBUCUAUAUJDBHUJHBDUJHBDEUKABDEIUIGUBUCUAUAUDUE $.
$}

${
    a3-coltr-d.1 $e |- ( ph -> -. a = b ) $.
    a3-coltr-d.2 $e |- ( ph -> Col ( a b c ) ) $.
    a3-coltr-d.3 $e |- ( ph -> Col ( a b d ) ) $.
    $( Collinearity is transitive. $)
    a3-coltr-d
        $p |- ( ph -> Col ( a c d ) )
        $=
          ( wffbetw wffcol wo wa simpr col-intro-1-d col-132 syl weq wn ad2antrr simplr
          a3-conn-d mpjaodan simpllr betw-sym-d betw-243-d ad3antrrr betw-143-d col-231
          df-col sylib adantr connectivity-between-3-d betw-134-d col-213 equcomi nsyl
          ad4antr connectivity-between-2-d )
          ABCDIZBDEJZCDBIZDBCIZKZAUSLZBCEIZUTCEBIZEBCIZKZVDVELZBDEIZUTBEDIZVIVJLBDEVIVJMNV
          IVKLZBEDJZUTVLBEDVIVKMNBEDOZPVIBCDEABCQZRZUSVEFSAUSVETVDVEMUAUBVDVHLZVFUTVGVQVFL
          ZVMUTVRBEDVRBECDAUSVHVFUCVRCEBVQVFMUDUENVNPVQVGLZEBDJZUTVSEBDVSEBCDVQVGMAUSVHVGU
          CAVPUSVHVGFUFUGNEBDUHZPVDVHMUBAVEVHKZUSABCEJWBHBCEUIUJZUKUBAVCLZVAUTVBWDVALZVEUT
          VHWEVELZBDEWFBDCEWEVEMWEBDCIZVEWECDBWDVAMUDZUKUENWEVHLZVFUTVGWIVFLZVJUTVKWJVJLBD
          EWJVJMNWJVKLZVMUTWKBEDWJVKMNVNPWJBDECWEWGVHVFWHSWJCEBWIVFMUDULUBWIVGLZVTUTWLEBDW
          LEBDCWIVGMWEWGVHVGWHSUMNWAPWEVHMUBAWBVCVAWCSUBWDVBLZVEUTVHWMVELZDBEJZUTWNDBEWNDB
          CEWDVBVETWMVEMAVPVCVBVEFUFUGNDBEUNZPWMVHLZVFUTVGWQVFLZWOUTWRDBEWRDBECWDVBVHVFUCW
          RCEBWQVFMUDUMNWPPWQVGLZVJUTVKWSVJLBDEWSVJMNWSVKLZVMUTWTBEDWSVKMNVNPWSCBDEACBQZRV
          CVBVHVGAVOXAFCBUOUPUQWMCBDIVHVGWMDBCWDVBMUDSWSEBCWQVGMUDURUBWMVHMUBAWBVCVBWCSUBA
          VCMUBABCDJUSVCKGBCDUIUJUB $.
$}

${
    a3-col3-d.1 $e |- ( ph -> -. x = y ) $.
    a3-col3-d.2 $e |- ( ph -> Col ( x y a ) ) $.
    a3-col3-d.3 $e |- ( ph -> Col ( x y b ) ) $.
    a3-col3-d.4 $e |- ( ph -> Col ( x y c ) ) $.
    $( Three points on the line through two distinct points x and y are collinear. $)
    a3-col3-d
        $p |- ( ph -> Col ( a b c ) )
        $=
          ( weq wffcol wa a3-coltr-d col-231 syl adantr wb simpr equcomd eq-col-3 mpbid wn
          col-213 pm2.61dan )
          AFBKZDEFLZAUFMZDEBLZUGAUIUFABDELUIABCDEGHINBDEOPQUHBFKUIUGRUHFBAUFSTDEBFUAPUBAUF
          UCZMZFDELUGUKFBDEAUJSAFBDLZUJABFDLULABCFDGJHNBFDUDPQAFBELZUJABFELUMABCFEGJINBFEU
          DPQNFDEOPUE $.
$}

${
    a3-l21-d.1 $e |- ( ph -> -. Col ( a b c ) ) $.
    a3-l21-d.2 $e |- ( ph -> -. c = d ) $.
    a3-l21-d.3 $e |- ( ph -> Col ( a b p ) ) $.
    a3-l21-d.4 $e |- ( ph -> Col ( a b q ) ) $.
    a3-l21-d.5 $e |- ( ph -> Col ( c d p ) ) $.
    a3-l21-d.6 $e |- ( ph -> Col ( c d q ) ) $.
    $( Two different lines have at most one common point, Theorem 6.21 of [SST]. $)
    a3-l21-d
        $p |- ( ph -> p = q )
        $=
          ( weq wn wa wffcol simpr col-id a1i ad2antrr wb equcomd eq-col-2 syl mtbid
          pm2.21fal inegd adantr col-id3 a3-col3-d col-id2 efald )
          AFGNZAUNOZPZBCDQZUPFGBCDAUORUPBCFGBUPBCNZUPURPZBBDQZUTUSBDSTUSUQUTAUQOZUOURHUAUS
          CBNUQUTUBUSBCUPURRUCBDCBUDUEUFUGUHZABCFQUOJUIZABCGQUOKUIZBCBQUPBCUJTUKUPBCFGCVBV
          CVDBCCQUPBCULTUKAFGDQUOADEFGDILMDEDQADEUJTUKUIUKAVAUOHUIUGUM $.
$}

${
    $d a c m n o $.
    $d b c m n o $.
    $d ph m n o $.
    a3-noncol-d.1 $e |- ( ph -> -. a = b ) $.
    $( There is a point that is not on the line through two distinct points a and b. $)
    a3-noncol-d
        $p |- ( ph -> E. c -. Col ( a b c ) )
        $=
          ( pointm pointn pointo wffcol wn wex lower-dim-col wa weq ad4antr simpllr simplr
          simpr a3-col3-d simp-4r pm2.21dd eq-col-3 notbid biimprd spimevw syl pm2.61dan
          ex exlimdvv exlimdv mpi )
          AFGHIZJZHKGKZFKBCDIZJZDKZFGHLAUNUQFAUMUQGHAUMUQAUMMZBCFIZUQURUSMZBCGIZUQUTVAMZBC
          HIZUQVBVCMZULUQVDBCFGHABCNJUMUSVAVCEOURUSVAVCPUTVAVCQVBVCRSAUMUSVAVCTUAVBVCJZMVE
          UQVBVERVEUPDHDHNZUPVEVFUOVCBCDHUBUCUDUEUFUGUTVAJZMVGUQUTVGRVGUPDGDGNZUPVGVHUOVAB
          CDGUBUCUDUEUFUGURUSJZMVIUQURVIRVIUPDFDFNZUPVIVJUOUSBCDFUBUCUDUEUFUGUHUIUJUK $.
$}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Midpoints and point reflections
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

$( Declare Midpoint symbol $)
$c Mid $.

$( Extend wff notation to include Mid $)
wffmid $a wff Mid ( a m b ) $.

$( Definition of a Midpoint $)
df-mid $a |- ( Mid ( a m b ) <-> ( Bet ( a m b ) /\ Cong ( m a m b ) ) ) $.

$( Equality substitution in place 1 of ` Mid `. $)
predM1
    $p |- ( x = y -> ( Mid ( x m b ) -> Mid ( y m b ) ) )
    $= ( weq wffbetw wffcong wa wffmid ax-predB1 ax-predC2 anim12d df-mid 3imtr4g ) ABEZADCFZDADCGZHBDCFZDBDCGZHACDIBCDIOPRQSABDCJABDD CKLACDMBCDMN $.

$( Equality substitution in place 2 of ` Mid `. $)
predM2
    $p |- ( x = y -> ( Mid ( a x b ) -> Mid ( a y b ) ) )
    $= ( weq wffbetw wffcong wa wffmid ax-predB2 ax-predC1 ax-predC3 syld anim12d df-mid 3imtr4g ) ABEZCADFZACADGZHCBDFZBCBDGZHCDAICDBIQRTSUAABCDJQSB CADGUAABCADKABBCDLMNCDAOCDBOP $.

$( Equality substitution in place 3 of ` Mid `. $)
predM3
    $p |- ( x = y -> ( Mid ( a m x ) -> Mid ( a m y ) ) )
    $= ( weq wffbetw wffcong wa wffmid ax-predB3 ax-predC4 anim12d df-mid 3imtr4g ) ABEZCDAFZDCDAGZHCDBFZDCDBGZHCADICBDIOPRQSABCDJABDC DKLCADMCBDMN $.

${
    df-mid-intro-d.1 $e |- ( ph -> Bet ( a m b ) ) $.
    df-mid-intro-d.2 $e |- ( ph -> Cong ( m a m b ) ) $.
    $( Introduction of ` Mid `. $)
    df-mid-intro-d
        $p |- ( ph -> Mid ( a m b ) )
        $= ( wffbetw wffcong wffmid df-mid sylanbrc ) ABDCGDBDCHBCDIEFBCDJK $.
$}

${
    $( Equality substitution in place 2 of ` Mid `. $)
    eq-mid-2
        $p |- ( e = f -> ( Mid ( a e b ) <-> Mid ( a f b ) ) )
        $=
          ( weq wffbetw wffcong wa wffmid eq-betw-2 eq-cong-1 eq-cong-3 bitrd anbi12d
          df-mid 3bitr4g )
          CDEZACBFZCACBGZHADBFZDADBGZHABCIABDIQRTSUAABCDJQSDACBGUAACBCDKDABCDLMNABCOABDOP $.
$}

${
    $( Equality substitution in place 3 of ` Mid `. $)
    eq-mid-3
        $p |- ( e = f -> ( Mid ( a m e ) <-> Mid ( a m f ) ) )
        $=
          ( weq wffbetw wffcong wa wffmid eq-betw-3 eq-cong-4 anbi12d df-mid 3bitr4g )
          BCEZADBFZDADBGZHADCFZDADCGZHABDIACDIOPRQSADBCJDADBCKLABDMACDMN $.
$}

${
    $( The Midpoint predicate is symmetric. Theorem 7.2 in [SST]. $)
    mid-symmetry
        $p |- ( Mid ( a m b ) -> Mid ( b m a ) )
        $=
          ( wffmid wffbetw wffcong wa id df-mid sylib simpld betw-sym-d simprd cong-sym-d
          df-mid-intro-d )
          ABCDZBACPACBPACBEZCACBFZPPQRGPHABCIJZKLPCACBPQRSMNO $.
$}

${
    $d e m q $.
    $d e p q $.
    $( The point 'p' can always be reflected across the point 'm'. Existence portion of Theorem 7.4 of [SST]. $)
    mid-outpoint-exists
        $p |- E. q Mid ( p m q )
        $=
          ( wffmid wex wtru pointe wffbetw wffcong wa ax-A4 a1i simprl simprr cong-4312-d
          df-mid-intro-d weq eq-mid-3 biimprd spimevw syl exlimddv mptru )
          BCADZCEZFBAGHZAGBAIZJZUEGUHGEFGABABKLFUHJZBGADZUEUIBGAFUFUGMUIAGBAFUFUGNOPUJUDCG
          CGQUDUJBCGARSTUAUBUC $.
$}

${
    a3-midne-d.1 $e |- ( ph -> Mid ( a m b ) ) $.
    a3-midne-d.2 $e |- ( ph -> -. m = a ) $.
    $( If the midpoint m is different from one end of the segment, it is different from the other end. $)
    a3-midne-d
        $p |- ( ph -> -. m = b )
        $=
          ( weq wa wffcong simpr equcomd wffbetw wffmid df-mid sylib simprd adantr
          ax-predC4 sylc a3-null-d mtand )
          ADCGZDBGFAUBHZDBUCCDGDBDCIZDBDDIUCDCAUBJKAUDUBABDCLZUDABCDMUEUDHEBCDNOPQCDDBDRST
          UA $.
$}

${
    a3-midkind-d.1 $e |- ( ph -> Mid ( a m b ) ) $.
    $( The ends of a segment that has a midpoint are of the same kind. $)
    a3-midkind-d
        $p |- ( ph -> Kind ( a b ) )
        $= ( wffbetw wffcong wffmid wa df-mid sylib simprd a3-kindeq-d ) ABCDABDCFZDBDCGZABCDHNOIEBCDJKLM $.
$}

${
    $d ph z $.
    $d y z $.
    $d z m $.
    $d z p $.
    $d z q $.
    $d z r $.
    $d z s $.
    l1-mid-congruence-preserved-d.1 $e |- ( ph -> -. m = p ) $.
    l1-mid-congruence-preserved-d.2 $e |- ( ph -> -. m = q ) $.
    l1-mid-congruence-preserved-d.3 $e |- ( ph -> Mid ( p m r ) ) $.
    l1-mid-congruence-preserved-d.4 $e |- ( ph -> Mid ( q m s ) ) $.
    l1-mid-congruence-preserved-d.5 $e |- ( ph -> Bet ( m q y ) ) $.
    l1-mid-congruence-preserved-d.6 $e |- ( ph -> Cong ( m y m p ) ) $.
    $( Lemma for mid-congruence-preserved-d: the case where q is not farther from m than p. $)
    l1-mid-congruence-preserved-d
        $p |- ( ph -> Cong ( q p s r ) )
        $=
          ( vz wffbetw wffcong wa wex ax-A4 a1i adantr simprl wffkind a3-kind-1 wffmid
          df-mid sylib simprd cong-sym-d simprr a3-segadd-d weq wn simpr ad2antrr
          ax-predC2 sylc a3-null-d mtand simpld betw-sym-d betw-143-d df-mid-intro-d
          a3-midne-d cong-trans-d cong-2143-d cong-ref cong-rhs-d a3-five-segment-d
          cong-4312-d a3-inner-five-segment-d exlimddv )
          ACGNOZGNEBPZQZEDGFPNVONRANGEBCSTAVOQZCEBDCGNFACEBOVOLUAZAVMVNUBZCCUCVPCUDTZVPCNC
          BVPCGNCEBVRVQVSACGCEPVOACECGAECGOZCECGPZAEGCUEVTWAQKEGCUFUGZUHZUIUAAVMVNUJZUKZUI
          VPGNEBWDUIACDCFPZVOADCFOZWFADFCUEWGWFQJDFCUFUGZUHZUAVPNFDBVPBCNFFCDBVPBCULZCDULZ
          AWKUMVOHUAVPWJQZCDWLCCCDWLWJCBCDPZCCCDPVPWJUNAWMVOWJMUOBCCCDUPUQUIURUSVPNCBVPBCN
          VPBCGNABCGOVOAGCBABCGAGCBAGCEBAECGAVTWAWBUTZVALIVBVAVAVAUAVRACGULUMVOAEGCAEGCWNW
          CVCIVDUAVBVAVAAFCDOVOADCFAWGWFWHUTVAUAABCFCPVOACBCFACBCDCFMWIVEZVFUAVPCNCBCDWEAW
          MVOMUAVEABFFBPVOABFBFBFBFPABFVGTVHUAACFCBPVOACBCFWOUIUAVIVJVKVL $.
$}

${
    $d ph x y $.
    $d x y m $.
    $d x y p $.
    $d x y q $.
    $d x y r $.
    $d x y s $.
    mid-congruence-preserved-d.1 $e |- ( ph -> Mid ( p m r ) ) $.
    mid-congruence-preserved-d.2 $e |- ( ph -> Mid ( q m s ) ) $.
    $( Second main step: point reflection is an isometry, Theorem 7.13 of [SST]. The usual proof adds lengths measured from points that might be of different kinds; this one copies the longer distance from the centre onto the other line. $)
    mid-congruence-preserved-d
        $p |- ( ph -> Cong ( p q r s ) )
        $=
          ( weq wffcong wa simpr wffbetw wffmid equcomd adantr predM1 sylc df-mid sylib
          simprd cong-sym-d a3-null-d ax-predC3 ax-predC1 wn ad2antrr cong-2143-d
          ax-predC4 ax-predC2 vy wex ax-A4 a1i simp-4r simpllr ad4antr simplrr
          l1-mid-congruence-preserved-d vx simp-5r ad5antr simprl simplr wffkind a3-kind-1
          simprr a3-segadd-d exlimddv a3-midne-d equcomi nsyl simpld betw-sym-d ad3antrrr
          connectivity-between-2-d mpjaodan pm2.61dan )
          ABCIZCDEFJZAVSKZVSBDEFJZVTAVSLZWABEIBDBFJZWBWABEWABBBEWABBEMZBBBEJZWABEBNZWEWFKW
          ACBICEBNZWGWABCWCOAWHVSGPCBEBQRBEBSTUAUBUCAWDVSADBFMZWDADFBNZWIWDKHDFBSTZUAPBEBD
          FUDRBCDEFUERAVSUFZKZBDIZVTWMWNKZWNCBEFJZVTWMWNLZWOBFIZCBEBJZWPWOBFWOBBBFWOBBFMZB
          BBFJZWOBFBNZWTXAKWODBIWJXBWOBDWQOAWJWLWNHUGDBFBQRBFBSTUAUBUCAWSWLWNABCBEACBEMZBC
          BEJZAWHXCXDKGCEBSTUAUHUGBFCBEUIRBDCEFUJRWMWNUFZKZFBUKMZBUKBCJZKZVTUKXIUKULXFUKBB
          CFUMUNXFXIKZBDUKMZVTBUKDMZXJXKKZDCFEXMUKBCDEFAWLXEXIXKUOWMXEXIXKUPAWHWLXEXIXKGUQ
          AWJWLXEXIXKHUQXJXKLXFXGXHXKURUSUHXJXLKZBCUTMZCUTUKDJZKZVTUTXQUTULXNUTCUKDBUMUNXN
          XQKZUTBDCFEWMXEXIXLXQUOAWLXEXIXLXQVAAWJWLXEXIXLXQHVBAWHWLXEXIXLXQGVBXNXOXPVCZXRB
          CUTBUKDXSXJXLXQVDBBVEXRBVFUNXJBCBUKJXLXQXJBUKBCXFXGXHVGUBUGXNXOXPVGVHUSVIXJFBDUK
          XFFBIZUFXIXFWRXTXFDFBAWJWLXEHUGWMXELVJFBVKVLPAFBDMWLXEXIADBFAWIWDWKVMVNVOXFXGXHV
          CVPVQVIVRVR $.
$}

${
    a3-mid-betw-d.1 $e |- ( ph -> Mid ( a m a2 ) ) $.
    a3-mid-betw-d.2 $e |- ( ph -> Mid ( b m b2 ) ) $.
    a3-mid-betw-d.3 $e |- ( ph -> Mid ( c m c2 ) ) $.
    a3-mid-betw-d.4 $e |- ( ph -> Bet ( a b c ) ) $.
    $( Point reflection preserves betweenness, Theorem 7.15 of [SST]. $)
    a3-mid-betw-d
        $p |- ( ph -> Bet ( a2 b2 c2 ) )
        $= ( a3-midkind-d mid-congruence-preserved-d a3-t46-d ) ABCDFGHLABFEIMAEBCFGIJNAEBDFHIKNAECDGHJKNO $.
$}

${
    a3-mid-col-d.1 $e |- ( ph -> Mid ( a m a2 ) ) $.
    a3-mid-col-d.2 $e |- ( ph -> Mid ( b m b2 ) ) $.
    a3-mid-col-d.3 $e |- ( ph -> Mid ( c m c2 ) ) $.
    a3-mid-col-d.4 $e |- ( ph -> Col ( a b c ) ) $.
    $( Point reflection preserves collinearity. $)
    a3-mid-col-d
        $p |- ( ph -> Col ( a2 b2 c2 ) )
        $= ( a3-midkind-d mid-congruence-preserved-d a3-l413-d ) ABCDFGHLABFEIMAEBCFGIJNAEBDFHIKNAECDGHJKNO $.
$}

${
    $d x y z a p q r $.
    $d x y z b p q r $.
    $d ph y z p q r $.
    $d y z c p q r $.
    a3-isosceles-mid-d.1 $e |- ( ph -> -. Col ( a b c ) ) $.
    a3-isosceles-mid-d.2 $e |- ( ph -> Cong ( c a c b ) ) $.
    $( The base of an isosceles triangle has a midpoint, Theorem 7.25 of [SST]. $)
    a3-isosceles-mid-d
        $p |- ( ph -> E. x Mid ( a x b ) )
        $=
          ( pointp wffbetw weq wn wa wffmid wex a3-extend a1i pointq wffcong ax-A4 pointr
          simprl betw-sym-d adantr ax-A7 syl2anc vy ad2antrr simprr vz wffkind a3-kindeq-d
          a3-kind-2-d ad3antrrr wffcol col-id3 wb simpr eq-col-3 syl mtbid pm2.21fal inegd
          simplrl cong-sym-d cong-ref cong-rhs-d a3-five-segment-d cong-2143-d a3-t45-d
          ad5antr col-id2 ad6antr equcomd ax-predB3 sylc ax-A6 mtand ax-predB2
          col-intro-1-d col-231 col-132 ad4antr a3-col3-d col-intro-2-d simplrr ax-predC2
          a3-nullk-d col-321 simprd cong-4321-d a3-inner-five-segment-d a3-l413-d a3-l21-d
          ax-predC3 line-cong-d df-mid-intro-d eq-mid-2 biimprd spimevw exlimddv )
          AECHIZCHJZKZLZCDBMZBNZHXDHNAECHOPAXDLZEDQIZDQCHRZLZXFQXJQNXGQDCHESPXGXJLZCTQIZDT
          HIZLZXFTXKHCEIZQDEIXNTNXGXOXJXGECHAXAXCUAZUBUCXKEDQXGXHXIUAZUBTHQECDUDUEXKXNLZCU
          FDIZTUFEIZLZXFUFXRXAXMYAUFNXGXAXJXNXPUGXKXLXMUHZUFEDHCTUDUEXRYALZCUIQIZDTCUIRZTH
          UIQRZLZLZXFUIXRYHUINYAXRDTHCUIQYBADCUJZXDXJXNACDACDEGUKZULZUMXKDHCQRZXNXKHDQCXKE
          CHDEDQCAECJZKXDXJAYMAYMLZCDCUNZYOYNCDUOPYNCDEUNZYOAYPKZYMFUCYNYMYPYOUPAYMUQCDECU
          RUSUTVAVBUGAXAXCXJVCXQAECEDRZXDXJGUGXKDQCHXGXHXIUHZVDAEDECRXDXJAECEDGVDUGACDDCRX
          DXJACDCDCDCDRACDVEPVFUGVGZVHZUCVIUCYCYHLZCDUFMZXFUUBCDUFXRXSXTYHVCUUBTEUFCDUUBTE
          JZYPAYQXDXJXNYAYHFVJZUUBUUDLZEQCDEUUFEQJZEDJZAUUHKXDXJXNYAYHUUDAUUHAUUHLZCDDUNZU
          UJUUICDVKPUUIYPUUJAYQUUHFUCUUIUUHYPUUJUPAUUHUQCDEDURUSUTVAVBVLUUFUUGLZEDEIZUUHUU
          KQEJXHUULUUKEQUUFUUGUQVMXKXHXNYAYHUUDUUGXQVJQEEDVNVOEDVPUSVQUUFCEQUNEQCUNUUFCEQU
          UFUUDXLCEQIUUBUUDUQXRXLYAYHUUDXKXLXMUAZUMTECQVRVOVSCEQVTUSXKEQDUNZXNYAYHUUDXKEDQ
          UNZUUNXKEDQXQVSZEDQWAUSWBEQEUNUUFEQUOPWCVQYCTEUFUNYHYCTEUFYCTUFEXRXSXTUHUBWDUCUU
          BUITJTCUIDRTCTDRUUBTUIUUBCQDHTUIUUBCQDUNZYPUUEUUBUUQLZDQCDEXKDQJZKXNYAYHUUQXKUUS
          XBAXAXCXJWEXKUUSLZCHDACDUJZXDXJUUSYJUMUUTDDCHUUTQDJXIDDCHRUUTDQXKUUSUQVMXGXHXIUU
          SWEQDDCHWFVOVDWGVQWBUURUUQDQCUNUUBUUQUQCQDWHUSDQDUNUURDQUOPXKDQEUNZXNYAYHUUQXKUU
          OUVBUUPEDQVTUSWBWCVQUUBDHJZYPUUEUUBUVCLZECDUNYPUVDECDUVDHDJXAECDIUVDDHUUBUVCUQVM
          XGXAXJXNYAYHUVCXPVJHDECVNVOVSECDVTUSVQXRCQTUNZYAYHXRCTQUNZUVEXRCTQUUMVSZCTQWAUSU
          GUUBCUIQUNCQUIUNUUBCUIQYCYDYGUAZVSCUIQWAUSXRDHTUNZYAYHXRDTHUNUVIXRDTHYBVSDTHWAUS
          UGUUBDUIHUNDHUIUNUUBCTQDUIHXRUVFYAYHUVGUGAUVAXDXJXNYAYHYJVJUUBTCUIDUUBDTHCCUIQDX
          RXMYAYHYBUGZUVHAYIXDXJXNYAYHYKVJZXKYLXNYAYHUUAUMZUUBYEYFYCYDYGUHWIZADCCDRXDXJXNY
          AYHADCDCDCDCRADCVEPVFVJXKHCQDRXNYAYHXKDQCHYSWJUMWKZVHXKCQDHRXNYAYHXKHDQCYTWJUMUU
          BDTHQCUIQHUVJUVHUVKUVLUVMXKXIXNYAYHYSUMAHQQHRXDXJXNYAYHAHQHQHQHQRAHQVEPVFVJWKWLD
          UIHWAUSWMVMUVNUITTCDWNVOAYRXDXJXNYAYHGVJWOWPUUCXEBUFBUFJXEUUCCDBUFWQWRWSUSWTWTWT
          WTWT $.
$}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  The quadrilateral of the proof
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

$( Declare Miss symbol $)
$c Miss $.

$( Extend wff notation to include Miss (lines without a common point). $)
wffmiss $a wff Miss ( a b c d ) $.

${
    $d e y $.
    $d g y $.
    $d p y $.
    $d x y $.
    $( The line through ` p ` and ` g ` has no point in common with the line through ` e ` and ` x `. $)
    df-miss $a |- ( Miss ( p g e x ) <-> -. E. y ( Col ( p g y ) /\ Col ( y e x ) ) ) $.
$}

${
    $d x z $.
    $d y z $.
    $d z e $.
    $d z g $.
    $d z p $.
    a3-miss1-d.1 $e |- ( ph -> Miss ( p g e x ) ) $.
    a3-miss1-d.2 $e |- ( ph -> Col ( p g y ) ) $.
    a3-miss1-d.3 $e |- ( ph -> Col ( y e x ) ) $.
    $( Lines that miss each other have no common point. $)
    a3-miss1-d
        $p |- ( ph -> F. )
        $=
          ( vz wffcol wa wex jca weq eq-col-3 eq-col-1 anbi12d biimprd spimevw syl wffmiss
          wn df-miss sylib pm2.21fal )
          AFEJKZJDBKZLZJMZAFECKZCDBKZLZUJAUKULHINUMUIJCJCOZUIUMUNUGUKUHULFEJCPDBJCQRSTUAAF
          EDBUBUJUCGBJDEFUDUEUF $.
$}

${
    $d ph y $.
    $d x y $.
    $d y e $.
    $d y g $.
    $d y p $.
    a3-miss2-d.1 $e |- ( ( ph /\ ( Col ( p g y ) /\ Col ( y e x ) ) ) -> F. ) $.
    $( Two lines miss each other if they have no common point. $)
    a3-miss2-d
        $p |- ( ph -> Miss ( p g e x ) )
        $= ( wffcol wa wex wn wffmiss inegd nexdv df-miss sylibr ) AFECHCDBHIZCJKFEDBLAQCAQGMNBCDEFOP $.
$}

${
    $d x a d q s $.
    $d x b d q s $.
    $d ph x q s $.
    a3-isosceles-d.1 $e |- ( ph -> -. a = b ) $.
    $( For two distinct points a and b there is an isosceles triangle with apex b and base a d. $)
    a3-isosceles-d
        $p |- ( ph -> E. d ( -. Col ( a b d ) /\ Cong ( b a b d ) ) )
        $=
          ( points wffcol wn wffcong wa wex a3-noncol-d pointq wffbetw weq a3-extend a1i
          vx ax-A4 ad3antrrr simpr equcomd simplrr ax-predC2 sylc cong-4321-d a3-null2-d
          mtand adantr col-231 syl col-id3 simprl col-intro-1-d col-213 a3-coltr-d
          a3-col3-d simp-4r pm2.21fal inegd simprr cong-sym-d jca eq-col-3 notbid
          eq-cong-4 anbi12d biimprd spimevw exlimddv )
          ABCFGZHZBCDGZHZCBCDIZJZDKZFABCFELAVLJZFCMNZCMOHZJZVQMWAMKVRFCMPQVRWAJZMCRNZCRCBI
          ZJZVQRWERKWBRCCBMSQWBWEJZBCRGZHZCBCRIZJZVQWFWHWIWFWGWFWGJZVKWKCRBCFWFCROZHWGWFWL
          BCOZAWMHVLWAWEETWFWLJZBCWNCCCBWNRCOWDCCCBIWNCRWFWLUAUBWBWCWDWLUCRCCCBUDUEUFUGUHU
          IWKWGCRBGWFWGUABCRUJUKCRCGWKCRULQWFCRFGWGWFCMRFVRVSVTWEUCWFMCRGCMRGWFMCRWBWCWDUM
          UNMCRUOUKWBCMFGZWEWBFCMGWOWBFCMVRVSVTUMUNFCMUJUKUIUPUIUQAVLWAWEWGURUSUTWFCRCBWBW
          CWDVAVBVCWJVPDRDROZVPWJWPVNWHVOWIWPVMWGBCDRVDVECBCDRVFVGVHVIUKVJVJVJ $.
$}

${
    $d ph z h o $.
    $d y z h o $.
    $d z a h o $.
    $d z e h o $.
    $d z h o p $.
    $d g h $.
    a3-midline-d.1 $e |- ( ph -> -. Col ( e a f ) ) $.
    a3-midline-d.2 $e |- ( ph -> Mid ( a p f ) ) $.
    a3-midline-d.3 $e |- ( ph -> Cong ( p e p a ) ) $.
    a3-midline-d.4 $e |- ( ph -> Mid ( e g f ) ) $.
    a3-midline-d.5 $e |- ( ph -> Col ( p g y ) ) $.
    $( In a triangle a e f, let p and g be the midpoints of af and ef. If p is equidistant from a, e and f, no point y of the line pg lies on the line ae. $)
    a3-midline-d
        $p |- ( ph -> -. Col ( y e a ) )
        $=
          ( wffcol wa pointo wffmid wfal wex mid-outpoint-exists a1i vz pointh weq wn
          adantr col-id2 ad2antrr wb simpr equcomd eq-col-3 syl mtbid pm2.21fal inegd
          wffcong wffbetw df-mid sylib simprd ax-predC1 sylc ax-predC3 cong-sym-d
          a3-null-d mtand a3-midne-d ad3antrrr col-id3 col-id col-132 simpld col-intro-1-d
          col-213 a3-col3-d eq-col-1 simp-5r simpllr predM3 ax-A6 mpbid equequ2 simp-4r
          col-231 ad5antr wffkind a3-kind-1 ax-predB2 cong-trans-d line-cong-d ad4antr
          mid-symmetry mid-congruence-preserved-d cong-rhs-d a3-l413-d simplr a3-mid-col-d
          col-321 exlimddv )
          ABDCMZAWTNZDOGPZQOXBORXAGDOSTXAXBNZBUAGPZQUAXDUARXCGBUASTXCXDNZFUBGPZQUBXFUBRXEG
          FUBSTXEXFNZGDCMZXGGEGDCXAGEUCZUDZXBXDXFXACEGACEGPZWTIUEXAGCUCZCEUCZXAXMXAXMNZDCC
          MZXOXNDCUFTXNDCEMZXOAXPUDZWTXMHUGXNECUCXPXOUHXNCEXAXMUIUJDCECUKULUMUNUOXAXLNZCEX
          RCCCEXRXLCCGEUPZCCCEUPXAXLUIZXRXLGCGEUPZXSXTAYAWTXLACGEUQZYAAXKYBYANICEGURUSZUTZ
          UGGCCGEVAVBGCCCEVCVBVDVEVFZVGZVHGEGMZXGGEVIZTXGGOGEDXCGOUCZUDZXDXFXCDOGXAXBUIZXA
          GDUCZUDXBXAYLXAYLNZDDCMZYNYMDCVJTYMXHYNXAXHUDZYLXAXHXPAXQWTHUEZXAXHNZGCDCEXAXLUD
          XHYEUEYQXHGCDMXAXHUIGDCVKULGCCMYQGCUFTAGCEMZWTXHACGEMZYRACGEAYBYAYCVLVMZCGEVNULU
          GVOVFZUEYMYLXHYNUHXAYLUIDCGDVPULUMUNUOUEVGZUGGOGMXGGOVITXGGEOMGOEMXGBUAGEOXGBUAU
          CZXHXAYOXBXDXFUUAVHZXGUUCNZWTXHAWTXBXDXFUUCVQUUEBGUCZWTXHUHUUEBGBUQZUUFUUEUUGGBG
          BUPZUUEBBGPZUUGUUHNUUEUABUCXDUUIUUEBUAXGUUCUIUJXCXDXFUUCVRUABBGVSVBBBGURUSVLBGVT
          ULDCBGVPULWAVFXEBUAGMZXFXEBGUAMUUJXEBGUAXEBGUAUQZGBGUAUPZXEXDUUKUULNXCXDUIZBUAGU
          RUSVLVMBGUAVKULUEXGEOBUAEXGEOUCZXHUUDXGUUNNZGEGDCUUOYIXIXCYJXDXFUUNUUBVHUUOOEUCZ
          YIXIUHUUOEOXGUUNUIUJZOEGWBULUMYGUUOYHTUUODGEMZGEDMZUUODGEUUODGEUQZGDGEUPZUUODEGP
          ZUUTUVANUUOUUPXBUVBUUQXAXBXDXFUUNWCOEDGVSVBDEGURUSVLVMDGEWDZULAGECMZWTXBXDXFUUNA
          YSUVDYTCGEWDULZWEVOVFZXGBEOMEOBMXGBDCBEOAWTXBXDXFWCBBWFXGBWGTXABDBEUPXBXDXFXAGFB
          DEXAGFUCZXPYPXAUVGNZGEDCEXAXJUVGYFUEUVHUURUUSUVHDGEUVHFGUCDFEUQZUUTUVHGFXAUVGUIU
          JAUVIWTUVGAUVIFDFEUPZADEFPUVIUVJNKDEFURUSZVLUGFGDEWHVBVMUVCULAUVDWTUVGUVEUGGEEMU
          VHGEUFTVOVFZAGFBMZWTLUEAUVAWTAGDGCGEJYDWIUEAUVJWTAUVIUVJUVKUTZUEWJVHXGGUBBCOXGFU
          BGXEXFUIZXAUVGUDXBXDXFUVLVHZVGXGGFGUBBUVPGFGMXGGFVITXGFGUBMGFUBMXGFGUBXGFGUBUQZG
          FGUBUPZXGXFUVQUVRNUVOFUBGURUSVLVMFGUBVNULAUVMWTXBXDXFLWKVOXCGCGOUPXDXFXCGCGDGOAG
          CGDUPWTXBAGDGCJVDUGXCDGOUQZGDGOUPZXCXBUVSUVTNYKDOGURUSZUTWIUGXGUBCFEUBOXGFEUBCXG
          GFEUBCUVOAECGPZWTXBXDXFAXKUWBICEGWLULWKWMVDXGFEFDUBOAFEFDUPWTXBXDXFAFDFEUVNVDWKX
          GGFDUBOUVOXAXBXDXFVRWMWIWIWJXCDCEOUPXDXFXCDCOEXCGDCOEYKAXKWTXBIUGWMWNUGWOBEOWDUL
          ZXEEOUAMZXFXEUAOEMUWDXEBDCGUAOEUUMXAXBXDWPAXKWTXBXDIVHAWTXBXDVRWQUAOEWRULUEZEOEM
          XGEOVITVOXGEOBUAOUVFUWCUWEEOOMXGEOUFTVOVOGEOVKULXCGODMZXDXFXCDGOMUWFXCDGOXCUVSUV
          TUWAVLVMDGOWDULUGVOAUVDWTXBXDXFUVEWKVOUUDUNWSWSWSUO $.
$}

${
    $d x y z w v u t e f h o r $.
    $d y z w v u t a e f h o r $.
    $d y z w v u t b e f h o r $.
    $d y z w v u t e f g h o r $.
    $d ph y z w v u t e f h o $.
    $d y z w v u t c e f h o $.
    $d y z w v u t d e f h o $.
    $d z w v u t e f h m $.
    a3-meet-d.1 $e |- ( ph -> -. Col ( a x b ) ) $.
    a3-meet-d.2 $e |- ( ph -> -. Col ( x b g ) ) $.
    a3-meet-d.3 $e |- ( ph -> -. Col ( a b g ) ) $.
    a3-meet-d.4 $e |- ( ph -> Bet ( a m b ) ) $.
    a3-meet-d.5 $e |- ( ph -> Bet ( x m g ) ) $.
    a3-meet-d.6 $e |- ( ph -> Mid ( a m c ) ) $.
    a3-meet-d.7 $e |- ( ph -> Mid ( x m d ) ) $.
    a3-meet-d.8 $e |- ( ph -> Bet ( m c b ) ) $.
    a3-meet-d.9 $e |- ( ph -> -. c = b ) $.
    a3-meet-d.10 $e |- ( ph -> Bet ( m g d ) ) $.
    $( In a convex quadrilateral a x b g, let m be the intersection of the diagonals, and let c and d be the images of a and x by the reflection in m. If c is strictly between m and b, and g is between m and d, the lines bg and ax meet. This is the only place where Euclid's axiom ax-A10 is used. $)
    a3-meet-d
        $p |- ( ph -> E. r ( Col ( b g r ) /\ Col ( r a x ) ) )
        $=
          ( pointo wffbetw wa wffcol wex betw-sym-d ax-A7 syl2anc vy weq wn a3-extend a1i
          vz ad2antrr simprl vw wffmid mid-outpoint-exists vu vv wffcong simpr df-mid
          sylib simpld simplrr betw-243-d adantr jca ax-predB2 sylc col-intro-1-d mtand
          equcomi nsyl col-321 syl col-id3 col-132 a3-col3-d simprr col-231 a3-midne-d
          simplrl col-213 col-id2 equcomd ax-A10 anass 2exbii vt pointe pointf simprd
          mid-symmetry pointh simplr ad3antrrr a3-mid-betw-d betw-132-d ad7antr ad5antr
          ax-predB3 ax-A6 ad4antr ad9antr ad8antr col-312 a3-mid-col-d wb eq-col-2 mpbid
          eq-col-1 col-id mtbid pm2.21fal inegd pm2.61dan eq-col-3 anbi12d biimprd spimevw
          exlimddv ex exlimdvv mpd )
          AETFUAZGTDUAZUBZDGIUCZICBUCZUBZIUDZTADEHUAFGHUAYITUDAHEDQUEAHGFSUETDFHEGUFUGAYIU
          BZDTUHUAZTUHUIZUJZUBZYMUHYRUHUDYNDTUHUKULYNYRUBZEUMUHUAZTUMHUAZUBZYMUMYSHEDUAZUH
          TDUAUUBUMUDAUUCYIYRQUNYSDTUHYNYOYQUOZUEUMHUHDETUFUGYSUUBUBZTUPHUQZYMUPUUFUPUDUUE
          HTUPURULUUEUUFUBZTUHUSUAZTEUTUAZUSUPUTUAZUBZUBZUTUDUSUDZYMUUGUUHUUIUBUUJUBZUTUDU
          SUDZUUMUUGTUMUPUAZUHUMEUAZUBZTUMUIZUJZUBUUOUUGUURUUTUUGUUPUUQUUGUPUMTUUGTUMUPUUG
          TUMHUPUUGTHUPUAZHTHUPVAZUUGUUFUVAUVBUBUUEUUFVBZTUPHVCVDVEYSYTUUAUUFVFVGUEUEUUEUU
          QUUFUUEEUMUHYSYTUUAUOUEVHVIUUEUUTUUFUUEUUSDGEUCZYNUVDUJZYRUUBYNUVDCDGUCZAUVFUJYI
          LVHYNUVDUBZDHCDGADHUIZUJYIUVDAHDUIZUVHAUVIBDGUCKAUVIUBZBDGUVJUVIBHGUAZBDGUAAUVIV
          BAUVKUVINVHHDBGVJVKVLVMZDHVNVOUNADHCUCZYIUVDACHDUCZUVMACHDMVLZCHDVPVQUNDHDUCUVGD
          HVRULUVGDEDHGADEUIZUJZYIUVDAEDUIUVPRDEVNVOZUNDEDUCZUVGDEVRZULADEHUCZYIUVDAHEDUCU
          WAAHEDQVLHEDVPVQZUNUVGUVDDEGUCYNUVDVBDGEVSVQVTVTVMZUNUUEUUSUBZTUHDGEYSYQUUBUUSYN
          YOYQWAZUNYSTUHDUCZUUBUUSYSDTUHUCUWFYSDTUHUUDVLZDTUHWBVQZUNYSTUHGUCZUUBUUSYSDTTUH
          GYNDTUIZUJYRYNTDUIZUWJYNUWKCBDUCZAUWLUJZYIJVHYNUWKUBZHDCBDAUVIUJYIUWKUVLUNAHDCUC
          ZYIUWKAUVNUWOUVOCHDWBVQUNUWNHFHDBAHFUIUJYIUWKABFHPAHBUIZUWLJAUWPUBZCBDUWQUWPCHDU
          AZCBDUAAUWPVBAUWRUWPMVHHBCDVJVKVLVMWCUNHFHUCUWNHFVRULUWNDHFUCHFDUCUWNDEDHFAUVQYI
          UWKUVRUNUVSUWNUVTULAUWAYIUWKUWBUNUWNEDFUCDEFUCUWNEDFUWNUWKYGEDFUAYNUWKVBAYGYHUWK
          WDTDEFVJVKVLEDFWEVQVTDHFWBVQAHFBUCZYIUWKABHFUCUWSABHFABHFUAZHBHFVAZABFHUQZUWTUXA
          UBPBFHVCVDVEVLBHFWBVQUNVTHDDUCUWNHDWFULVTVMDTVNVOVHDTTUCYSDTWFULUWGYNDTGUCZYRYNG
          TDUCUXCYNGTDAYGYHWAZVLGTDVPVQVHVTZUNUWDETUHUCTUHEUCUWDETUHUWDUMTUIYTETUHUAUWDTUM
          UUEUUSVBWGYSYTUUAUUSWDUMTEUHVJVKVLETUHWBVQVTVMVHVIUSUTUPTUHEUMWHVQUUNUULUSUTUUHU
          UIUUJWIWJVDUUGUULYMUSUTUUGUULYMUUGUULUBZUSWKHUQZYMWKUXGWKUDUXFHUSWKURULUXFUXGUBZ
          UTWLHUQZYMWLUXIWLUDUXHHUTWLURULUXHUXIUBZUPWMWLUAZHWMUSUAZUBZYMWMUXJUUJWLHUTUAZUX
          MWMUDUXFUUJUXGUXIUXFUUIUUJUUGUUHUUKWAZWNUNZUXJUXNHWLHUTVAZUXJWLUTHUQZUXNUXQUBUXJ
          UXIUXRUXHUXIVBZUTWLHWOVQZWLUTHVCVDVEWMUSWLUTUPHUFUGUXJUXMUBZTWPUSUAZWMWPWLUAZUBZ
          YMWPUYAWLTWKUAZUSWMWKUAUYDWPUDUXJUYEUXMUXJWKTWLUXJUSUPUTHWKTWLUXFUXGUXIWQUUGUPTH
          UQZUULUXGUXIUUGUUFUYFUVCTUPHWOVQZWRUXSUXPWSUEVHUYAWKWMUSUYAWKHWMUSUXJUXKUXLWAUXH
          WKHUSUAZUXIUXMUXHUYHHWKHUSVAZUXHWKUSHUQZUYHUYIUBUXHUXGUYJUXFUXGVBUSWKHWOVQWKUSHV
          CVDVEUNWTUEWPWLUSWKTWMUFUGUYAUYDUBZDGWPUCZWPCBUCZUBZYMUYKUYLUYMUYKTUHDGWPYSYQUUB
          UUFUULUXGUXIUXMUYDUWEXAZYSUWFUUBUUFUULUXGUXIUXMUYDUWHXAYSUWIUUBUUFUULUXGUXIUXMUY
          DUXEXAUYKTUSTUHWPUYKTUSUIZYPUYOUYKUYPUBZTUHTUAZYPUYQUSTUIUUHUYRUYQTUSUYKUYPVBWGU
          XFUUHUXGUXIUXMUYDUYPUUGUUHUUKUOZXBUSTTUHXCVKTUHXDVQVMTUSTUCUYKTUSVRULUXFTUSUHUCZ
          UXGUXIUXMUYDUXFTUHUSUCUYTUXFTUHUSUYSVLTUHUSVSVQXEUYKTWPUSUCTUSWPUCUYKTWPUSUYAUYB
          UYCUOVLTWPUSVSVQVTVTUYKUPWLUIZUYMUYKVUAUBZUPCBUCZUYMVUBCUPBUCZVUCVUBCWLBUCZVUDUY
          KVUEVUAUYKEUTFHCWLBAECHUQZYIYRUUBUUFUULUXGUXIUXMUYDACEHUQVUFOCEHWOVQZXFUXJUXIUXM
          UYDUXJUXRUXIUXTWLUTHWOVQUNAFBHUQZYIYRUUBUUFUULUXGUXIUXMUYDAUXBVUHPBFHWOVQZXFUYKT
          EEUTFUYKTEUIZUVDYNUVEYRUUBUUFUULUXGUXIUXMUYDUWCXGUYKVUJUBZGEDUCUVDVUKGEDVUKVUJYH
          GEDUAUYKVUJVBYNYHYRUUBUUFUULUXGUXIUXMUYDVUJUXDXFTEGDVJVKVLGEDXHVQVMTEEUCUYKTEWFU
          LUXFTEUTUCUXGUXIUXMUYDUXFTEUTUXFUUIUUJUXOVEVLXEYNTEFUCZYRUUBUUFUULUXGUXIUXMUYDYN
          ETFUCZVULYNETFAYGYHUOVLZETFWEVQXGVTXIZVHVUBWLUPUIZVUEVUDXJVUBUPWLUYKVUAVBWGZCBWL
          UPXKVQXLCUPBWEVQVUBUPWPUIZVUCUYMXJVUBUPWPUPUAZVURVUBVUPUPWPWLUAZVUSVUQUYKVUTVUAU
          YKUPWMWPWLUYAUYBUYCWAUXJUXKUXLUYDWDWTZVHWLUPUPWPXCVKUPWPXDVQCBUPWPXMVQXLUYKVUAUJ
          ZUBUPWLWPCBUYKVVBVBUYKUPWLWPUCZVVBUYKUPWPWLUCVVCUYKUPWPWLVVAVLUPWPWLVSVQVHUYKUPW
          LCUCVVBUYKCBUPWLCACBUIZUJYIYRUUBUUFUULUXGUXIUXMUYDAVVDAVVDUBZCCDUCZVVFVVECDXNULV
          VEUWLVVFAUWMVVDJVHVVEBCUIUWLVVFXJVVECBAVVDVBWGCDBCXKVQXOXPXQXFZUUGCBUPUCZUULUXGU
          XIUXMUYDUUGVUDVVHUUGETFHCUPBAVUFYIYRUUBUUFVUGXEUUGUYFUUFUYGUPTHWOVQAVUHYIYRUUBUU
          FVUIXEYNVUMYRUUBUUFVUNWRXICUPBVSVQXBZUYKVUECBWLUCVUOCWLBVSVQZCBCUCUYKCBVRULVTVHU
          YKUPWLBUCVVBUYKCBUPWLBVVGVVIVVJCBBUCUYKCBWFULVTVHVTXRVIUYNYLIWPIWPUIZYLUYNVVKYJU
          YLYKUYMDGIWPXSCBIWPXMXTYAYBVQYCYCYCYCYDYEYFYCYCYCYC $.
$}

${
    $d ph y z w $.
    $d x y z r $.
    $d y z w b $.
    $d y z w c $.
    $d y z w m $.
    $d z w g $.
    $d ph y z r $.
    $d x y z w $.
    $d w a $.
    $d a r $.
    $d y z b r $.
    $d y z c r $.
    $d z g r $.
    $d y z m r $.
    l1-a3-diagonal-d.1 $e |- ( ph -> -. Col ( a x b ) ) $.
    l1-a3-diagonal-d.2 $e |- ( ph -> -. Col ( x b g ) ) $.
    l1-a3-diagonal-d.3 $e |- ( ph -> -. Col ( a b g ) ) $.
    l1-a3-diagonal-d.4 $e |- ( ph -> Bet ( a m b ) ) $.
    l1-a3-diagonal-d.5 $e |- ( ph -> Bet ( x m g ) ) $.
    l1-a3-diagonal-d.6 $e |- ( ph -> Miss ( b g a x ) ) $.
    l1-a3-diagonal-d.7 $e |- ( ph -> Miss ( b x a g ) ) $.
    l1-a3-diagonal-d.8 $e |- ( ph -> Mid ( a m c ) ) $.
    l1-a3-diagonal-d.9 $e |- ( ph -> Bet ( m c b ) ) $.
    $( Lemma for a3-diagonal-d: the segment ma is not shorter than mb. Here c is the image of a by the reflection in m. $)
    l1-a3-diagonal-d
        $p |- ( ph -> c = b )
        $=
          ( weq wn wa vy wffmid wfal wex mid-outpoint-exists a1i vz wffbetw pointr wffcol
          ad4antr simpllr simp-4r simpr a3-meet-d wffmiss ad5antr simprl simprr a3-miss1-d
          exlimddv vw col-132 nsyl col-321 betw-sym-d simplr betw-id2 wffcong cong-ref
          df-mid-intro-d mid-symmetry syl ad2antrr a3-mid-betw-d wo adantr equcomd
          ax-predB2 sylc col-intro-1-d mtand df-mid sylib simpld connectivity-between-2-d
          mpjaodan efald )
          AEDQZAWHRZSZBTGUAZUBTWKTUCWJGBTUDUEWJWKSZFUFGUAZUBUFWMUFUCWLGFUFUDUEWLWMSZGFTUGZ
          UBGTFUGZWNWOSZDFUHUIZUHCBUIZSZUBUHWQBCDETFGUHACBDUIZRZWIWKWMWOHUJABDFUIZRWIWKWMW
          OIUJACDFUIZRWIWKWMWOJUJACGDUGZWIWKWMWOKUJABGFUGZWIWKWMWOLUJACEGUAZWIWKWMWOOUJWJW
          KWMWOUKAGEDUGZWIWKWMWOPUJAWIWKWMWOULWNWOUMUNWQWTSBUHCFDADFCBUOWIWKWMWOWTMUPWQWRW
          SUQWQWRWSURUSUTWNWPSZDBVAUIZVACFUIZSZUBVAXIFCDEUFBGVAACFDUIZRWIWKWMWPAXDXMJCFDVB
          VCUJAFDBUIZRWIWKWMWPAXCXNIFDBVDVCUJACDBUIZRWIWKWMWPAXAXOHCDBVBVCUJAXEWIWKWMWPKUJ
          AFGBUGWIWKWMWPABGFLVEUJAXGWIWKWMWPOUJWLWMWPVFZAXHWIWKWMWPPUJAWIWKWMWPULXIGTFGGBU
          FAGGGUAWIWKWMWPAGGGAGGGAGGGAGGGGGGUGAGGVGUEVEVEVEGGGGVHAGGVIUEVJUJWLTBGUAZWMWPWL
          WKXQWJWKUMZBTGVKVLVMXPWNWPUMVNUNXIXLSFVACBDADBCFUOWIWKWMWPXLNUPXIXJXKUQXIXJXKURU
          SUTWLWOWPVOWMWLBGFTWJBGQZRWKWJXSXAAXBWIHVPWJXSSZCBDXTGBQXECBDUGXTBGWJXSUMVQAXEWI
          XSKVMGBCDVRVSVTWAVPAXFWIWKLVMWLBGTUGZGBGTVHZWLWKYAYBSXRBTGWBWCWDWEVPWFUTUTWG $.
$}

${
    $d ph y a2 b2 $.
    $d z a a2 b2 $.
    $d y b a2 b2 $.
    $d y m a2 b2 $.
    $d ph z a2 b2 $.
    $d x y $.
    $d x z $.
    $d y a a2 b2 $.
    $d y g $.
    $d z b a2 b2 $.
    $d z g $.
    $d z m a2 b2 $.
    a3-diagonal-d.1 $e |- ( ph -> -. Col ( a x b ) ) $.
    a3-diagonal-d.2 $e |- ( ph -> -. Col ( a x g ) ) $.
    a3-diagonal-d.3 $e |- ( ph -> -. Col ( x b g ) ) $.
    a3-diagonal-d.4 $e |- ( ph -> -. Col ( a b g ) ) $.
    a3-diagonal-d.5 $e |- ( ph -> Bet ( a m b ) ) $.
    a3-diagonal-d.6 $e |- ( ph -> Bet ( x m g ) ) $.
    a3-diagonal-d.7 $e |- ( ph -> Miss ( b g a x ) ) $.
    a3-diagonal-d.8 $e |- ( ph -> Miss ( b x a g ) ) $.
    $( In a convex quadrilateral a x b g whose opposite sides do not meet, the intersection m of the diagonals is equidistant from a and b. $)
    a3-diagonal-d
        $p |- ( ph -> Cong ( m a m b ) )
        $=
          ( pointa2 wffmid wffcong wex mid-outpoint-exists a1i wa pointb2 wffbetw weq
          wffcol wn ad3antrrr wffmiss simpllr simpr l1-a3-diagonal-d df-mid sylib simprd
          ad2antrr ax-predC4 sylc col-321 nsyl ad4antr col-id2 a3-miss1-d inegd col-id3
          betw-sym-d vy simprr col-231 syl simprl col-312 a3-miss2-d vz simplr betw-id2
          cong-ref df-mid-intro-d mid-symmetry a3-mid-betw-d predM3 cong-sym-d wo equcomd
          adantr ax-predB2 col-intro-1-d col-213 mtand simpld connectivity-between-2-d
          mpjaodan exlimddv )
          ACOFPZFCFDQZOWMORAFCOSTAWMUAZDUBFPZWNUBWPUBRWOFDUBSTWOWPUAZFODUCZWNFDOUCZWQWRUAZ
          ODUDFCFOQZWNWTBCDOEFACBDUEZUFWMWPWRGUGABDEUEUFWMWPWRIUGACDEUEUFWMWPWRJUGACFDUCZW
          MWPWRKUGABFEUCZWMWPWRLUGADECBUHZWMWPWRMUGADBCEUHZWMWPWRNUGAWMWPWRUIWQWRUJUKWOXAW
          PWRWOCFOUCZXAWOWMXGXAUAAWMUJZCOFULUMZUNUOODFCFUPUQWQWSUAZFDFCXJDFCUCZFDFCQZXJDCF
          PZXKXLUAXJUBCUDWPXMXJBDCUBEFADBCUEZUFWMWPWSAXBXNGDBCURUSUGXJBCEUEZXJXOUAZEBCBDAX
          FWMWPWSXONUTDBBUEXPDBVATXJXOUJVBVCXJDCEUEZXJXQUAZEDCBDAXFWMWPWSXQNUTDBDUEXRDBVDT
          XJXQUJVBVCAXKWMWPWSACFDKVEUGAXDWMWPWSLUGXJBVFDECXJCEVFUEZVFDBUEZUAZUAZEVFCBDAXFW
          MWPWSYANUTYBXTDBVFUEXJXSXTVGVFDBVHVIYBXSVFCEUEXJXSXTVJCEVFVKVIVBVLXJEVMDBCXJCBVM
          UEZVMDEUEZUAZUAZBVMCEDAXEWMWPWSYEMUTYFYDDEVMUEXJYCYDVGVMDEVHVIYFYCVMCBUEXJYCYDVJ
          CBVMVKVIVBVLWOWPWSVNZXJFDOFFUBCAFFFPWMWPWSAFFFAFFFAFFFAFFFFFFUCAFFVOTVEVEVEFFFFQ
          AFFVPTVQUGYGWOOCFPZWPWSWOWMYHXHCOFVRVIUOWQWSUJVSUKYGUBCDFVTUQDCFULUMUNWAWOWRWSWB
          WPWOCFODACFUDZUFWMAYICBEUEZHAYIUAZXOYJYKBCEYKFCUDXDBCEUCYKCFAYIUJWCAXDYILWDFCBEW
          EUQWFBCEWGVIWHWDWOXGXAXIWIAXCWMKWDWJWDWKWLWL $.
$}

${
    $d x y w v a d f g $.
    $d x y w u b d f g $.
    $d x y w a d f g m $.
    $d x z a d f g $.
    $d x t a d f g $.
    $d x z b d f g $.
    $d x y w v b d f g $.
    $d x y w u a d f g $.
    $d x t b d f g $.
    $d x y w b d f g m $.
    $( For any two points there is a point equidistant from them. $)
    a3-equidist
        $p |- E. m Cong ( m a m b )
        $=
          ( wffcong wex wtru weq wa simpr cong-ref a1i ax-predC4 sylc eq-cong-1 eq-cong-3
          bitrd biimprd spimevw syl wn pointd wffcol a3-isosceles-d pointf wffmid
          mid-outpoint-exists vx simprl col-132 nsyl simprr a3-isosceles-mid-d adantr
          pointg simplrl col-id2 ad2antrr wb equcomd eq-col-3 mtbid pm2.21fal inegd
          wffbetw df-mid sylib simpld ax-predB3 ax-A6 mtand col-231 col-intro-1-d col-id3
          a3-col3-d a3-midne-d col-321 simplrr simprd cong-trans-d vw ax-A7 syl2anc vy
          ad5antr ad4antr simpllr predM2 cong-sym-d a3-null-d ad3antrrr simplr wffmiss vz
          simp-4r a3-midline-d a3-miss2-d col-213 a3-miss1-d col-id betw-132-d betw-sym-d
          vv col-312 vu vt mid-symmetry a3-diagonal-d exlimddv pm2.61dan mptru )
          CACBDZCEZFABGZXLFXMHZAAABDZXLXNXMAAAADZXOFXMIXPXNAAJKABAAALMXOXKCACAGZXKXOXQXKAA
          CBDXOACBCANAABCAOPQRSFXMTZHZABUAUBZTZBABUADZHZXLUAXSABUAFXRIUCXSYCHZUAUDBUEZXLUD
          YEUDEYDBUAUDUFKYDYEHZAUAUGUEZXLUGYDYGUGEYEYDUGAUABYDXTAUABUBXSYAYBUHZAUABUIUJXSY
          AYBUKZULUMYFYGHZAUDUNUEZXLUNYJUNAUDBYJAUDBUBZAUAUDUBZYFYMTZYGYFYMXTXSYAYBYEUOYFY
          MHZUAUDABUAYFUAUDGZTYMYFYPBUAGZYFYQYFYQHZABBUBZYSYRABUPKYRXTYSYDYAYEYQYHUQYRUABG
          ZXTYSURYRBUAYFYQIUSABUABUTSVAVBVCZYFYPHZUABUUBUABUAVDZYTUUBUDUAGUABUDVDZUUCUUBUA
          UDYFYPIUSYFUUDYPYFUUDBUABUDDZYFYEUUDUUEHYDYEIZUAUDBVEVFZVGZUMUDUAUABVHMUABVISUSV
          JUMYOYMUAUDAUBYFYMIAUAUDVKSYFUAUDBUBZYMYFUABUDUBZUUIYFUABUDUUHVLZUABUDUISUMUAUDU
          AUBYOUAUDVMKVNVJZUMYJYLHZBUDAUAUDYFBUDGTYGYLYFUAUDBUUFUUAVOUQUUMYLBUDAUBYJYLIAUD
          BVPSYFBUDUAUBZYGYLYFUUJUUNUUKUABUDVKSUQBUDUDUBUUMBUDUPKVNVJYFBABUDDZYGYFBABUABUD
          XSYAYBYEVQYFUUDUUEUUGVRVSZUMULYJYKHZBVTAVDZUNVTUAVDZHZXLVTUUQUUDAUNUDVDZUUTVTEYF
          UUDYGYKUUHUQUUQUVAUNAUNUDDZUUQYKUVAUVBHYJYKIAUDUNVEVFVGZVTUAAUDBUNWAWBUUQUUTHZUG
          WCUNVDZVTWCAVDZHZXLWCUVDAUGUAVDZUUSUVGWCEYJUVHYKUUTYJUVHUGAUGUADZYJYGUVHUVIHYFYG
          IAUAUGVEVFVGZUQUUQUURUUSUKWCAUNUAUGVTWAWBUVDUVGHZWCAWCBDZXLUVKUGABUNWCUVKAUGBUBZ
          XTYDYAYEYGYKUUTUVGYHWDUVKUVMHZAUGABUAUUQAUGGZTZUUTUVGUVMUUQUVOAUAGZUUQUVQUUQUVQH
          ZABAUBZUVSUVRABVMKUVRXTUVSYDYAYEYGYKUVQYHWEUVRUAAGXTUVSURUVRAUAUUQUVQIUSABUAAUTS
          VAVBVCUUQUVOHZAUAUVTAAAUAUVTAAUAVDZAAAUADZUVTAUAAUEZUWAUWBHUVTUGAGYGUWCUVTAUGUUQ
          UVOIUSYFYGYKUVOWFUGAAUAWGMAUAAVEVFVRWHWIVJZWJAUGAUBZUVNAUGVMZKUVKUVMIYJAUGUAUBZY
          KUUTUVGUVMYJAUGUAUVJVLZWEVNVJUVKAUGUNUBZYMYFYNYGYKUUTUVGUULWEUVKUWIHZAUNAUAUDUUQ
          AUNGZTZUUTUVGUWIUUQUWKAUDGZUUQUWMUUQUWMHZAUAAUBZUWOUWNAUAVMKUWNYMUWOYFYNYGYKUWMU
          ULWJUWNUDAGYMUWOURUWNAUDUUQUWMIUSAUAUDAUTSVAVBVCUUQUWKHZAUDUWPAAAUDUWPAAUDVDZAAA
          UDDZUWPAUDAUEZUWQUWRHUWPUNAGYKUWSUWPAUNUUQUWKIUSYJYKUWKWKUNAAUDWGMAUDAVEVFVRWHWI
          VJZWJAUNAUBZUWJAUNVMZKUWJAUGAUNUAUUQUVPUUTUVGUWIUWDWJUWEUWJUWFKUVKUWIIYJUWGYKUUT
          UVGUWIUWHWEVNUUQAUNUDUBZUUTUVGUWIUUQAUNUDUVCVLZWJVNVJUVKUGBUNUBZUVKUXEHZUAUGAUNB
          UUQBUNAUAWLZUUTUVGUXEUUQUAWMAUNBUUQBUNWMUBZWMAUAUBZHZHZUXIUUQUXHUXIUKUXKWMUAAUDU
          NBYFYNYGYKUXJUULWJYDYEYGYKUXJWNYDYBYEYGYKUXJYIWEYJYKUXJWKUUQUXHUXIUHWOVBWPZWJUXF
          UXEBUNUGUBUVKUXEIUGBUNVKSYJUGAUAUBZYKUUTUVGUXEYJUWGUXMUWHAUGUAWQSWEWRVCUVKABUNUB
          ZUVKUXNHZUAAAUNBUUQUXGUUTUVGUXNUXLWJUXOUXNBUNAUBUVKUXNIABUNVKSAAUAUBUXOAUAWSKWRV
          CUVKBWCAUVKAWCBUVKBWCAUVKBVTWCAUVDUVEUVFUKUUQUURUUSUVGUOWTXAXAXAUVDUVEUVFUHUVKUG
          XBAUNBUVKBUNXBUBZXBAUGUBZHZHZUAXBAUNBUUQUXGUUTUVGUXRUXLWJUVKUXPUXQUHUXSAUAXBUBXB
          AUAUBUXSAUGAUAXBUUQUVPUUTUVGUXRUWDWJUWEUXSUWFKYJUWGYKUUTUVGUXRUWHWEUXSUXQAUGXBUB
          UVKUXPUXQUKXBAUGVKSVNAUAXBXCSWRWPUVKUNXDAUGBUVKBUGXDUBZXDAUNUBZHZHZUDXDAUGBUUQBU
          GAUDWLUUTUVGUYBUUQUDXEAUGBUUQBUGXEUBZXEAUDUBZHZHZUYEUUQUYDUYEUKUYGXEUDAUAUGBUYGA
          UDUAUBZYMYFYNYGYKUYFUULWJUYGUYHHUYHYMUYGUYHIAUDUAUISVJYFUDUABUEZYGYKUYFYFYEUYIUU
          FUAUDBXFSWJYFUUOYGYKUYFUUPWJYFYGYKUYFWFUUQUYDUYEUHWOVBWPWJUVKUXTUYAUHUYCAUDXDUBX
          DAUDUBUYCAUNAUDXDUUQUWLUUTUVGUYBUWTWJUXAUYCUXBKUUQUXCUUTUVGUYBUXDWJUYCUYAAUNXDUB
          UVKUXTUYAUKXDAUNVKSVNAUDXDXCSWRWPXGUVLXKCWCCWCGZXKUVLUYJXKWCACBDUVLACBCWCNWCABCW
          COPQRSXHXHXHXHXHXHXIXJ $.
$}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Axiom 3
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

${
    $d ph m $.
    $d a m $.
    $d b m $.
    $d c m $.
    A3-d.1 $e |- ( ph -> Cong ( a b c c ) ) $.
    $( Deductive form of A3, and the main theorem of this chapter: A3 follows from ax-A1, ax-A2, ax-A4, ax-A5, ax-A6, ax-A7, ax-A8, ax-A9 and ax-A10. Continuity is not needed. $)
    A3-d
        $p |- ( ph -> a = b )
        $=
          ( pointm wffcong weq wex a3-equidist a1i wa simpr a3-kindeq-d adantr a3-nullk-d
          exlimddv )
          AFBFDGZBCHFRFIABDFJKARLZBCDSBDFARMNABCDDGREOPQ $.
$}

${
    $( Axiom 3 of [SST] as a theorem: Identity of Congruence. A segment congruent to a null segment is null. ( Proved by Claude Opus 5.6 ) $)
    A3
        $p |- ( Cong ( a b c c ) -> a = b )
        $= ( wffcong id A3-d ) ABCCDZABCGEF $.
$}
