$(
###############################################################################
  ELEMENTARY GEOMETRY
###############################################################################
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Misc. Logic
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Additional logical theorems to streamline proofs. $)

${
    $( Rearrangement of conjuncts. Used in cong-seg-divL1. $)
    2an13
        $p |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) -> ( ph /\ ch ) )
        $= ( wa an3 ancom2s ) ABEDCACEABDCFG $.
$}

${
    pm1.5syl.1 $e |- ( ph -> ( ps \/ ( ch \/ th ) ) ) $.
    $( Saves steps in Col perm $)
    pm1.5syl
        $p |- ( ph -> ( ch \/ ( ps \/ th ) ) )
        $= ( wo pm1.5 syl ) ABCDFFCBDFFEBCDGH $.
$}

${
    pm2.3syl.1 $e |- ( ph -> ( ps \/ ( ch \/ th ) ) ) $.
    $( Rearrangement of disjuncts in the consequent $)
    pm2.3syl
        $p |- ( ph -> ( ps \/ ( th \/ ch ) ) )
        $= ( wo pm2.3 syl ) ABCDFFBDCFFEBCDGH $.
$}

${
    disimp2intro.1 $e |- ( ( ph /\ ps ) -> th ) $.
    disimp2intro.2 $e |- ( ( ch /\ ps ) -> ta ) $.
    disimp2intro
        $p |- ( ( ( ph \/ ch ) /\ ps ) -> ( th \/ ta ) )
        $= ( wo wa orcd olcd jaoian ) ABDEHCABIDEFJCBIEDGKL $.
$}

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

$( The axioms listed will follow SST exactly, with the dimensional axioms being omitted to allow for dimensionless geometry. $)

${
    $( Axiom 1: Pseudo-reflexivity of Congruence. A segment is congruent to its reversal. $)
    ax-A1 $a |- Cong ( a b b a ) $.
$}

${
    $( Axiom 2: Transitivity of Congruence. This axiom differs from normal transitivity in that ` a ` ` b ` appear on the left side of both conjuncts. $)
    ax-A2 $a |- ( ( Cong ( a b p q ) /\ Cong ( a b r s ) ) -> Cong ( p q r s ) ) $.
$}

${
    $( Axiom 3: Identity of Congruence. A segment congruent to a null segment is null. $)
    ax-A3 $a |- ( Cong ( a b c c ) -> a = b ) $.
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
  Dimensions
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)


$( In order to analyze a dimensionless geometry, references to dimensions will be definitions instead of axioms, and used as a hypothesis.  $)

$( Declare Upper dimension symbols $)
$c U0 U1 U2 $.

$( Extend wff notation to include Upper dimension 0. $)
wffU0 $a wff U0 $.

$( Extend wff notation to include Upper dimension 1. $)
wffU1 $a wff U1 $.

$( Extend wff notation to include Upper dimension 2. $)
wffU2 $a wff U2 $.

${
    $d a b $.
    df-U0 $a |- ( U0 <-> A. a A. b a = b ) $.
$}

${
    $d a b c $.
    df-U1 $a |- ( U1 <-> A. a A. b A. c ( ( Bet ( a b c ) \/ Bet ( b c a ) ) \/ Bet ( c a b ) ) ) $.
$}

${
    $d a b c p q $.
    df-U2 $a |- ( U2 <-> A. a A. b A. c A. p A. q ( ( ( ( Cong ( a p a q ) /\ Cong ( b p b q ) ) /\ Cong ( c p c q ) ) /\ -. p = q ) -> ( ( Bet ( a b c ) \/ Bet ( b c a ) ) \/ Bet ( c a b ) ) ) ) $.
$}

$( Declare Lower dimension symbols $)
$c L1 L2 $.

$( Extend wff notation to include Lower dimension 1. $)
wffL1 $a wff L1 $.

$( Extend wff notation to include Lower dimension 2. $)
wffL2 $a wff L2 $.

${
    $d a b $.
    df-L1 $a |- ( L1 <-> E. a E. b -. a = b ) $.
$}

${
    $d a b c $.
    df-L2 $a |- ( L2 <-> E. a E. b E. c ( ( -. Bet ( a b c ) /\ -. Bet ( b c a ) ) /\ -. Bet ( c a b ) ) ) $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Dimension properties
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

${
    $d a b $.
    $( Lemma for U0imp, where ` a ` and ` b ` are distinct variables. $)
    l1-U0imp
        $p |- ( U0 -> a = b )
        $= ( wffU0 weq wal df-U0 biimpi 19.21bbi ) CZABDZABIJBEAEABFGH $.
$}

${
    $d a c $.
    $d b c $.
    $( In zero dimensions, any two points are equal. ( Proved by Claude Opus 5.6 ) $)
    U0imp
        $p |- ( U0 -> a = b )
        $= ( pointc wffU0 weq l1-U0imp ax-7 sylc ) DCAECBEABECAFCBFCABGH $.
$}

${
    $d a b $.
    $( Our space is either 0D, or at least 1D. Useful for many proofs. $)
    U0orL1
        $p |- ( U0 \/ L1 )
        $= ( wffU0 wffL1 wn pointa pointb weq wex wal df-U0 exnal biimpri sylnbi eximi syl df-L1 sylibr orri ) AZBZRCZDEFZCEGZDGZSTUAEHZCZDGZUCRUDDHZUFDEIUFUGCUD DJKLUEUBDUBUEUAEJKMNDEOPQ $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Properties of Congruence
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Basic properties of the congruence relation: reflexivity, symmetry, transitivity, permutations, and null segments. $)

${
    $( The Congruence relation is Reflexive. Theorem 2.1 of [SST]. $)
    cong-ref
        $p |- Cong ( a b a b )
        $= ( wffcong ax-A1 ax-A2 mp2an ) BAABCZGABABCBADZHBAABABEF $.
$}

${
    cong-sym-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-sym-d
        $p |- ( ph -> Cong ( c d a b ) )
        $= ( wffcong wa cong-ref a1i jca ax-A2 syl ) ABCDEGZBCBCGZHDEBCGANOFOABCIJKBCDEBCLM $.
$}

${
    $( The Congruence relation is Symmetric. Theorem 2.2 of [SST]. $)
    cong-sym
        $p |- ( Cong ( a b c d ) -> Cong ( c d a b ) )
        $= ( wffcong id cong-sym-d ) ABCDEZABCDHFG $.
$}

${
    cong-trans-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-trans-d.2 $e |- ( ph -> Cong ( c d e f ) ) $.
    cong-trans-d
        $p |- ( ph -> Cong ( a b e f ) )
        $= ( wffcong wa cong-sym-d jca ax-A2 syl ) ADEBCJZDEFGJZKBCFGJAPQABCDEHLIMDEBCFGNO $.
$}

${
    $( The Congruence relation is Transitive. Theorem 2.3 of [SST]. $)
    cong-trans
        $p |- ( ( Cong ( a b c d ) /\ Cong ( c d e f ) ) -> Cong ( a b e f ) )
        $= ( wffcong wa simpl simpr cong-trans-d ) ABCDGZCDEFGZHABCDEFLMILMJK $.
$}

${
    cong-lhs-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-lhs-d
        $p |- ( ph -> Cong ( b a c d ) )
        $= ( wffcong ax-A1 a1i cong-trans-d ) ACBBCDECBBCGACBHIFJ $.
$}

${
    $( The Left-Hand-Side of the Congruence relation is commutative. Theorem 2.4 of [SST]. $)
    cong-lhs
        $p |- ( Cong ( a b c d ) -> Cong ( b a c d ) )
        $= 
      ( wffcong id cong-lhs-d ) ABCDEZABCDHFG $.
$}

${
    cong-rhs-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-rhs-d
        $p |- ( ph -> Cong ( a b d c ) )
        $= 
      ( wffcong ax-A1 a1i cong-trans-d ) ABCDEEDFDEEDGADEHIJ $.
$}

${
    $( The Right-Hand-Side of the Congruence relation is commutative. Theorem 2.5 of [SST]. $)
    cong-rhs
        $p |- ( Cong ( a b c d ) -> Cong ( a b d c ) )
        $= 
      ( wffcong id cong-rhs-d )
      ABCDEZABCDHFG $.
$}

${
    cong-2143-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-2143-d
        $p |- ( ph -> Cong ( b a d c ) )
        $= 
      ( cong-lhs-d cong-rhs-d )
      ACBDEABCDEFGH $.
$}

${
    $( A permutation of the Congruence relation. $)
    cong-2143
        $p |- ( Cong ( a b c d ) -> Cong ( b a d c ) )
        $= 
      ( wffcong id cong-2143-d )
      ABCDEZABCDHFG $.
$}

${
    cong-3421-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-3421-d
        $p |- ( ph -> Cong ( c d b a ) )
        $= 
      ( cong-sym-d cong-rhs-d )
      ADEBCABCDEFGH $.
$}

${
    $( A permutation of the Congruence relation. $)
    cong-3421
        $p |- ( Cong ( a b c d ) -> Cong ( c d b a ) )
        $= 
      ( wffcong id cong-3421-d )
      ABCDEZABCDHFG $.
$}

${
    cong-4312-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-4312-d
        $p |- ( ph -> Cong ( d c a b ) )
        $= 
      ( cong-sym-d cong-lhs-d )
      ADEBCABCDEFGH $.
$}

${
    $( A permutation of the Congruence relation. $)
    cong-4312
        $p |- ( Cong ( a b c d ) -> Cong ( d c a b ) )
        $= 
      ( wffcong id cong-4312-d )
      ABCDEZABCDHFG $.
$}

${
    cong-4321-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-4321-d
        $p |- ( ph -> Cong ( d c b a ) )
        $= 
      ( cong-sym-d cong-2143-d )
      ADEBCABCDEFGH $.
$}

${
    $( A permutation of the Congruence relation. $)
    cong-4321
        $p |- ( Cong ( a b c d ) -> Cong ( d c b a ) )
        $= 
      ( wffcong id cong-4321-d )
      ABCDEZABCDHFG $.
$}

${
    $d a x $.
    $d b x $.
    $( All null-segments are Congruent to each other. Theorem 2.6 of [SST]. $)
    cong-nullseg
        $p |- Cong ( a a b b )
        $= ( vx wffcong weq wi ax-A3 equcomi ax-predC2 3syl pm2.43i wffbetw wa wex ax-A4 exsimpr ax-mp exlimiiv ) ACBBDZAABBDZCSTSACECAESTFACBGACHCAABBIJKBACLZSMCNS CNCABBBOUASCPQR $.
$}

${
    $( In zero dimensions, all congruence holds $)
    U0impcong
        $p |- ( U0 -> Cong ( a b c d ) )
        $= ( wffU0 weq wffcong U0imp cong-nullseg ax-predC2 mpisyl ax-predC4 sylc ) EZCDFABCCGZABCDGCDHNABFAACCGOABHACIABACCJKCDABCLM $.
$}

${
    cong-diff-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-diff-d.2 $e |- ( ph -> -. a = b ) $.
    $( Deductive form of cong-diff. $)
    cong-diff-d
        $p |- ( ph -> -. c = d )
        $= 
      ( cv wceq wa wffcong simpr equcomd adantr ax-predC4 sylc ax-A3 syl ex
      mtod )
      ADHZEHZIZBHCHIZGAUCUDAUCJZBCDDKZUDUEUBUAIBCDEKZUFUEDEAUCLMAUGUCFNEDBCD
      OPBCDQRST $.
$}

${
    cong-diff
        $p |- ( Cong ( a b c d ) -> ( -. a = b -> -. c = d ) )
        $= 
      ( wffcong cv wceq wn wa simpl simpr cong-diff-d ex )
      ABCDEZAFBFGHZCFDFGHNOIABCDNOJNOKLM $.
$}

${
    cong-diff2-d.1 $e |- ( ph -> Cong ( a b c d ) ) $.
    cong-diff2-d.2 $e |- ( ph -> -. c = d ) $.
    $( Deductive form of cong-diff2. $)
    cong-diff2-d
        $p |- ( ph -> -. a = b )
        $= 
      ( cong-sym-d cong-diff-d )
      ADEBCABCDEFHGI $.
$}

${
    cong-diff2
        $p |- ( Cong ( a b c d ) -> ( -. c = d -> -. a = b ) )
        $= 
      ( wffcong cv wceq wn wa simpl simpr cong-diff2-d ex )
      ABCDEZCFDFGHZAFBFGHNOIABCDNOJNOKLM $.
$}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Outer five-segment configuration
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Definition of the outer five-segment configuration, and its use in segment addition and uniqueness of segment construction. $)

$( Declare OFSC symbol $)
$c OFSC $.

$( Extend wff notation to include outer five-segment configuration $)
wffofsc $a wff OFSC ( a b c d e f g h ) $.

df-ofsc $a |- ( OFSC ( a b c d e f g h ) <-> ( ( ( ( ( Bet ( a b c ) /\ Bet ( e f g ) ) /\ Cong ( a b e f )  ) /\ Cong ( b c f g ) ) /\ Cong ( a d e h ) ) /\ Cong ( b d f h ) ) ) $.

${
    ofsc-intro-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    ofsc-intro-d.2 $e |- ( ph -> Bet ( e f g ) ) $.
    ofsc-intro-d.3 $e |- ( ph -> Cong ( a b e f ) ) $.
    ofsc-intro-d.4 $e |- ( ph -> Cong ( b c f g ) ) $.
    ofsc-intro-d.5 $e |- ( ph -> Cong ( a d e h ) ) $.
    ofsc-intro-d.6 $e |- ( ph -> Cong ( b d f h ) ) $.
    $( Deductive form of ofsc-intro. $)
    ofsc-intro-d
        $p |- ( ph -> OFSC ( a b c d e f g h ) )
        $= ( wffbetw wa wffcong wffofsc jca df-ofsc sylibr ) ABCDPZFGHPZQZBCFGRZQZCDGHRZQZBEFIRZQZCEGIRZQBCDEFG HISAUKULAUIUJAUGUHAUEUFAUCUDJKTLTMTNTOTBCDEFGHIUAU B $.
$}

${
    $( Introduces OFSC from its definition. $)
    ofsc-intro
        $p |- ( ( ( ( ( ( Bet ( a b c ) /\ Bet ( e f g ) ) /\ Cong ( a b e f ) ) /\ Cong ( b c f g ) ) /\ Cong ( a d e h ) ) /\ Cong ( b d f h ) ) -> OFSC ( a b c d e f g h ) )
        $= 
      ( wffbetw wa wffcong simp-5l simp-5r simp-4r simpllr simplr simpr
      ofsc-intro-d )
      ABCIZEFGIZJZABEFKZJZBCFGKZJZADEHKZJZBDFHKZJABCDEFGHSTUBUDUFUHLSTUBUDUF
      UHMUAUBUDUFUHNUCUDUFUHOUEUFUHPUGUHQR $.
$}

${
    ofsc-outro-d.1 $e |- ( ph -> OFSC ( a b c d e f g h ) ) $.
    $( Deductive form of ofsc-outro. $)
    ofsc-outro-d
        $p |- ( ph -> ( ( ( ( ( Bet ( a b c ) /\ Bet ( e f g ) ) /\ Cong ( a b e f ) ) /\ Cong ( b c f g ) ) /\ Cong ( a d e h ) ) /\ Cong ( b d f h ) ) )
        $= 
      ( wffofsc wffbetw wa wffcong df-ofsc sylib )
      ABCDEFGHIKBCDLFGHLMBCFGNMCDGHNMBEFINMCEGINMJBCDEFGHIOP $.
$}

${
    $( Exchanges OFSC with its definition. $)
    ofsc-outro
        $p |- ( OFSC ( a b c d e f g h ) -> ( ( ( ( ( Bet ( a b c ) /\ Bet ( e f g ) ) /\ Cong ( a b e f ) ) /\ Cong ( b c f g ) ) /\ Cong ( a d e h ) ) /\ Cong ( b d f h ) ) )
        $= 
      ( wffofsc id ofsc-outro-d )
      ABCDEFGHIZABCDEFGHLJK $.
$}

${
    segment-addition-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    segment-addition-d.2 $e |- ( ph -> Bet ( e f g ) ) $.
    segment-addition-d.3 $e |- ( ph -> Cong ( a b e f ) ) $.
    segment-addition-d.4 $e |- ( ph -> Cong ( b c f g ) ) $.
    $( Deductive form of segment-addition. $)
    segment-addition-d
        $p |- ( ph -> Cong ( a c e g ) )
        $= 
      ( cv wceq wffcong wa simpr equcomd adantr ax-predC2 sylc cong-sym-d
      ax-A3 syl ax-predC3 ax-predC1 wn wffbetw jca cong-nullseg a1i
      cong-2143-d ax-A5 pm2.61dan )
      ABLZCLZMZBDEGNZAUPOZUOUNMZCDEGNZUQURBCAUPPQZURFLZELZMCDFGNZUTUREFUREFB
      BNVCVBMURBBEFURUSBCEFNZBBEFNVAAVEUPJRCBBEFSTUAEFBUBUCQAVDUPKRFECDGUDTC
      BDEGUETAUPUFZOZDBGEVGBCDUGZEFGUGZOZVEOZVDOZBBEENZOZCBFENZOZVFODBGENVGV
      PVFVGVNVOVGVLVMVGVKVDVGVJVEVGVHVIAVHVFHRAVIVFIRUHAVEVFJRZUHAVDVFKRUHVM
      VGBEUIUJUHVGBCEFVQUKUHAVFPUHBCDBEFGEULUCUKUM $.
$}

${
    $( Segment Addition. Theorem 2.11 of [SST]. $)
    segment-addition
        $p |- ( ( ( ( Bet ( a b c ) /\ Bet ( e f g ) ) /\ Cong ( a b e f ) ) /\ Cong ( b c f g ) ) -> Cong ( a c e g ) )
        $= 
      ( wffbetw wa wffcong simplll simpllr simplr simpr segment-addition-d )
      ABCGZDEFGZHZABDEIZHZBCEFIZHABCDEFOPRTJOPRTKQRTLSTMN $.
$}

${
    unique-segcond.1 $e |- ( ph -> -. q = a ) $.
    unique-segcond.2 $e |- ( ph -> Bet ( q a x ) ) $.
    unique-segcond.3 $e |- ( ph -> Cong ( a x b c ) ) $.
    unique-segcond.4 $e |- ( ph -> Bet ( q a z ) ) $.
    unique-segcond.5 $e |- ( ph -> Cong ( a z b c ) ) $.
    $( Deductive form of unique-segcon. $)
    unique-segcond
        $p |- ( ph -> x = z )
        $= 
      ( wffcong cv wceq wffbetw wa wn jca cong-ref a1i cong-sym-d
      cong-trans-d segment-addition-d ax-A5 syl ax-A3 )
      ABCBBMBNCNOABBBCAGDBPZUHQZGDGDMZQZDBDBMZQZGBGCMZQZDBDCMZQZGNDNORZQBBBC
      MAUQURAUOUPAUMUNAUKULAUIUJAUHUHIISUJAGDTUAZSULADBTUASAGDBGDCIKUSADBEFD
      CJADCEFLUBUCZUDSUTSHSGDBBGDBCUEUFUBBCBUGUF $.
$}

${
    $( If two points satisfy the segment construction axiom, they are the same point. Theorem 2.12 of [SST]. $)
    unique-segcon
        $p |- ( -. q = a -> ( ( ( Bet ( q a x ) /\ Cong ( a x b c ) ) /\ ( Bet ( q a z ) /\ Cong ( a z b c ) ) ) -> x = z ) )
        $= 
      ( cv wceq wn wffbetw wffcong wa simpl simprll simprlr simprrl simprrr
      unique-segcond ex )
      FGCGHIZFCAJZCADEKZLZFCBJZCBDEKZLZLZAGBGHTUGLABCDEFTUGMTUAUBUFNTUAUBUFO
      TUCUDUEPTUCUDUEQRS $.
$}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Infrastructure
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Restatements of axioms and other utility theorems. $)

${
    A3-sym-d.1 $e |- ( ph -> Cong ( c c a b ) ) $.
    A3-sym-d
        $p |- ( ph -> a = b )
        $= 
      ( wffcong cv wceq cong-sym-d ax-A3 syl )
      ABCDDFBGCGHADDBCEIBCDJK $.
$}

${
    $( Symmetric version of Axiom 3. $)
    A3-sym
        $p |- ( Cong ( c c a b ) -> a = b )
        $= ( wffcong id A3-sym-d ) CCABDZABCGEF $.
$}

${
    ax-A5-alt-d.1 $e |- ( ph -> OFSC ( a b c d e f g h ) ) $.
    ax-A5-alt-d.2 $e |- ( ph -> -. a = b ) $.
    $( Deductive form of ax-A5-alt. $)
    ax-A5-alt-d
        $p |- ( ph -> Cong ( c d g h ) )
        $= 
      ( wffbetw wa wffcong cv wceq wn ofsc-outro-d jca ax-A5 syl )
      ABCDLFGHLMBCFGNMCDGHNMBEFINMCEGINMZBOCOPQZMDEHINAUBUCABCDEFGHIJRKSBCDE
      FGHITUA $.
$}

${
    $( Alternative form of Five-Segment-Configuration-Axiom (ax-A5) using OFSC. $)
    ax-A5-alt
        $p |- ( ( OFSC ( a b c d e f g h ) /\ -. a = b ) -> Cong ( c d g h ) )
        $= 
      ( wffofsc cv wceq wn wa simpl simpr ax-A5-alt-d )
      ABCDEFGHIZAJBJKLZMABCDEFGHQRNQROP $.
$}

${
    ax-a2-sym-d.1 $e |- ( ph -> Cong ( p q a b ) ) $.
    ax-a2-sym-d.2 $e |- ( ph -> Cong ( r s a b ) ) $.
    $( Deductive form of ax-a2-sym. $)
    ax-a2-sym-d
        $p |- ( ph -> Cong ( p q r s ) )
        $= 
      ( cong-sym-d cong-trans-d )
      ADEBCFGHAFGBCIJK $.
$}

${
    ax-a2-sym
        $p |- ( ( Cong ( p q a b ) /\ Cong ( r s a b ) ) -> Cong ( p q r s ) )
        $= 
      ( wffcong wa simpl simpr ax-a2-sym-d )
      CDABGZEFABGZHABCDEFLMILMJK $.
$}

${
    cong-equal-inference-d.1 $e |- ( ph -> x = y ) $.
    $( Deductive form of cong-equal-inference. $)
    cong-equal-inference-d
        $p |- ( ph -> Cong ( a x a y ) )
        $= 
      ( cv wceq wffcong cong-ref a1i ax-predC4 sylc )
      ABFCFGDBDBHZDBDCHEMADBIJBCDBDKL $.
$}

${
    cong-equal-inference
        $p |- ( x = y -> Cong ( a x a y ) )
        $= 
      ( cv wceq id cong-equal-inference-d )
      ADBDEZABCHFG $.
$}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Betweenness properties
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)


${
    $d a x $.
    $d b x $.
    betw-id
        $p |- Bet ( a b b )
        $= ( vx wffbetw wffcong wa weq wi ax-A3 adantl ax-predB3 equcoms syl adantrd pm2.43i ax-A4 exlimiiv ) ABCDZBCBBEZFZABBDZCTUATRUASTBCGZRUAHZSUBRBCBIJUCCB CBABKLMNOCBBBAPQ $.
$}

${
    $( In zero dimensions, all betweenness holds $)
    U0impbetw
        $p |- ( U0 -> Bet ( a b c ) )
        $= ( wffU0 weq wffbetw U0imp betw-id ax-predB3 mpisyl ) DBCEABBFABCFBCGABHBCABIJ $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    betw-sym
        $p |- ( Bet ( a b c ) -> Bet ( c b a ) )
        $= ( wffbetw betw-id wa vx wex ax-A7 weq wi ax-A6 adantr equcomi ax-predB2 adantld 3syl pm2.43i exlimiv syl mpan2 ) ABCDZBCCDZCBADZBCEUBUCFBGBDZCGADZFZGHUDGABCBCIUGUD GUGUDUGBGJZGBJZUGUDKUEUHUFBGLMBGNUIUFUDUEGBCAOPQRS TUA $.
$}

${
    betw-sym-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-sym-d
        $p |- ( ph -> Bet ( c b a ) )
        $= ( wffbetw betw-sym syl ) ABCDFDCBFEBCDGH $.
$}

betw-id2
    $p |- Bet ( a a b )
    $= ( wffbetw betw-id betw-sym ax-mp ) BAACAABCBADBAAEF $.

${
    $d a x $.
    $d b x $.
    betw-swap
        $p |- ( ( Bet ( a b c ) /\ Bet ( b a c ) ) -> a = b )
        $= ( wffbetw wa vx wex weq ax-A7 ax-A6 anim12i equtr2 syl exlimiv equcomd ) ABCDBACDEZBAPBFBDZAFADZEZFGBAHZFABCBAISTFSBFHZAFHZ ETQUARUBBFJAFJKBAFLMNMO $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    betw-134
        $p |- ( ( Bet ( a b d ) /\ Bet ( b c d ) ) -> Bet ( a b c ) )
        $= ( wffbetw wa vx wex ax-A7 weq wi ax-A6 adantr equcomi ax-predB2 adantld 3syl pm2.43i exlimiv betw-sym ) ABDEBCDEFBGBEZCGAEZFZGHCBAEZABCEGABDBCIUCUDGUCUDUC BGJZGBJZUCUDKUAUEUBBGLMBGNUFUBUDUAGBCAOPQRSCBATQ $.
$}

${
    betw-134.1 $e |- ( ph -> Bet ( a b d ) ) $.
    betw-134.2 $e |- ( ph -> Bet ( b c d ) ) $.
    betw-134-d
        $p |- ( ph -> Bet ( a b c ) )
        $= ( wffbetw betw-134 syl2anc ) ABCEHCDEHBCDHFGBCDEIJ $.
$}

betw-241
    $p |- ( ( Bet ( a b c ) /\ Bet ( a c d ) ) -> Bet ( b c d ) )
    $= ( wffbetw wa betw-sym anim12ci betw-134 3syl ) ABCEZACDEZFDCAEZCBAEZFDCBEBCDEKNLMABCGACDGHDCBAIDC BGJ $.

${
    betw-241-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-241-d.2 $e |- ( ph -> Bet ( a c d ) ) $.
    betw-241-d
        $p |- ( ph -> Bet ( b c d ) )
        $= ( wffbetw betw-241 syl2anc ) ABCDHBDEHCDEHFGBCDEIJ $.
$}

betw-241-sym
    $p |- ( ( Bet ( a b c ) /\ Bet ( a c d ) ) -> Bet ( d c b ) )
    $= ( wffbetw wa betw-241 betw-sym syl ) ABCEACDEFBCDEDCBEABCDGBCDHI $.

${
    betw-241-sym-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-241-sym-d.2 $e |- ( ph -> Bet ( a c d ) ) $.
    betw-241-sym-d
        $p |- ( ph -> Bet ( d c b ) )
        $= ( wffbetw betw-241-sym syl2anc ) ABCDHBDEHEDCHFGBCDEIJ $.
$}

${
    $d ph x $.
    $d a x $.
    $d c x $.
    $d d x $.
    betw-142-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-142-d.2 $e |- ( ph -> Bet ( b c d ) ) $.
    betw-142-d.3 $e |- ( ph -> -. b = c ) $.
    betw-142-d
        $p |- ( ph -> Bet ( a c d ) )
        $= ( vx wffbetw wffcong wa wex ax-A4 a1i weq wi betw-241 ex anim1d syl cong-ref jctir jctird wn unique-segcon syld ax-predB3 adantrd syl6 pm2.43d exlimdv mpd ) ABDIJZDIDEKZLZIMZBDEJZUQAIDDEBNOAUPURIAUPURAUPIEPZ UPURQAUPCDIJZUOLZCDEJZDEDEKZLZLZUSAUPVAVDABCDJZUPV AQFVFUNUTUOVFUNUTBCDIRSTUAAVBVCGDEUBUCUDACDPUEVEUS QHIEDDECUFUAUGUSUNURUOIEBDUHUIUJUKULUM $.
$}

${
    $( Theorem 3.7(1) of [SST]. $)
    betw-142
        $p |- ( ( ( Bet ( a b c ) /\ Bet ( b c d ) ) /\ -. b = c ) -> Bet ( a c d ) )
        $= ( wffbetw wa weq wn simpll simplr simpr betw-142-d ) ABCEZBCDEZFZBCGHZFABCDMNPIMNPJOPKL $.
$}

${
    $( Theorem 3.5(2) of [SST] $)
    betw-132
        $p |- ( ( Bet ( a b d ) /\ Bet ( b c d ) ) -> Bet ( a c d ) )
        $= ( weq wffbetw wa wi ax-predB2 adantrd wn betw-134 anim1i anabss3 betw-142 sylan expcom pm2.61i ) BCEZABDFZBCDFZGZACDFZHSTUCUABCADIJUBSKZUCUBABCFZUA GZUDUCTUAUFUBUEUAABCDLMNABCDOPQR $.
$}

${
    betw-132-d.1 $e |- ( ph -> Bet ( b c d ) ) $.
    betw-132-d.2 $e |- ( ph -> Bet ( a b d ) ) $.
    betw-132-d
        $p |- ( ph -> Bet ( a c d ) )
        $= ( wffbetw betw-132 syl2anc ) ABCEHCDEHBDEHGFBCDEIJ $.
$}

${
    $( Theorem 3.6(2) of [SST] $)
    betw-243
        $p |- ( ( Bet ( a b c ) /\ Bet ( a c d ) ) -> Bet ( a b d ) )
        $= ( wffbetw wa betw-sym anim12ci betw-132 3syl ) ABCEZACDEZFDCAEZCBAEZFDBAEABDEKNLMABCGACDGHDCBAIDB AGJ $.
$}

${
    betw-243-d.1 $e |- ( ph -> Bet ( a c d ) ) $.
    betw-243-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-243-d
        $p |- ( ph -> Bet ( a b d ) )
        $= ( wffbetw betw-243 syl2anc ) ABCDHBDEHBCEHGFBCDEIJ $.
$}

${
    $( Theorem 3.7(2) of [SST] $)
    betw-143
        $p |- ( ( ( Bet ( a b c ) /\ Bet ( b c d ) ) /\ -. b = c ) -> Bet ( a b d ) )
        $= ( wffbetw wa weq wn betw-sym anim12ci equcomi con3i anim12i betw-142 3syl ) ABCEZBCDEZFZBCGZHZFDCBEZCBAEZFZCBGZHZFDBAEABDERUCT UEPUBQUAABCIBCDIJUDSCBKLMDCBANDBAIO $.
$}

${
    betw-143-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-143-d.2 $e |- ( ph -> Bet ( b c d ) ) $.
    betw-143-d.3 $e |- ( ph -> -. b = c ) $.
    betw-143-d
        $p |- ( ph -> Bet ( a b d ) )
        $= ( wffbetw weq wn betw-143 syl21anc ) ABCDICDEICDJKBCEIFGHBCDELM $.
$}

betw-equality
    $p |- ( ( Bet ( a b c ) /\ Bet ( a c b ) ) -> b = c )
    $= ( wffbetw wa weq betw-241 ax-A6 syl ) ABCDACBDEBCBDBCFABCBGBCHI $.

${
    betw-inequality.1 $e |- ( ph -> -. a = b ) $.
    betw-inequality.2 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-inequality
        $p |- ( ph -> -. a = c )
        $= ( weq wffbetw ax-predB1 ax-A6 syl6 equtr syld mpan9 mtand ) ABDGZBCGZEABCDHZPQFPRDCGZQPRDCDHSBDCDIDCJKBDCLMNO $.
$}

${
    $d a c $.
    $d b c $.
    $d c v $.
    $d c u $.
    $( Two distinct points u,v imply the existence of a third distinct point. Theorem 3.14 of [SST] $)
    2pimp3p
        $p |- ( -. u = v -> E. c ( Bet ( a b c ) /\ -. b = c ) )
        $= ( weq wn wffbetw wffcong wa wex ax-A4 a1i wi cong-diff2 adantl com12 pm5.3 sylib eximdv mpd ) BAFGZCDEHZDEBAIZJZEKZUCDEFGZJZEKUFUBEDBACLMUBUEUHE UBUEUGNUEUHNUEUBUGUDUBUGNUCDEBAOPQUCUDUGRSTUA $.
$}

${
    $d a c $.
    $d b c $.
    $d u v $.
    $d a v $.
    $d a u $.
    $d b v $.
    $d b u $.
    $d c v $.
    $d c u $.
    $( When working in at least one dimension, there always exist a third point. $)
    uniq3p
        $p |- ( L1 -> E. c ( Bet ( a b c ) /\ -. b = c ) )
        $= ( wffL1 vu vv weq wn wex wffbetw wa df-L1 biimpi 2pimp3p exlimivv syl ) DZEFGHZFIEIZABCJBCGHKCIZQSEFLMRTEFFEABCNOP $.
$}

${
    $d a q x $.
    $d b q x $.
    $d ph q x $.
    $d c q x $.
    $d e q x $.
    $d p q x $.
    svintssd.1 $e |- ( ph -> Bet ( a b c ) ) $.
    svintssd.2 $e |- ( ph -> Bet ( d e c ) ) $.
    svintssd.3 $e |- ( ph -> Bet ( a p d ) ) $.
    $( Deduction associated with svintss. $)
    svintssd
        $p |- ( ph -> E. q ( Bet ( p q c ) /\ Bet ( b q e ) ) )
        $= ( vx wffbetw wa wex betw-sym syl ax-A7 syl2anc wi adantll expcom imp betw-132 ex ad2antrl anim1d eximdv mpd exlimddv ) AGLDMZFLBMZNZGHDMZCHFMZNZHOZLABGEMDFEMZUMLOKAEFDMU RJEFDPQLBDEGFRSAUMNZLHDMZUONZHOZUQAUMVBADCBMZUMVBT ABCDMVCIBCDPQUMVCVBULVCVBUKHFDBLCRUAUBQUCUSVAUPHUS UTUNUOUKUTUNTAULUKUTUNGLHDUDUEUFUGUHUIUJ $.
$}

${
    $d a q $.
    $d b q $.
    $d c q $.
    $d d q $.
    $d e q $.
    $d p q $.
    $( A line segment between one side of a triangle to the opposite vertex intersects with a segment from the remaining two sides. Theorem 3.17 of [SST] $)
    svintss
        $p |- ( ( ( Bet ( a b c ) /\ Bet ( d e c ) ) /\ Bet ( a p d ) ) -> E. q ( Bet ( p q c ) /\ Bet ( b q e ) ) )
        $= ( wffbetw wa simpll simplr simpr svintssd ) ABCHZDECHZIZAFDHZIABCDEFGNOQJNOQKPQLM $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Congruence and Betweenness properties
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare IFSC symbol $)
$c IFSC $.

$( Extend wff notation to include inner five-track configuration $)
wffifsc $a wff IFSC ( a b c d e f g h ) $.

df-ifsc $a |- ( IFSC ( a b c d e f g h ) <-> ( ( ( ( ( Bet ( a b c ) /\ Bet ( e f g ) ) /\ Cong ( a c e g )  ) /\ Cong ( b c f g ) ) /\ Cong ( a d e h ) ) /\ Cong ( c d g h ) ) ) $.

${
    ifsc-intro.1 $e |- ( ph -> Bet ( a b c ) ) $.
    ifsc-intro.2 $e |- ( ph -> Bet ( e f g ) ) $.
    ifsc-intro.3 $e |- ( ph -> Cong ( a c e g ) ) $.
    ifsc-intro.4 $e |- ( ph -> Cong ( b c f g ) ) $.
    ifsc-intro.5 $e |- ( ph -> Cong ( a d e h ) ) $.
    ifsc-intro.6 $e |- ( ph -> Cong ( c d g h ) ) $.
    $( Introduce the Inner-Five-Segment-Congruence predicate $)
    ifsc-intro
        $p |- ( ph -> IFSC ( a b c d e f g h ) )
        $= ( wffbetw wa wffcong wffifsc jca df-ifsc sylibr ) ABCDPZFGHPZQZBDFHRZQZCDGHRZQZBEFIRZQZDEHIRZQBCDEFG HISAUKULAUIUJAUGUHAUEUFAUCUDJKTLTMTNTOTBCDEFGHIUAU B $.
$}

${
    $( The Inner-Five-Segment-Congruence predicate implies its first conjunct. $)
    ifsc1
        $p |- ( IFSC ( a b c d e f g h ) -> Bet ( a b c ) )
        $= ( wffifsc wffbetw wa wffcong df-ifsc simp-5l sylbi ) ABCDEFGHIABCJZEFGJZKACEGLZKBCFGLZKADEHLZKCDGHLZKPA BCDEFGHMPQRSTUANO $.
$}

${
    $( The Inner-Five-Segment-Congruence predicate implies its second conjunct. $)
    ifsc2
        $p |- ( IFSC ( a b c d e f g h ) -> Bet ( e f g ) )
        $= ( wffifsc wffbetw wa wffcong df-ifsc simp-5r sylbi ) ABCDEFGHIABCJZEFGJZKACEGLZKBCFGLZKADEHLZKCDGHLZKQA BCDEFGHMPQRSTUANO $.
$}

${
    $( The Inner-Five-Segment-Congruence predicate implies its third conjunct. $)
    ifsc3
        $p |- ( IFSC ( a b c d e f g h ) -> Cong ( a c e g ) )
        $= ( wffifsc wffbetw wa wffcong df-ifsc simp-4r sylbi ) ABCDEFGHIABCJEFGJKZACEGLZKBCFGLZKADEHLZKCDGHLZKQAB CDEFGHMPQRSTNO $.
$}

${
    $( The Inner-Five-Segment-Congruence predicate implies its fourth conjunct. $)
    ifsc4
        $p |- ( IFSC ( a b c d e f g h ) -> Cong ( b c f g ) )
        $= ( wffifsc wffbetw wa wffcong df-ifsc simpllr sylbi ) ABCDEFGHIABCJEFGJKACEGLKZBCFGLZKADEHLZKCDGHLZKQABC DEFGHMPQRSNO $.
$}

${
    $( The Inner-Five-Segment-Congruence predicate implies its fifth conjunct. $)
    ifsc5
        $p |- ( IFSC ( a b c d e f g h ) -> Cong ( a d e h ) )
        $= ( wffifsc wffbetw wa wffcong df-ifsc simplr sylbi ) ABCDEFGHIABCJEFGJKACEGLKBCFGLKZADEHLZKCDGHLZKQABCD EFGHMPQRNO $.
$}

${
    $( The Inner-Five-Segment-Congruence predicate implies its sixth conjunct. $)
    ifsc6
        $p |- ( IFSC ( a b c d e f g h ) -> Cong ( c d g h ) )
        $= ( wffifsc wffbetw wa wffcong df-ifsc simprbi ) ABCDEFGHIABCJEFGJKACEGLKBCFGLKADEHLKCDGHLABCDEFGHM N $.
$}

${
    $( Lemma for Theorem 4.2. Shows 4.2 holds when a = c. $)
    ifsccongeq
        $p |- ( a = c -> ( IFSC ( a b c d e f g h ) -> Cong ( b d f h ) ) )
        $= ( weq wffifsc wffcong ifsc6 wa wi wffbetw ifsc1 ax-predB1 ax-A6 syl6 syl5 ifsc4 ax-predC2 A3-sym syli equcomi jcad ax-predC3 ax-predC1 sylan9 mpdi ) ACIZABCDEFGHJZCDGHKZBDFHKZABCDEFGHLUKULGFIZCBIZMUM UNNUKULUOUPUKULFGIZUOULUKUPUQULABCOZUKUPABCDEFGHPU KURCBCOUPACBCQCBRSTZULBCFGKZUPUQABCDEFGHUAUPUTBBFG KUQCBBFGUBFGBUCSTUDFGUESUSUFUOUMCDFHKUPUNGFCDHUGCB DFHUHUISUJ $.
$}

${
    $d a x y $.
    $d b x y $.
    $d c x y $.
    $d d x y $.
    $d e x y $.
    $d f x y $.
    $d g x y $.
    $d h x y $.
    ifsccongneq
        $p |- ( -. a = c -> ( IFSC ( a b c d e f g h ) -> Cong ( b d f h ) ) )
        $= ( wffifsc weq wn wffcong vx wffbetw wa wi vy simprrr ifsc4 cong-2143 syl adantr jca pm2.21 a1i ax-predC2 A3-sym syl6 impd a1dd jcad equcomi ifsc6 ax-predC1 ax-predC3 sylan9 syl5 ancoms sylan2 a1ddd imp4a jad mpi expcomd expd pm3.41 syl8 pm3.21 anim1d wffofsc ifsc1 ad2antrr simprrl betw-241-sym ifsc2 simprll ax-a2-sym cong-sym-d ad2ant2l adantl ifsc3 ifsc5 ofsc-intro-d ax-A5-alt sylan expcom syl9 ex com3r pm2.61i ax-A4 exlimiiv ) ABCDEFGHIZACJKZBDFHLZACMNZCMBCLZOZWMWNOZWOPZMEGQNZ GQBCLZOZWRWTPZQMCJZXCXDPXEXCWRWMWOPZWTXEXCWRXFXEWM XCWROZWOXEWMXGOZWQCBGFLZOZPXHWOPZXHWQXIWMXCWPWQRWM XIXGWMBCFGLXIABCDEFGHSBCFGTUAZUBUCXEXHXJXKXHKXKPXE XHWOUDUEXEXJWMXGWOXEXJWMXGWOXEXJGFJZBCJZOXFXEXJXMX NXEWQXIXMXEWQXNXIXMPXEWQCCBCLXNMCCBCUFBCCUGUHZXNXI CCGFLXMBCCGFUFGFCUGUHUHUIXEWQXIXNXEWQXNXIXOUJUIUKX NXMCBJZXFBCULXPXMXFWMCDGHLZXPXMOWOABCDEFGHUMZXPXQB DGHLXMWOCBDGHUNGFBDHUOUPUQURUSUHUTVAVBVCVDVEWMWNWO VFVGXCWRXEKZWTXCWRXSWTPXGWSXHWNOZXSWOXGWMXHWNXGWMV HVIXTMCBDQGFHVJZXSWOXTMCBDQGFHXTABCNZWPOMCBNXTYBWP WMYBXGWNABCDEFGHVKVLXHWPWNWMXCWPWQVMZUBUCABCMVNUAX TEFGNZXAOQGFNXTYDXAWMYDXGWNABCDEFGHVOVLXHXAWNWMXAX BWRVPZUBUCEFGQVNUAXTCMGQLZMCQGLXHYFWNXGYFWMXBWQYFX AWPXBWQOGQCMBCGQCMVQVRVSVTZUBCMGQTUAWMXIXGWNXLVLXH ACMDEGQHVJWNMDQHLXHACMDEGQHYCYEWMACEGLXGABCDEFGHWA UBYGWMADEHLXGABCDEFGHWBUBWMXQXGXRUBZWCACMDEGQHWDWE XHXQWNYHUBWCYAXSWOMCBDQGFHWDWFUQWGWHWIWJQGBCEWKWLM CBCAWKWLWF $.
$}

ifsc-cong
    $p |- ( IFSC ( a b c d e f g h ) -> Cong ( b d f h ) )
    $= ( weq wffifsc wffcong wi ifsccongeq ifsccongneq pm2.61i ) ACIABCDEFGHJBDFHKLABCDEFGHMABCDEFGHNO $.

${
    $( Let two line segments be congruent, with a point placed on each segment some set distance from an endpoint. Then the distance from that point to the other endpoint of the segment it lies on is the same for both segments. Theorem 4.3 of [SST] $)
    segment-subtraction
        $p |- ( ( ( ( Bet ( a b c ) /\ Bet ( e f g ) ) /\ Cong ( a c e g ) ) /\ Cong ( b c f g ) ) -> Cong ( a b e f ) )
        $= ( wffbetw wa wffcong wffifsc cong-2143 cong-nullseg jctir ad2antlr ancli pm3.22 an12s df-ifsc biimpri 3syl ifsc-cong ) ABCGDEFGHZACDFIZHBCEFIZHZABCADEFDJZBAEDIABDEIUEUEC AFDIZAADDIZHZHUEUHHZUGHZUFUEUIUCUIUBUDUCUGUHACDFKA DLMNOUGUEUHUKUGUJPQUFUKABCADEFDRSTABCADEFDUABAEDKT $.
$}

${
    betw-cong-equivalence.1 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-cong-equivalence.2 $e |- ( ph -> Cong ( a b a c ) ) $.
    betw-cong-equivalence
        $p |- ( ph -> b = c )
        $= ( wffcong weq wffbetw wa betw-sym-d betw-id2 a1i cong-4321 syl jca31 cong-ref jca wi segment-subtraction mpd ax-A3 equcomd ) ADCADCCCGZDCHADCBIZCCBIZJDBCBGZJZCBCBGZJZUDAUHUIAU EUFUGABCDEKUFACBLMABCBDGUGFBCBDNOPUIACBQMRUJUDSADC BCCBTMUADCCUBOUC $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Congruence on a series of points
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare C3 symbol $)
$c C3 $.

$( Extend wff notation to include three-way congruence $)
wffcong3 $a wff ( a b c C3 d e f ) $.

df-cong3 $a |- ( ( a b c C3 d e f ) <-> ( ( Cong ( a b d e ) /\ Cong ( b c e f ) ) /\ Cong ( a c d f ) ) ) $.

${
    cong3-intro.1 $e |- ( ph -> Cong ( a b d e ) ) $.
    cong3-intro.2 $e |- ( ph -> Cong ( b c e f ) ) $.
    cong3-intro.3 $e |- ( ph -> Cong ( a c d f ) ) $.
    $( Introduces three-way congruence $)
    cong3-intro
        $p |- ( ph -> ( a b c C3 d e f ) )
        $= ( wffcong wa wffcong3 jca df-cong3 sylibr ) ABCEFKZCDFGKZLZBDEGKZLBCDEFGMASTAQRHINJNBCDEFGOP $.
$}

${
    $( Three-way congruence implies its first conjunct. $)
    cong3-elim1
        $p |- ( ( a b c C3 d e f ) -> Cong ( a b d e ) )
        $= ( wffcong3 wffcong wa df-cong3 biimpi simplld ) ABCDEFGZABDEHZBCEFHZACDFHZMNOIPIABCDEFJKL $.
$}

${
    $( Three-way congruence implies its second conjunct. $)
    cong3-elim2
        $p |- ( ( a b c C3 d e f ) -> Cong ( b c e f ) )
        $= ( wffcong3 wffcong wa df-cong3 biimpi simplrd ) ABCDEFGZABDEHZBCEFHZACDFHZMNOIPIABCDEFJKL $.
$}

${
    $( Three-way congruence implies its third conjunct. $)
    cong3-elim3
        $p |- ( ( a b c C3 d e f ) -> Cong ( a c d f ) )
        $= ( wffcong3 wffcong wa df-cong3 biimpi simprd ) ABCDEFGZABDEHBCEFHIZACDFHZMNOIABCDEFJKL $.
$}

cong3-reflexivity
    $p |- ( a b c C3 a b c )
    $= ( wffcong3 wffcong wa cong-ref pm3.2i df-cong3 mpbir ) ABCABCDABABEZBCBCEZFZACACEZFMNKLABGBCGHACGHABCABCI J $.

cong3-sym
    $p |- ( ( a b c C3 d e f ) -> ( d e f C3 a b c ) )
    $= ( wffcong3 cong3-elim1 cong-sym-d cong3-elim2 cong3-elim3 cong3-intro ) ABCDEFGZDEFABCMABDEABCDEFHIMBCEFABCDEFJIMACDFABCDE FKIL $.

${
    cong3-sym-d.1 $e |- ( ph -> ( a b c C3 d e f ) ) $.
    cong3-sym-d
        $p |- ( ph -> ( d e f C3 a b c ) )
        $= ( wffcong3 cong3-sym syl ) ABCDEFGIEFGBCDIHBCDEFGJK $.
$}

cong3-trans
    $p |- ( ( ( a b c C3 d e f ) /\ ( d e f C3 g h i ) ) -> ( a b c C3 g h i ) )
    $= ( wffcong3 wffcong cong3-elim1 anim12i cong-trans cong3-elim2 cong3-elim3 wa syl cong3-intro ) ABCDEFJZDEFGHIJZQZABCGHIUBABDEKZDEGHKZQABGHKTUCUAUDABCDEFLDEFGHILMABDEGHNRUBBCEFKZEFHIKZQBCHIKTUEUAUFABCDEFODEFGHIOMBCEFHINRUBACDFKZDFGIKZQACGIKTUGUAUHABCDEFPDEFGHIPMACDFGINRS $.

${
    cong3-trans-d.1 $e |- ( ph -> ( a b c C3 d e f ) ) $.
    cong3-trans-d.2 $e |- ( ph -> ( d e f C3 g h i ) ) $.
    cong3-trans-d
        $p |- ( ph -> ( a b c C3 g h i ) )
        $= ( wffcong3 cong3-trans syl2anc ) ABCDEFGMEFGHIJMBCDHIJMKLBCDEFGHIJNO $.
$}

cong3-213
    $p |- ( ( a b c C3 d e f ) -> ( b a c C3 e d f ) )
    $= ( wffcong3 wffcong cong3-elim1 cong-2143 syl cong3-elim3 cong3-elim2 cong3-intro ) ABCDEFGZBACEDFOABDEHBAEDHABCDEFIABDEJKABCDEFLABCDE FMN $.

cong3-312
    $p |- ( ( a b c C3 d e f ) -> ( c a b C3 f d e ) )
    $= ( wffcong3 wffcong cong3-elim3 cong-2143 syl cong3-elim1 cong3-elim2 cong3-intro ) ABCDEFGZCABFDEOACDFHCAFDHABCDEFIACDFJKABCDEFLOBCEF HCBFEHABCDEFMBCEFJKN $.

cong3-321
    $p |- ( ( a b c C3 d e f ) -> ( c b a C3 f e d ) )
    $= ( wffcong3 cong3-213 cong3-312 syl ) ABCDEFGBACEDFGCBAFEDGABCDEFHBACEDFIJ $.

cong3-231
    $p |- ( ( a b c C3 d e f ) -> ( b c a C3 e f d ) )
    $= ( wffcong3 cong3-321 cong3-213 syl ) ABCDEFGCBAFEDGBCAEFDGABCDEFHCBAFEDIJ $.

cong3-132
    $p |- ( ( a b c C3 d e f ) -> ( a c b C3 d f e ) )
    $= ( wffcong3 cong3-231 cong3-321 syl ) ABCDEFGBCAEFDGACBDFEGABCDEFHBCAEFDIJ $.

U0imp3cong
    $p |- ( U0 -> ( a b c C3 d e f ) )
    $= ( wffU0 U0impcong cong3-intro ) GABCDEFABDEHBCEFHACDFHI $.

${
    $( Congruent segment division holds in zero dimensions $)
    cong-seg-divU0
        $p |- ( U0 -> E. e ( Bet ( d e f ) /\ ( a b c C3 d e f ) ) )
        $= ( wffU0 wffbetw wffcong3 wa U0impbetw U0imp3cong jca 19.8ad ) GZDEFHZABCDEFIZJEOPQDEFKABCDEFLMN $.
$}

${
    $d a e $.
    $d b e $.
    $d a p q $.
    $d b p q $.
    $d c p q $.
    $d ph e p q $.
    $d d e p q $.
    $d e f p q $.
    cong-seg-divL1-d.1 $e |- ( ph -> Cong ( a c d f ) ) $.
    cong-seg-divL1-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    cong-seg-divL1-d.3 $e |- ( ph -> L1 ) $.
    cong-seg-divL1-d
        $p |- ( ph -> E. e ( Bet ( d e f ) /\ ( a b c C3 d e f ) ) )
        $= ( pointp wffbetw weq wn wa wex wffcong3 wffL1 uniq3p syl wffcong ax-A4 19.42v pm3.21 wi simprl simprr simpl pointq equcomi con3i adantl ad2antll simprrl betw-sym-d ad2antrl cong-sym-d betw-243 ad2ant2r adantr betw-241 cong-sym ad2antlr segment-addition-d unique-segcond equcomd ax-predB3 sylc ax-predC4 cong3-intro jca anasss an12s ex exlimiiv syl12anc a1i syl5d impd eximdv biimtrrid mpan2i exlimdv mpd ) AGEKLZEKMZNZOZKPZEFGLZBCDEFGQZOZFPZARWIJGEKSTAWHWM KAWHKEFLZEFBCUAZOZFPZWMFEBCKUBWHWQOWHWPOZFPAWMWHWP FUCAWRWLFAWHWPWLAWPWPAOZWHWLAWPUDWHWSWLUEUEAWHWSWL WHWSOWPAWHWLWHWPAUFWHWPAUGWHWSUHKFUILZFUICDUAZOZWP AWHOZOZWLUEUIXBXDWLWPXBXCWLWPXBXCWLWPXBOZXCOZWJWKX FUIGMZEFUILZWJXFGUIXFGUIEBDKWHKEMZNZXEAWGXJWEXIWFK EUJUKULUMXFGEKXEAWEWGUNUOXFBDEGABDEGUAXEWHHUPZUQXE KEUILZXCWNWTXLWOXAKEFUIURUSUTXFBDEUIXFBCDEFUIABCDL XEWHIUPXEXHXCWNWTXHWOXAKEFUIVAUSUTZXEBCEFUAZXCWOXN WNXBEFBCVBVCUTZXECDFUIUAZXCXAXPWPWTFUICDVBUMUTZVDU QVEVFZXMUIGEFVGVHXFBCDEFGXOXFXGXPCDFGUAXRXQUIGCDFV IVHXKVJVKVLVMVNUIFCDKUBVOVPVNVQVRVSVTWAWBWCWD $.
$}

${
    $d a e $.
    $d b e $.
    $d c e $.
    $d d e $.
    $d e f $.
    cong-seg-divL1
        $p |- ( ( L1 /\ ( Cong ( a c d f ) /\ Bet ( a b c ) ) ) -> E. e ( Bet ( d e f ) /\ ( a b c C3 d e f ) ) )
        $= ( wffL1 wffcong wffbetw wa simprl simprr simpl cong-seg-divL1-d ) GZACDFHZABCIZJZJABCDEFOPQKOPQLORMN $.
$}

${
    $d a e $.
    $d b e $.
    $d c e $.
    $d d e $.
    $d e f $.
    cong-seg-div
        $p |- ( ( Cong ( a c d f ) /\ Bet ( a b c ) ) -> E. e ( Bet ( d e f ) /\ ( a b c C3 d e f ) ) )
        $= ( wffU0 wffL1 wo wffcong wffbetw wa wffcong3 wex U0orL1 cong-seg-divU0 adantr cong-seg-divL1 jaoian mpan ) GZHZIACDFJABCKLZDEFKABCDEFMLENZOUAUCUDUBUAUDUCABCD EFPQABCDEFRST $.
$}

${
    $d a e $.
    $d b e $.
    $d c e $.
    $d d e $.
    $d e f $.
    cong-seg-div-d.1 $e |- ( ph -> Cong ( a c d f ) ) $.
    cong-seg-div-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    cong-seg-div-d
        $p |- ( ph -> E. e ( Bet ( d e f ) /\ ( a b c C3 d e f ) ) )
        $= ( wffcong wffbetw wffcong3 wa wex cong-seg-div syl2anc ) ABDEGJBCDKEFGKBCDEFGLMFNHIBCDEFGOP $.
$}

${
    betw-preserved-Ed.2 $e |- ( ph -> ( a b c C3 d e f ) ) $.
    betw-preserved-Ed.3 $e |- ( ph -> ( Bet ( d x f ) /\ ( a b c C3 d x f ) ) ) $.
    $( Betweenness is preserved across congruence of series of points. Theorem 4.6 of [SST]. ( Implied Existential / Deductive form ) $)
    betw-preserved-Ed
        $p |- ( ph -> Bet ( d e f ) )
        $= ( weq wffbetw wffifsc wffcong wffcong3 simpld cong-ref a1i cong3-sym-d simprd cong3-trans-d cong3-elim1 syl cong3-elim2 cong-2143 ifsc-intro ifsc-cong A3-sym 3syl ax-predB2 sylc ) ABGKZFBHLZFGHLAFBHBFBHGMBBBGNULAFBHBFBHGAUMCDEFBHO ZJPZUOFHFHNAFHQRBHBHNABHQRAFBHFGHOZFBFGNAFGHFBHAFG HCDEFBHACDEFGHISAUMUNJTUASZFBHFGHUBUCABHGHNZHBHGNA UPURUQFBHFGHUDUCBHGHUEUCUFFBHBFBHGUGBGBUHUIUOBGFHU JUK $.
$}

${
    $d ph x $.
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $d e x $.
    $d f x $.
    betw-preserved-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    betw-preserved-d.1 $e |- ( ph -> ( a b c C3 d e f ) ) $.
    $( Betweenness is preserved across congruence of series of points. Theorem 4.6 of [SST]. ( Deductive form ) $)
    betw-preserved-d
        $p |- ( ph -> Bet ( d e f ) )
        $= ( vx wffbetw wffcong3 wa wffcong cong3-elim3 syl cong-seg-div-d adantr simpr betw-preserved-Ed exlimddv ) AEJGKBCDEJGLMZEFGKJABCDEJGABCDEFGLZBDEGNIBCDEFGOPH QAUBMJBCDEFGAUCUBIRAUBSTUA $.
$}

betw-preserved
    $p |- ( ( Bet ( a b c ) /\ ( a b c C3 d e f ) ) -> Bet ( d e f ) )
    $= ( wffbetw wffcong3 wa simpl simpr betw-preserved-d ) ABCGZABCDEFHZIABCDEFMNJMNKL $.

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Colinearity
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare Col symbol $)
$c Col $.

$( Extend wff notation to include Colinearity $)
wffcol $a wff Col ( a b c ) $.

df-col $a |- ( Col ( a b c ) <-> ( Bet ( a b c ) \/ ( Bet ( b c a ) \/ Bet ( c a b ) ) ) ) $.

col-elim
    $p |- ( Col ( a b c ) -> ( Bet ( a b c ) \/ ( Bet ( b c a ) \/ Bet ( c a b ) ) ) )
    $= ( wffcol wffbetw wo df-col biimpi ) ABCDABCEBCAECABEFFABCGH $.

col-intro
    $p |- ( ( Bet ( a b c ) \/ ( Bet ( b c a ) \/ Bet ( c a b ) ) ) -> Col ( a b c ) )
    $= ( wffcol wffbetw wo df-col biimpri ) ABCDABCEBCAECABEFFABCGH $.

${
    col-intro-1-d.1 $e |- ( ph -> Bet ( a b c ) ) $.
    col-intro-1-d
        $p |- ( ph -> Col ( a b c ) )
        $= ( wffbetw wo wffcol orcd col-intro syl ) ABCDFZCDBFDBCFGZGBCDHALMEIBCDJK $.
$}

${
    col-intro-2-d.1 $e |- ( ph -> Bet ( b c a ) ) $.
    col-intro-2-d
        $p |- ( ph -> Col ( a b c ) )
        $= ( wffbetw wo wffcol orcd olcd col-intro syl ) ABCDFZCDBFZDBCFZGZGBCDHAPMANOEIJBCDKL $.
$}

${
    col-intro-3-d.1 $e |- ( ph -> Bet ( c a b ) ) $.
    col-intro-3-d
        $p |- ( ph -> Col ( a b c ) )
        $= ( wffbetw wo wffcol olcd col-intro syl ) ABCDFZCDBFZDBCFZGZGBCDHAOLANMEIIBCDJK $.
$}

${
    $( Permutation of colinearity $)
    col-231
        $p |- ( Col ( a b c ) -> Col ( b c a ) )
        $= ( wffcol wffbetw wo df-col biimpi pm1.5syl pm2.3syl biimpri syl ) ABCDZBCAEZCABEZABCEZFFZBCADZMNPOMPNOMPNOFFABCGHIJR QBCAGKL $.
$}

${
    $( Permutation of colinearity $)
    col-312
        $p |- ( Col ( a b c ) -> Col ( c a b ) )
        $= ( wffcol col-231 syl ) ABCDBCADCABDABCEBCAEF $.
$}

${
    $( Permutation of colinearity $)
    col-321
        $p |- ( Col ( a b c ) -> Col ( c b a ) )
        $= ( wffcol wffbetw wo df-col biimpi betw-sym orim1i syl pm2.3syl orim12i orim2i sylibr ) ABCDZCBAEZBACEZACBEZFZFZCBADPQCABEZBCAEZFZFUAPQUCU BPABCEZUCUBFZFZQUFFPUGABCGHUEQUFABCIJKLUDTQUBRUCSC ABIBCAIMNKCBAGO $.
$}

${
    $( Permutation of colinearity $)
    col-213
        $p |- ( Col ( a b c ) -> Col ( b a c ) )
        $= ( wffcol col-312 col-321 syl ) ABCDCABDBACDABCECABFG $.
$}

${
    $( Permutation of colinearity $)
    col-132
        $p |- ( Col ( a b c ) -> Col ( a c b ) )
        $= ( wffcol col-231 col-321 syl ) ABCDBCADACBDABCEBCAFG $.
$}

${
    $( Theorem 4.12 of [SST] $)
    col-id
        $p |- Col ( a a b )
        $= ( wffbetw wo wffcol betw-id2 orci col-intro ax-mp ) AABCZABACBAACDZDAABEJKABFGAABHI $.
$}

col-id2
    $p |- Col ( a b b )
    $= ( wffcol col-id col-312 ax-mp ) BBACABBCBADBBAEF $.

col-id3
    $p |- Col ( a b a )
    $= ( wffcol col-id col-231 ax-mp ) AABCABACABDAABEF $.

${
    $( Colinearity is preserved across congruence of series of points. Theorem 4.13 of [SST]. $)
    col-preserved
        $p |- ( ( Col ( a b c ) /\ ( a b c C3 d e f ) ) -> Col ( d e f ) )
        $= ( wffbetw wo wffcong3 wa wffcol betw-preserved cong3-231 sylan2 cong3-312 disimp2intro df-col anbi1i 3imtr4i ) ABCGZBCAGZCABGZHZHZABCDEFIZJDEFGZEFDGZFDEGZHZHABCK ZUEJDEFKTUEUCUFUIABCDEFLUAUEUBUGUHUEUABCAEFDIUGABC DEFMBCAEFDLNUEUBCABFDEIUHABCDEFOCABFDELNPPUJUDUEAB CQRDEFQS $.
$}

${
    $d a f $.
    $d b f $.
    $d c f $.
    $d d f $.
    $d e f $.
    $( Lemma for col-seg-div in the case Babc $)
    l1-col-seg-div
        $p |- ( ( Bet ( a b c ) /\ Cong ( a b d e ) ) -> E. f ( a b c C3 d e f ) )
        $= ( wffbetw wffcong wa wffcong3 wi ax-A4 cong-sym anim2i eximii simplr simprr segment-addition anasss an4s jca31 df-cong3 sylibr expcom 19.37iv ) ABCGZABDEHZIZABCDEFJZFDEFGZBCEFHZIZUHUIKFUJEFBCHZI ULFFEBCDLUMUKUJEFBCMNOUHULUIUHULIZUGUKIACDFHZIUIUN UGUKUOUFUGULPUHUJUKQUFUJUGUKUOUFUJIUGUKUOABCDEFRST UAABCDEFUBUCUDOUE $.
$}

${
    $d a f $.
    $d b f $.
    $d c f $.
    $d d f $.
    $d e f $.
    $( Lemma for col-seg-div in the case Bbac $)
    l2-col-seg-div
        $p |- ( ( Bet ( b a c ) /\ Cong ( a b d e ) ) -> E. f ( a b c C3 d e f ) )
        $= ( wffbetw wffcong wa wffcong3 wex cong-2143 l1-col-seg-div sylan2 cong3-213 eximi syl ) BACGZABDEHZIBACEDFJZFKZABCDEFJZFKSRBAEDHUAABDELBAC EDFMNTUBFBACEDFOPQ $.
$}

${
    $d a f $.
    $d b f $.
    $d c f $.
    $d d f $.
    $d e f $.
    $( Lemma for col-seg-div in the case Bacb $)
    l3-col-seg-div
        $p |- ( ( Bet ( a c b ) /\ Cong ( a b d e ) ) -> E. f ( a b c C3 d e f ) )
        $= ( wffbetw wffcong wa wffcong3 wex cong-seg-div ancoms exsimpr syl cong3-132 eximi ) ACBGZABDEHZIZACBDFEJZFKZABCDEFJZFKTDFEGZUAIFKZUBSR UEACBDFELMUDUAFNOUAUCFACBDFEPQO $.
$}

${
    $d a f $.
    $d b f $.
    $d c f $.
    $d d f $.
    $d e f $.
    $( Similar to segment division, including outpoints. Theorem 4.14 of [SST] $)
    col-seg-div
        $p |- ( ( Col ( a b c ) /\ Cong ( a b d e ) ) -> E. f ( a b c C3 d e f ) )
        $= ( wffcol wffbetw wo wffcong wffcong3 wex col-elim l1-col-seg-div betw-sym l3-col-seg-div sylan l2-col-seg-div jaoian ) ABCGABCHZBCAHZCABHZIZIABDEJZABCDEFKFLZABCMTUDUEUCA BCDEFNUAUDUEUBUAACBHUDUEBCAOABCDEFPQUBBACHUDUECABO ABCDEFRQSSQ $.
$}

$( Declare Five-Segment configuration symbol $)
$c FSC $.

$( Extend wff notation to include five-segment configuration $)
wfffsc $a wff FSC ( a b c d e f g h ) $.

df-fsc $a |- ( FSC ( a b c d e f g h ) <-> ( ( ( Col ( a b c ) /\ ( a b c C3 e f g ) ) /\ Cong ( a d e h ) ) /\ Cong ( b d f h ) ) ) $.

${
    fs-intro.1 $e |- ( ph -> Col ( a b c ) ) $.
    fs-intro.2 $e |- ( ph -> ( a b c C3 e f g ) ) $.
    fs-intro.3 $e |- ( ph -> Cong ( a d e h ) ) $.
    fs-intro.4 $e |- ( ph -> Cong ( b d f h ) ) $.
    fs-intro
        $p |- ( ph -> FSC ( a b c d e f g h ) )
        $= ( wffcol wffcong3 wa wffcong wfffsc jca df-fsc syl21anbrc ) ABCDNZBCDFGHOZPBEFIQCEGIQBCDEFGHIRAUBUCJKSLMBCDEFG HITUA $.
$}

${
    l1-fs-cong-d.3 $e |- ( ph -> Bet ( a c b ) ) $.
    l1-fs-cong-d.1 $e |- ( ph -> ( a b c C3 e f g ) ) $.
    l1-fs-cong-d.4 $e |- ( ph -> Cong ( a d e h ) ) $.
    l1-fs-cong-d.5 $e |- ( ph -> Cong ( b d f h ) ) $.
    $( Lemma for fs-cong in the case Bacb $)
    l1-fs-cong-d
        $p |- ( ph -> Cong ( c d g h ) )
        $= ( wffifsc wffcong wffbetw wffcong3 wa cong3-132 syl jca betw-preserved cong3-elim1 cong3-elim2 cong-2143 ifsc-intro ifsc-cong ) ABDCEFHGINDEHIOABDCEFHGIJABDCPZBDCFHGQZRFHGPAUHUIJ ABCDFGHQZUIKBCDFGHSTUABDCFHGUBTAUJBCFGOKBCDFGHUCTA CDGHOZDCHGOAUJUKKBCDFGHUDTCDGHUETLMUFBDCEFHGIUGT $.
$}

${
    l2-fs-cong-d.3 $e |- ( ph -> Bet ( a b c ) ) $.
    l2-fs-cong-d.1 $e |- ( ph -> ( a b c C3 e f g ) ) $.
    l2-fs-cong-d.4 $e |- ( ph -> Cong ( a d e h ) ) $.
    l2-fs-cong-d.5 $e |- ( ph -> Cong ( b d f h ) ) $.
    l2-fs-cong-d.2 $e |- ( ph -> -. a = b ) $.
    $( Lemma for fs-cong in the case Babc $)
    l2-fs-cong-d
        $p |- ( ph -> Cong ( c d g h ) )
        $= ( wffofsc weq wn wffcong betw-preserved-d wffcong3 cong3-elim1 syl cong3-elim2 ofsc-intro-d ax-A5-alt syl2anc ) ABCDEFGHIOBCPQDEHIRABCDEFGHIJABCDFGHJKSABCDFGHTZBC FGRKBCDFGHUAUBAUGCDGHRKBCDFGHUCUBLMUDNBCDEFGHIUEUF $.
$}

${
    l3-fs-cong-d.3 $e |- ( ph -> Bet ( c a b ) ) $.
    l3-fs-cong-d.1 $e |- ( ph -> ( a b c C3 e f g ) ) $.
    l3-fs-cong-d.4 $e |- ( ph -> Cong ( a d e h ) ) $.
    l3-fs-cong-d.5 $e |- ( ph -> Cong ( b d f h ) ) $.
    l3-fs-cong-d.2 $e |- ( ph -> -. a = b ) $.
    $( Lemma for fs-cong in the case Bcab $)
    l3-fs-cong-d
        $p |- ( ph -> Cong ( c d g h ) )
        $= ( wffofsc weq wn wffcong betw-sym-d wffcong3 cong3-312 syl betw-preserved-d cong3-elim1 cong-2143 cong3-elim3 ofsc-intro-d equcomi nsyl ax-A5-alt syl2anc ) ACBDEGFHIOCBPZQDEHIRACBDEGFHIADBCJSAHFGADBCHFGJABC DFGHTZDBCHFGTKBCDFGHUAUBUCSABCFGRZCBGFRAUMUNKBCDFG HUDUBBCFGUEUBAUMBDFHRKBCDFGHUFUBMLUGABCPULNCBUHUIC BDEGFHIUJUK $.
$}

${
    fs-cong-d.3 $e |- ( ph -> Col ( a b c ) ) $.
    fs-cong-d.1 $e |- ( ph -> ( a b c C3 e f g ) ) $.
    fs-cong-d.4 $e |- ( ph -> Cong ( a d e h ) ) $.
    fs-cong-d.5 $e |- ( ph -> Cong ( b d f h ) ) $.
    fs-cong-d.2 $e |- ( ph -> -. a = b ) $.
    fs-cong-d
        $p |- ( ph -> Cong ( c d g h ) )
        $= ( wffcol wffcong wffbetw wo wi col-elim wa simpr wffcong3 adantr l1-fs-cong-d expcom weq wn l2-fs-cong-d a1i betw-sym imim1i l3-fs-cong-d jaod ax-mp syl mpcom ) BCDOZADEHIPZJURBCDQZCDBQZDBCQZRZRZAUSSZBCDTBDCQZVE SZVDVESAVFUSAVFUABCDEFGHIAVFUBABCDFGHUCZVFKUDABEFI PZVFLUDACEGIPZVFMUDUEUFVGUTVEVCUTVESVGAUTUSAUTUABC DEFGHIAUTUBAVHUTKUDAVIUTLUDAVJUTMUDABCUGUHZUTNUDUI UFUJVGVAVEVBVAVFVECDBUKULVBVESVGAVBUSAVBUABCDEFGHI AVBUBAVHVBKUDAVIVBLUDAVJVBMUDAVKVBNUDUMUFUJUNUNUOU PUQ $.
$}

${
    $( Five-segment configuration implies congruence. Theorem 4.16 of [SST] $)
    fs-cong
        $p |- ( ( FSC ( a b c d e f g h ) /\ -. a = b ) -> Cong ( c d g h ) )
        $= ( wfffsc weq wn wa wffcol wffcong3 wffcong df-fsc simp-4l sylanb birani simpllr syl simplrd simprd simpr fs-cong-d ) ABCDEFGHIZABJKZLZABCDEFGHUFABCMZABCEFGNZLZADEHOZLZ BDFHOZLZUGUIABCDEFGHPZUIUJULUNUGQRUHUOUJUFUOUGUPSZ UIUJULUNTUAUHUKULUNUQUBUHUMUNUQUCUFUGUDUE $.
$}

${
    $( If a is equidistant from p and q, and b is equidistant from p and q, all points on the line ab are equidistant from p and q. Theorem 4.17 of [SST]. $)
    line-cong
        $p |- ( ( ( ( -. a = b /\ Col ( a b c ) ) /\ Cong ( a p a q ) ) /\ Cong ( b p b q ) ) -> Cong ( c p c q ) )
        $= ( weq wn wffcol wa wffcong simpllr wffcong3 cong3-reflexivity a1i simplr simpr simplll fs-cong-d ) ABFGZABCHZIZADAEJZIZBDBEJZIZABCDABCESTUBUDKABCABCL UEABCMNUAUBUDOUCUDPSTUBUDQR $.
$}

${
    line-cong-d.1 $e |- ( ph -> -. a = b ) $.
    line-cong-d.2 $e |- ( ph -> Col ( a b c ) ) $.
    line-cong-d.3 $e |- ( ph -> Cong ( a p a q ) ) $.
    line-cong-d.4 $e |- ( ph -> Cong ( b p b q ) ) $.
    line-cong-d
        $p |- ( ph -> Cong ( c p c q ) )
        $= ( weq wn wffcol wa wffcong jca31 jca line-cong syl ) ABCKLZBCDMZNBEBFOZNZCECFOZNDEDFOAUCUDATUAUBGHIPJQB CDEFRS $.
$}

${
    $( A point colinear with distinct points a,b is uniquely determined by its distances from these points. Theorem 4.18 of [SST] $)
    line-distance-uniq
        $p |- ( ( ( ( -. a = b /\ Col ( a b c ) ) /\ Cong ( a c a d ) ) /\ Cong ( b c b d ) ) -> c = d )
        $= ( weq wn wffcol wa wffcong line-cong A3-sym syl ) ABEFABCGHACADIHBCBDIHCCCDICDEABCCDJCDCKL $.
$}

${
    $( Corollary of line-distance-uniq without the restriction that a and b must be distinct. Theorem 4.19 of [SST] $)
    distance-uniq-corollary
        $p |- ( ( ( Bet ( b c a ) /\ Cong ( a c a d ) ) /\ Cong ( b c b d ) ) -> c = d )
        $= ( weq wffbetw wffcong wa wi pm3.2 anim1d ax-predB1 equcoms imp ax-A6 equcomd syl ax-predC2 A3-sym syl6 adantr ad2antrr equtrr sylc wn wo orc olcd anim2i wffcol df-col anbi2i anbi1i line-distance-uniq sylanbr sylanl1 pm2.61i ) ABEZBCAFZACADGZHZBCBDGZHZCDEZIURVCURUSHZUTHZVBHZVD URVAVFVBURUSVEUTURUSJKKVGADEZCAEZVDVFVHVBVEUTVHVEU TAAADGZVHVEVIUTVJIVEACAFZVIURUSVKUSVKIBABACALMNVKA CACOPQZCAAADRQADASTNUAVEVIUTVBVLUBADCUCUDTURUEZVCV MUSHZUTHZVBHVDVMVAVOVBVMUSVNUTVMUSJKKVNVMABCFZUSCA BFZUFZUFZHZUTVBVDUSVSVMUSVRVPUSVQUGUHUIVTUTHVMABCU JZHZUTHVBVDWBVTUTWAVSVMABCUKULUMABCDUNUOUPTUQ $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Connectivity of betweenness
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

${
    $d a e f h j p q r x $.
    $d b e f h j p q r x $.
    $d c e f h j p q r x $.
    $d d e f h j p q r x $.
    $( Connectivity of betweenness. Theorem 5.1 of [SST]. $)
    connectivity-between
        $p |- ( ( ( -. a = b /\ Bet ( a b c ) ) /\ Bet ( a b d ) ) -> ( Bet ( a c d ) \/ Bet ( a d c ) ) )
        $= ( adantr wffcong wa weq wi wffbetw syl sylc a1i adantl syl2anc
        exlimiiv ax-A4 A3-sym wn mpan9 equtr cong-sym-d cong-4321
        betw-sym-d ax-predC3 cong-ref betw-241-d line-cong-d syl6 pm3.2 anim2d
        equcomi ax-predC2 cong-lhs-d ax-a2-sym betw-243-d mpd simprrl simprrr
        mtand ax-predB3 cong-trans-d wffofsc ofsc-intro-d ax-A5-alt
        segment-addition-d col-intro-3-d embantd expcom ancoms simpr sylan
        simprll simprlr pm2.61dan wo equcomd ax-predC1 ax-predC4 ax-predB1
        ax-A1 ax-A3 ax-A6 wffifsc ifsc-intro ifsc-cong wffcol col-intro-1-d mp2
        3syl mpi com12 imim12i imim1i imim1d com23 com13 pm2.21 nsyl jad pm3.3
        anim1d simpll simplr simprl simprr simplrl simplrr simp-4l simp-4r
        pm2.1 orim12da vx wex ax-gen exlimddv darii pointe pointf pointh pointj
        pointp pointq pointr ax-A7 cong-sym cong-lhs cong-rhs cong-2143-d
        cong-4312-d unique-segcond betw-134 betw-241-sym-d betw-142-d col-132 )
        ACXSJZCXSCDFZGZABHSZABCJZGZABDJZGZACDJZADCJZVPZIXSUUCYRUUFADXRJZXRDCDFZ
        GZUUCYRGZUUFIXRUUIUUJUUCUUIYRGZGZUUFUUIYRUUKUUCUUIYRUJUKAXSYAJZXSYABDFZ
        GZUULUUFIYAUULUUOUUFAXRXTJZXRXTBCFZGZUULUUOGZUUFIXTUURUUSUULUURUUOGZGZU
        UFUURUUOUUTUULUURUUOUJUKUVACXMXRJZDXMXSJZGZUUFXMUVAXSCAJXRDAJUVDXMXNUVA
        ACXSUULYPUUTUUCUUIYPYQUREZUDUVAADXRUULUUGUUTUUCUUGUUHYRVMEZUDXMXSXRACDY
        EOXRCYBJZCYBCXSFZGZUVAUVDGZUUFIZYBXSCYDJZCYDCXMFZGZUVIUVKIZYDYBYDYCJZYD
        YCYDYBFZGZUVNUVOIYCUVIUVNUVRUVKUVIUVNUVJUVRGZUUFIZUVRUVKIUVIUVJUVNUVRGZ
        GZUUFIZUVNUVTIUVIUWBUVJUVIUVNGZUVRGZGZUUFUVIUWAUWEUVJUVIUVNUWDUVRUVIUVN
        UJXBUKUWFCXRHZSZUWGUUDUUEUWFUWHGZXSDHZYPUUDUWIYCYCXSDFUWJUWIXSDYCYCUWIY
        BYCHZXSDYBYCFXSDYCYCFUWIYBYBYBYCFUWKUWICXRYBYBYCUWFUWHVKZUWICXRYBUWIXRC
        YBUWFUVGUWHUWEUVJUVGUVGUVHUVNUVRUVJXIVJEUDZVGUWICYBCDFCYCCDFZCYBCYCFUWI
        CYBCXSCDUWFUVHUWHUWEUVJUVHUVGUVHUVNUVRUVJXJVJEZUWFYQUWHUVJYQUWEUVAYQUVD
        UULYQUUTUUCUUIYPYQUSEEEEZVBUWIDCYCCFZUWNUWIXSXMHZUWQUWIUWRGZUWNUWQUWSUW
        JCYCCXSFZUWNUWSXMDHZUWJUWSXMXSHZXMDXMXSFZXMDXSXSFZIZIUXAXMXSXMDXSUEUWSU
        XBUXEUXAUWRUXBUWIXSXMULNUWSUXCUXDUXAUWIUXCUWRUWICXMXRDCXMXRXSWDUXCUWICX
        MXRDCXMXRXSUWFUVBUWHUVJUVBUWEUVAUVBUVCXEEEZUXFCXRCXRFUWICXRUFMXMXRXMXRF
        UWIXMXRUFMUWICXSCDUWPUBZUWIUUHXRXSCDFXRDXRXSFUWFUUHUWHUVJUUHUWEUVAUUHUV
        DUULUUHUUTUUCUUGUUHYRVNEEEEZUWIXSXRCDUWIBCHZXSXRCDFZUWIUXIGZYAXRHXSYACD
        FZUXJUXKXRYAUXKXRXTHZXTYAHZXRYAHUXKXRXTCCFZUXMUWIUUQUXIUXOUWFUUQUWHUVJU
        UQUWEUVAUUQUVDUULUUPUUQUUOVNEEEZBCXRXTCUETXRXTCWBKUWIUXNUXIUWIXTYABBYAA
        UWFYSUWHUVJYSUWEUVAYSUVDUULYSUUTUUCYSUUKYSYTUUBXCEEEEEUWIABXRXTUWFUUPUW
        HUVJUUPUWEUVAUUPUVDUULUUPUUQUUOVMEEEZUWIABDXRUWFUUGUWHUVJUUGUWEUVAUUGUV
        DUVFEEZEZUWFUUBUWHUVJUUBUWEUVAUUBUVDUULUUBUUTUUCUUBUUKUUAUUBVKEEEEEZUPZ
        UPUWIXTBBYAUWIXTXRBBCYAUWIBXRXTUWIABXRXTUYAUXQUGZUDUWIABCYAUWFYTUWHUVJY
        TUWEUVAYTUVDUULYTUUTUUCYTUUKYSYTUUBXDEEEEEZUWIACXSYAUWFUUMUWHUVJUUMUWEU
        VAUUMUVDUULUURUUMUUNUREEEZUWFYPUWHUVJYPUWEUVAYPUVDUVEEEEZUPZUGUWIXRXTBC
        UXPUNZUWIXRDBCXSYAUWIBDXRUWIABDXRUXTUXSUGUDUWIACXSYAUYEUYDUGZUWIXRDCDCX
        SUXHUXGVBZUWIXSYABDUWFUUNUWHUVJUUNUWEUVAUUNUVDUULUURUUMUUNUSEEEZYJVFZVF
        UNUWIABCYAUYFUYCUPBYABYAFUWIBYAUFMYKZEXRXTYAUALVQUWIUUNUXIUXLUYJBCXSYAD
        UETYAXRXSCDUMLUWIUXISZGXSXRDCFZUXJUWIBCXSXRXTXRDCVCUYMUYNUWIBCXSXRXTXRD
        CUWIABCXSUYCUYEUGZUWIADXRXTUXSUXQYMUWIXTXRBCUYGUBUWIXRDCXSUYIUBYAXTHZBX
        RYACFZBXRXTCFZIZIZUWIUXNIUWIUYRIZYAXTBXRCUEUYLUYTUWIUXNVUAUWISVUAIUYTUW
        IUYRWRMUXNUYPUYSVUAXTYAULUWIUYQUYRUWIXRBCYAUYKYIWNWMWTWICXRXRCFUWICXRWA
        MVDBCXSXRXTXRDCVEVLXSXRDCYHKVOZUNCDXRDXRXSUOOWECXMXRDCXMXRXSWFKZEUXDUXA
        IUWSXMDXSWBMVHVHWKUWRUXAUWJIUWIXSXMDUANUQUWSUWKUVHUWTUWSYBYDHZYDYCHZUWK
        UWSXMXMYBYDFZVUDUWIXSXMYBYDFZUWRVUFUWIYDYBXMXSFZVUGUWIXSCYDYBYBCXMXSVCX
        SCHZSVUHUWIXSCYDYBYBCXMXSUWFUVLUWHUWEUVLUVJUVIUVLUVMUVRXGNEZUWIYBCXRJUV
        BYBCXMJUWMUXFYBCXMXRYLOUWIUVHXSCYBCFUWOCYBCXSUCKZUWFUVMUWHUWEUVMUVJUVIU
        VLUVMUVRXHNEZXSYBYBXSFUWIXSYBWAMUWOVDUWICXSHZVUIUWIVUMUWGUWLUWIVUMGZXSX
        RHZUWGVUNXSXSXSXRFZVUOUWIXSCXSXRFZVUMVUPUWIXSCCDFUXJVUQUWICXSCDUWPUNVUB
        CDXSCXSXRUOOZCXSXSXSXRUMTXSXRXSRKVUMVUOUWGIUWICXSXRUANUQUTZXSCULWSZXSCY
        DYBYBCXMXSVEOZYDYBXMXSUCKZXSXMXMYBYDVRTYBYDXMRKZUWSYDYCYDYDFZYDYDYDYCFV
        UEUWSVUDUVQVVDVVCUWIUVQUWRUWFUVQUWHUVJUWDUVPUVQUSEZEYBYDYDYCYDVSLYDYCYD
        YDYFYDYCYDRWJYBYDYCUALUWIUVHUWRUWOEYBYCCCXSUMLXSDCYCCVSLCYCCDUCKUWIXSXM
        DCYBYDYCCVCUWRSUWQUWIXSXMDCYBYDYCCUWIDXMXSUWFUVCUWHUVJUVCUWEUVAUVBUVCXF
        EEZUDZUWFUVPUWHUVJUWDUVPUVQUREZVVBUWIXMDXMXSYDYCVUCUWIXMXSYDYBFUVQXMXSY
        DYCFUWIYDYBXMXSVVAUBVVEYDYBXMXSYDYCUOOVBZVUKUWIUVMXMCYDCFVULCYDCXMUCKVD
        XSXMDCYBYDYCCVEVLVODCYCCUCKCDCYBCYCUOOZUWIBXTXRYBYCUWIBXTHZVUIVUTUWIVVK
        GZXSCXSJZVUIVVLBXSHZBCXSJZVVMVVLXTXSHZVVNVVLXTXSXTJZVVPUWIBXSXTJVVKVVQU
        WIBCXSXTUYOUWIUYPCXSYAJCXSXTJUWIXTYAUYLVQUYHYAXTCXSVALZVUSYNBXTXSXTVTTX
        TXSWCKVVKVVPVVNIUWIBXTXSUANUQUWIVVOVVKUYOEBXSCXSVTLXSCWCKUTUWIBXRXTWGBX
        TXRWGUWIBXRXTUYBWHBXRXTYOKUWICXSBYBYCVUSUWICXSBUYOVGVVJUWICYDXSYBYCUWIC
        YDHZUWGUWLUWIVVSGZCXMHZXMXRHZUWGVVTYDYDCXMFZVWAUWIUVMVVSVWCVULCYDYDCXMV
        RTCXMYDRKZVVTXMXMXMXRFZVWBVVTVWAXMCXMXRFZVWEVWDUWIVWFVVSUWIDXMXSCDXMXSX
        RWDVWFUWIDXMXSCDXMXSXRVVFVVFDXSDXSFUWIDXSUFMXMXSXMXSFUWIXMXSUFMUWIUUHDC
        DXRFUXHXRDCDUCKVURWEDXMXSCDXMXSXRWFKECXMXMXMXRUMLXMXRXMRKCXMXRUALUTUWIC
        YDXSVUJVGVVJUWIYDYCYDYBVVEUBUHZUHUWICXSXTYBYCVUSUWICXSXTVVRWHVVJVWGUHUH
        UHYBYCYBRKUWIXSXMDYBYDYCVVGVVHVVBVVIVFYBYCXSDYCUELUBXSDYCRKUYEXSDACVALU
        WFUWGGXRCHZUUGUUEUWGVWHUWFCXRULNUWFUUGUWGUXREXRCADVALUWHUWGVPUWFUWGXKMX
        LUIUVNUWCUVTUVNUVSUWBUUFUVNUVRUWAUVJUVNUVRUJUKWOWLKUVTUVJUVRUUFUVJUVRUU
        FXAWPUIWQYCYDYDYBYBQPYDCCXMXSQPYBCCXSXRQPXPUIXTXRBCAQPVIYAXSBDAQPUIDXRC
        DFZUUHUUGXRVWIUUHIXRDXRCDYGXOXRDCDAQXQPVIXSCCDAQP $.
$}

connectivity-between-2
    $p |- ( ( ( -. a = b /\ Bet ( a b c ) ) /\ Bet ( a b d ) ) -> ( Bet ( b c d ) \/ Bet ( b d c ) ) )
    $= ( weq wn wffbetw wa wo simplr anim1i simpr connectivity-between orim12da betw-241 orim12i syl ) ABEFZABCGZHZABDGZHZSACDGZHZUAADCGZHZIBCDGZBDCGZIUB UCUEUDUFUBSUCRSUAJKUBUAUETUALKABCDMNUDUGUFUHABCDOA BDCOPQ $.

${
    connectivity-between-2-d.1 $e |- ( ph -> -. a = b ) $.
    connectivity-between-2-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    connectivity-between-2-d.3 $e |- ( ph -> Bet ( a b d ) ) $.
    connectivity-between-2-d
        $p |- ( ph -> ( Bet ( b c d ) \/ Bet ( b d c ) ) )
        $= ( weq wn wffbetw wa wo jca31 connectivity-between-2 syl ) ABCIJZBCDKZLBCEKZLCDEKCEDKMAQRSFGHNBCDEOP $.
$}

${
    $d ph p $.
    $d a p $.
    $d b p $.
    $d c p $.
    $d d p $.
    connectivity-between-3.1 $e |- ( ph -> Bet ( a b d ) ) $.
    connectivity-between-3.2 $e |- ( ph -> Bet ( a c d ) ) $.
    connectivity-between-3-d
        $p |- ( ph -> ( Bet ( a b c ) \/ Bet ( a c b ) ) )
        $= ( weq wffbetw wo wa ax-predB3 mpan9 olcd wn pointp wex 2pimp3p adantl equcomi con3i ad2antll betw-sym ad2antrl adantr betw-134 syl2anc jca31 connectivity-between-2 syl adantlr exlimddv pm2.61dan ) AECHZBCDIZBDCIZJZAUNKUPUOABDEIZUNUPGECBDLMNAUNOZKE BPIZBPHZOZKZUQPUSVCPQACEEBPRSAVCUQUSAVCKZPBHZOZPBC IZKPBDIZKUQVDVFVGVHVBVFAUTVEVAPBTUAUBVDPBEIZBCEIZV GUTVIAVBEBPUCUDZAVJVCFUEPBCEUFUGVDVIURVHVKAURVCGUE PBDEUFUGUHPBCDUIUJUKULUM $.
$}

connectivity-between-3
    $p |- ( ( Bet ( a b d ) /\ Bet ( a c d ) ) -> ( Bet ( a b c ) \/ Bet ( a c b ) ) )
    $= ( wffbetw wa simpl simpr connectivity-between-3-d ) ABDEZACDEZFABCDJKGJKHI $.

${
    $d a q $.
    segment-construction-2.1 $e |- ( ph -> ( Bet ( b a q ) /\ Cong ( a q a b ) ) ) $.
    segment-construction-2.2 $e |- ( ph -> ( Bet ( q a x ) /\ Cong ( a x c d ) ) ) $.
    segment-construction-2.3 $e |- ( ph -> -. a = b ) $.
    l1-segment-construction-connectivity
        $p |- ( ph -> ( ( Bet ( a b x ) \/ Bet ( a x b ) ) /\ Cong ( a x c d ) ) )
        $= ( wffbetw wo wffcong wa weq wn wi cong-diff2 adantl sylc equcomiv nsyl 2an13 syl2anc betw-sym anim1i syl simpld connectivity-between-2-d an3 syl21anc ) ACDBKCBDKLZGCBKZCBEFMZNZUOULUNNAGCDBACGOZGCOADCGKZ CGCDMZNZCDOPZUPPZHJURUTVAQUQCGCDRSTGCUAUBAGCDKZUMA UQUMNZVBUMNAUSUOVCHIUQURUMUNUCUDUQVBUMDCGUEUFUGUHA UMUNIUHUIIIULUOUMUNUJUK $.
$}

${
    $d a q x $.
    $d b q x $.
    $d c q x $.
    $d d q x $.
    segment-construction-connectivity
        $p |- ( -. a = b -> E. x ( ( Bet ( a b x ) \/ Bet ( a x b ) ) /\ Cong ( a x c d ) ) )
        $= ( pointq wffbetw wffcong wa weq wn wo wex wi ax-A4 pm3.21 anim1d simpr simplr simpll l1-segment-construction-connectivity syl6 eximii 19.37iv expcom exlimiiv ) CBFGBFBCHIZBCJKZBCAGBACGLBADEHZIZAMZNFUHUGUKUHUGIZ UJAFBAGUIIZULUJNAABDEFOUMULUHUMIZUGIZUJUMUHUNUGUMU HPQUOABCDEFUNUGRUHUMUGSUHUMUGTUAUBUCUDUEFBBCCOUF $.
$}

${
    col-transitivity-d.1 $e |- ( ph -> -. p = q ) $.
    col-transitivity-d.3 $e |- ( ph -> Col ( s p q ) ) $.
    col-transitivity-d.4 $e |- ( ph -> Col ( x p q ) ) $.
    $( Deductive form of col-transitivity. $)
    col-transitivity-d
        $p |- ( ph -> Col ( x p s ) )
        $= ( wffcol wffbetw wo col-elim wa weq wn biantrurd anbi1d wi betw-134 adantll betw-sym col-intro-1-d syl anim2i equcomi con3i anim1i connectivity-between-2 orim2i col-intro olcs sylan idd embantd adantld betw-143 adantlll adantrr anabss1 a1d pm2.24d jaodan jad adantrd mp2ani sylan2 a1i sylbid mpan2d an31s betw-243 ancoms col-213 connectivity-between pm2.27 com12 syl2anc sylan2i col-intro-2-d anim12i connectivity-between-3 olcd jaod syl5 mpd ) AECDIZBCEIZGWFECDJZCDEJZDECJZKZKAWGECDLAWHWGWKAWHB CDIZWGHAWHWLMCDNZOZWHMZWLMZWGAWHWOWLAWNWHFPQWPWGRA WLWOBCDJZCDBJZDBCJZKZKZWGBCDLZWOXAMWOCBDJZMZWGRZWO DCBJZMZWGRZWGXDECBJZWGWHXCXIWNECBDSTXIBCEECBUAUBZU CWOWNDCEJZMZXFWGWHXKWNECDUAUDXLXFMDCNZOZXKMZXFMZWG XLXOXFWNXNXKXMWMDCUEUFUGUGXPCEBJZEBCJZKZWGXPXQCBEJ ZKZXSDCEBUHXTXRXQCBEUAUIZUCBCEJZXSWGBCEUJZUKZUCUCU LWOWQXEXHMWGRWTWOWQMZXHWGXEYFXGWGWGWQXFWOBCDUAUDYF WGUMUNUOWOWTMZXEWGXHYGXDWGWGWOWRXDOZWGRWSWOWRMZWGY HYIXIWGWOWRXIYIWNXIWHWHWRWNXIWNECDBUPUQURUSXJUCUTW OWSMXDWGWSXCWODBCUAZUDVAVBYGWGUMVCVDVBVEVFVGVHVIAW IWGWJAWIWLWGHWLAWIXAWGXBAWIWQMZWGRZWIWTMZWGRZWIXAM ZWGRAYKWNWIMZWQMZWGAWIYPWQAWNWIFPZQYQWGRAYQBCEWQWI WNYCBCDEUPVJUBVGVHAWIWSMZWGRZWIWRMZWGRZYNYTAYSCBEI WGYSCBEYSWIXCMXTWSXCWIYJUDXCWIXTCBDEVKVLUCUBCBEVMU CZVGAUUAYPWRMZWGAWIYPWRYRQUUDWGRAUUDXSWGUUDYAXSCDE BVNYBUCYEUCVGVHYMYTUUBMZWGWIWRUUEWGRWSUUAUUBWGYTUU AWGVOUOYSWGUUEUUCUTVBVPVQYOYLYNMZWGWIWQUUFWGRWTYKY LWGYNYKWGVOVDYMYNWGYLYMWGVOUOVBVPVQVRVIAWJWLWGHWJW LMWGRAWLWJXAWGXBWJWQWGWTWJWQMZBCEUUGCEDJZWQMYCWJUU HWQDECUAZUGWQUUHYCBCEDSVLUCUBWJWRWGWSWJWRMUUHWRMZW GWJUUHWRUUIUGUUJBCECEDBVKVSUCWJWSMZYCXSKWGUUKXSYCU UKYAXSUUKUUHXCMYAWJUUHWSXCUUIYJVTCEBDWAUCYBUCWBYDU CVBVBVFVGVIWCWCWDWE $.
$}

${
    $( A line is uniquely determined by any two (distinct) points incident to it. Theorem 6.16 of [SST]. $)
    col-transitivity
        $p |- ( ( -. p = q /\ ( Col ( s p q ) /\ Col ( x p q ) ) ) -> Col ( x p s ) )
        $= ( weq wn wffcol wa simpl simprl simprr col-transitivity-d ) BCEFZDBCGZABCGZHZHABCDMPIMNOJMNOKL $.
$}

${
    $( A transititivity relation for the 'Col' predicate. $)
    col-transitivity2
        $p |- ( ( -. p = q /\ ( Col ( p q a ) /\ Col ( p q b ) ) ) -> Col ( p a b ) )
        $= ( weq wn wffcol wa col-312 anim12ci anim2i col-transitivity col-213 3syl ) CDEFZCDAGZCDBGZHZHOBCDGZACDGZHZHACBGCABGRUAOPTQSCD AICDBIJKACDBLACBMN $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Segment Comparison
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare Le Lt Ge Gt symbol $)
$c Le Ge Lt Gt $.

$( Extend wff notation to include Less Than $)
wfflt $a wff ( a b Lt c d ) $.

$( Extend wff notation to include Less Than or Equal $)
wffle $a wff ( a b Le c d ) $.

$( Extend wff notation to include Greater Than $)
wffgt $a wff ( a b Gt c d ) $.

$( Extend wff notation to include Greater Than or Equal $)
wffge $a wff ( a b Ge c d ) $.

${
$d a y $.
$d b y $.
$d c y $.
$d d y $.
df-le $a |- ( ( a b Le c d ) <-> E. y ( Bet ( c y d ) /\ Cong ( a b c y ) ) ) $.
$}

df-ge $a |- ( ( a b Ge c d ) <-> ( c d Le a b ) ) $.

df-lt $a |- ( ( a b Lt c d ) <-> ( ( a b Le c d ) /\ -. Cong ( a b c d ) ) ) $.

df-gt $a |- ( ( a b Gt c d ) <-> ( c d Lt a b ) ) $.

${
    $d x y $.
    $d a y $.
    $d b y $.
    $d c y $.
    $d d y $.
    $( If a wff is true, it is true for at least one instance. For use with 'Less Than or Equal' predicate. $)
    exist-lemma-le
        $p |- ( ( Bet ( c x d ) /\ Cong ( a b c x ) ) -> E. y ( Bet ( c y d ) /\ Cong ( a b c y ) ) )
        $= ( wffbetw wffcong wa weq wi ax6evr ax-predB2 ax-predC4 anim12d eximii 19.37iv ) EAFGZCDEAHZIZEBFGZCDEBHZIZBABJZTUCKBBALUDRUASUBABE FMABCDENOPQ $.
$}

${
    $d x y $.
    $d a y $.
    $d b y $.
    $d c y $.
    $d d y $.
    $( If a wff is true, it is true for at least one instance. For use with 'Less Than or Equal' predicate alt definition. $)
    exist-lemma-le2
        $p |- ( ( Bet ( a b x ) /\ Cong ( a x c d ) ) -> E. y ( Bet ( a b y ) /\ Cong ( a y c d ) ) )
        $= ( wffbetw wffcong wa weq wi ax6evr ax-predB3 ax-predC2 anim12d eximii 19.37iv ) CDAGZCAEFHZIZCDBGZCBEFHZIZBABJZTUCKBBALUDRUASUBABC DMABCEFNOPQ $.
$}

${
    $d a x y $.
    $d b x y $.
    $d c x y $.
    $d d x y $.
    l1-le-def2
        $p |- ( ( a b Le c d ) -> E. x ( Bet ( a b x ) /\ Cong ( a x c d ) ) )
        $= ( wffle vy wffbetw wffcong wa wex df-le biimpi wffcong3 wffcol id col-intro-1-d cong-sym anim12i col-seg-div syl simpl biantrurd exbidv mpbid betw-preserved cong3-elim3 adantl cong-sym-d jca eximi exlimiv ) BCDEFZDGEHZBCDGIZJZGKZBCAHZBADEIZJZAKZUMUQGBCDELMU PVAGUPUNDGEBCANZJZAKZVAUPVBAKZVDUPDGEOZDGBCIZJVEUN VFUOVGUNDGEUNPQBCDGRSDGEBCATUAUPVBVCAUPUNVBUNUOUBU CUDUEVCUTAVCURUSDGEBCAUFVCDEBAVBDEBAIUNDGEBCAUGUHU IUJUKUAULUA $.
$}

${
    $d a x y $.
    $d b x y $.
    $d c x y $.
    $d d x y $.
    $( An alternate definition for the 'Less than or Equal to' predicate. Theorem 5.5 of [SST] $)
    le-def2
        $p |- ( ( a b Le c d ) <-> E. x ( Bet ( a b x ) /\ Cong ( a x c d ) ) )
        $= ( wffle wffbetw wffcong wa wex l1-le-def2 vy wffcong3 cong-seg-div ancoms cong3-elim1 anim2i eximi syl df-le sylibr exlimiv impbii ) BCDEFZBCAGZBADEHZIZAJABCDEKUGUDAUGDLEGZBCDLHZIZLJZ UDUGUHBCADLEMZIZLJZUKUFUEUNBCADLENOUMUJLULUIUHBCAD LEPQRSLBCDETUAUBUC $.
$}

${
    $d x y $.
    $d a y $.
    $d b y $.
    $d c y $.
    $d d y $.
    le-intro.1 $e |- ( ph -> Bet ( c x d ) ) $.
    le-intro.2 $e |- ( ph -> Cong ( a b c x ) ) $.
    $( Introduces the 'Less Than or Equal to' predicate. $)
    le-intro
        $p |- ( ph -> ( a b Le c d ) )
        $= ( vy wffbetw wffcong wa wex wffle jca exist-lemma-le syl df-le sylibr ) AEIFJCDEIKLIMZCDEFNAEBFJZCDEBKZLTAUAUBGHOBICDEFPQI CDEFRS $.
$}

${
    $d x y $.
    $d a y $.
    $d b y $.
    $d c y $.
    $d d y $.
    le-intro2.1 $e |- ( ph -> Bet ( a b x ) ) $.
    le-intro2.2 $e |- ( ph -> Cong ( a x c d ) ) $.
    $( Introduces the 'Less Than or Equal to' predicate from alt definition. $)
    le-intro2
        $p |- ( ph -> ( a b Le c d ) )
        $= ( vy wffbetw wffcong wa wex wffle jca exist-lemma-le2 syl le-def2 sylibr ) ACDIJCIEFKLIMZCDEFNACDBJZCBEFKZLTAUAUBGHOBICDEFPQI CDEFRS $.
$}

${
    $d a y $.
    $d b y $.
    $d c y $.
    $d d y $.
    $( The Left Hand Side of the 'Less Than or Equal to' predicate commutes. $)
    le-LHS
        $p |- ( ( a b Le c d ) -> ( b a Le c d ) )
        $= ( vy wffbetw wffcong wa wex wffle cong-lhs anim2i eximi df-le 3imtr4i ) CEDFZABCEGZHZEIPBACEGZHZEIABCDJBACDJRTEQSPABCEKLME ABCDNEBACDNO $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( The Right Hand Side of the 'Less Than or Equal to' predicate commutes. $)
    le-RHS
        $p |- ( ( a b Le c d ) -> ( a b Le d c ) )
        $= ( vx wffbetw wffcong wa wex wffle cong-rhs anim2i eximi le-def2 3imtr4i ) ABEFZAECDGZHZEIPAEDCGZHZEIABCDJABDCJRTEQSPAECDKLME ABCDNEABDCNO $.
$}

${
    $d e x $.
    $d f x $.
    $d a y $.
    $d b y $.
    $d c y $.
    $d d y $.
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $d e y $.
    $d f y $.
    $d ph x y $.
    $d g x y $.
    $d h x y $.
    cong-preserves-le.1 $e |- ( ph -> ( a b Le c d ) ) $.
    cong-preserves-le.2 $e |- ( ph -> Cong ( a b e f ) ) $.
    cong-preserves-le.3 $e |- ( ph -> Cong ( c d g h ) ) $.
    $( Congruence of two segments preserves the 'Less than or Equal to' predicate. Theorem 5.6 of [SST] $)
    cong-preserves-le-d
        $p |- ( ph -> ( e f Le g h ) )
        $= ( vx vy wffbetw wffcong wa wex wffle df-le biimpi syl nfv nfe1 adantr wffcong3 simprl cong-seg-div-d cong3-elim1 anim2i a1i eximdv ad2antrr mpd simplrr simprr jca cong-trans ax-A2 syl2anc 19.8ad exlimdd sylibr wi exlimddv ) AHMIOZFGHMPZQZMRZFGHISADNEOZBCDNPZQZVINABCDESZVLNRZJVMVNNBCDETUAUBAVLQZVFDNHMPZQZVIMVOMUCVHMUDVOVFDNEHMIUFZQZMRVQMRVODNEHMIADEHIPVLLUEAVJVKUGUHVOVSVQMVSVQVDVOVRVPVFDNEHMIUIUJUKULUNVOVQQZVHMVTVFVGVOVFVPUGVTBCFGPZBCHMPZVGAWAVLVQKUMVTVKVPQWBVTVKVPAVJVKVQUOVOVFVPUPUQBCDNHMURUBBCFGHMUSUTUQVAVBVEMFGHITVC $.
$}

${
    $d a y $.
    $d b y $.
    $( The 'Less than or Equal to' predicate is reflexive. Theorem 5.7 of [SST] $)
    le-reflexivity
        $p |- ( a b Le a b )
        $= ( vy wffbetw wffcong wa wex wffle weq ax6evr betw-id ax-predB2 mpi cong-ref ax-predC4 jca eximii df-le biimpri ax-mp ) ACBDZABACEZFZCGZABABHZBCIZUCCCBJUFUAUBUFABBDUAABKB CABLMUFABABEUBABNBCABAOMPQUEUDCABABRST $.
$}

${
    $d c x $.
    $d d x $.
    $d c y z $.
    $d d y z $.
    $d ph x y z $.
    $d a x y z $.
    $d b x y z $.
    $d e x y z $.
    $d f x y z $.
    le-transitivity.1 $e |- ( ph -> ( a b Le c d ) ) $.
    le-transitivity.2 $e |- ( ph -> ( c d Le e f ) ) $.
    $( The 'Less than or Equal to' predicate is transitive. Theorem 5.8 of [SST] $)
    le-transitivity
        $p |- ( ph -> ( a b Le e f ) )
        $= ( vz wffbetw wffcong wa wex wffle vx df-le biimpi syl vy adantr nfv nfe1 wffcong3 simprr simplrl cong-seg-div-d cong3-elim1 anim2i eximi simprl jca betw-243 simplrr anassrs cong-trans-d 19.8ad exlimdd exlimddv sylibr ) AFJGKZBCFJLZMZJNZBCFGOADPEKZBCDPLZMZVDPABCDEOZVGPN ZHVHVIPBCDEQRSAVGMZFTGKZDEFTLZMZVDTVJDEFGOZVMTNZAV NVGIUAVNVOTDEFGQRSVJVMMZFJTKZDPFJLZMZVDJVPJUBVCJUC VPVQDPEFJTUDZMZJNVSJNVPDPEFJTVJVKVLUEAVEVFVMUFUGWA VSJVTVRVQDPEFJTUHUIUJSVPVSMZVCJWBVAVBWBVQVKMVAWBVQ VKVPVQVRUKVJVKVLVSUFULFJTGUMSWBBCDPFJVJVMVSVFAVEVF VMVSMUNUOVPVQVRUEUPULUQURUSUSJBCFGQUT $.
$}

${
    $d ph z $.
    $d x z $.
    $d y z $.
    $d a z $.
    $d b z $.
    $d c z $.
    $d d z $.
    le-antisymmetry.3 $e |- ( ph -> ( Bet ( c y d ) /\ Cong ( a b c y ) ) ) $.
    le-antisymmetry.4 $e |- ( ph -> ( Bet ( a x b ) /\ Cong ( c d a x ) ) ) $.
    l1-le-antisymmetry
        $p |- ( ph -> Cong ( a b c d ) )
        $= ( vz wffbetw wffcong wa wffcong3 wex simprd simpld cong-seg-div-d cong3-elim1 anim2i eximi syl weq simpll sylan simprl betw-243-d cong-sym ad2antll simplr cong-sym-d cong-trans-d betw-cong-equivalence ax-predB2 sylc jca betw-equality equcomd adantr ax-predC4 exlimddv ) AFJCKZDBFJLZMZDEFGLZJAVBDBEFJCNZMZJOVDJOADBEFJCAFC GKZDEFCLZHPZADBEKZFGDBLZIQRVGVDJVFVCVBDBEFJCSTUAUB AVDMZCGUCVIVEVMGCVMFGCKZVHMGCUCVMVNVHVMJGUCVBVNVMF JGVMFJCGAVHVIMVDVHHVHVIVDUDUEZAVBVCUFZUGVMFJDBFGVC FJDBLAVBDBFJUHUIVMFGDBAVKVLMVDVLIVKVLVDUJUEUKULUMV PJGFCUNUOVOUPFGCUQUBURAVIVDVJUSCGDEFUTUOVA $.
$}

${
    $d ph x y $.
    $d a x y $.
    $d b x y $.
    $d c x y $.
    $d d x y $.
    le-antisymmetry.1 $e |- ( ph -> ( a b Le c d ) ) $.
    le-antisymmetry.2 $e |- ( ph -> ( c d Le a b ) ) $.
    $( The 'Less than or Equal to' predicate is anti-symmetric. Theorem 5.9 of [SST] $)
    le-antisymmetry
        $p |- ( ph -> Cong ( a b c d ) )
        $= ( vy wffbetw wffcong wa wffle wex df-le biimpi syl vx adantr simplr simpr l1-le-antisymmetry exlimddv ) ADHEIBCDHJKZBCDEJZHABCDELZUCHMZFUEUFHBCDENOPAUCKZB QCIDEBQJKZUDQUGDEBCLZUHQMZAUIUCGRUIUJQDEBCNOPUGUHK QHBCDEAUCUHSUGUHTUAUBUB $.
$}

${
    $d a y $.
    $d d y $.
    $d c y $.
    $( The null segment is Less than or Equal to every segment. Theorem 5.11 of [SST]. $)
    le-nullsegment
        $p |- ( a a Le c d )
        $= ( wffle vy wffbetw wffcong wa wex weq ax6evr betw-id2 cong-nullseg pm3.2i ax-predB2 ax-predC4 anim12d mpi eximii df-le mpbir ) AABCDBECFZAABEGZHZEIBEJZUDEEBKUEBBCFZAABBGZHUDUFUG BCLABMNUEUFUBUGUCBEBCOBEAABPQRSEAABCTUA $.
$}

${
    $d c y $.
    $d d y $.
    $d a x $.
    $d a y $.
    $d b x $.
    $d b y $.
    $d c x $.
    $d d x $.
    $( The Trichotomy law for 'Less than or Equal to' predicate . Theorem 5.10 of [SST]. $)
    le-cases
        $p |- ( ( a b Le c d ) \/ ( c d Le a b ) )
        $= ( weq wffle wo vy wffbetw wffcong wa wex le-nullsegment df-le biimpi ax-mp ax-predC2 anim2d eximdv mpi biimpri syl orcd wn vx segment-construction-connectivity andir exbii sylib 19.43 le-def2 cong-sym anim2i eximi orim12i pm2.61i ) ABEZABCDFZCDABFZGZUQURUSUQCHDIZABCHJZKZHLZURUQVAAA CHJZKZHLZVDAACDFZVGACDMVHVGHAACDNOPUQVFVCHUQVEVBVA ABACHQRSTURVDHABCDNUAUBUCUQUDZABUEIZAUECDJZKZUELZA UEBIZVKKZUELZGZUTVIVLVOGZUELZVQVIVJVNGVKKZUELVSUEA BCDUFVTVRUEVJVNVKUGUHUIVLVOUEUJUIVMURVPUSURVMUEABC DUKUAVPVNCDAUEJZKZUELZUSVOWBUEVKWAVNAUECDULUMUNUSW CUECDABNUAUBUOUBUP $.
$}

${
    l1-le-betw.2 $e |- ( ph -> Bet ( a b c ) ) $.
    l1-le-betw
        $p |- ( ph -> ( ( a b Le a c ) /\ ( b c Le a c ) ) )
        $= ( wffle wffcong cong-ref a1i le-intro betw-sym-d le-intro2 le-LHS syl le-RHS jca ) ABCBDFCDBDFZACBCBDEBCBCGABCHIJACDDBFZQADCDBFRABDCD BABCDEKDBDBGADBHILDCDBMNCDDBONP $.
$}

${
    l2-le-betw.1 $e |- ( ph -> Col ( a b c ) ) $.
    l2-le-betw.2 $e |- ( ph -> ( a b Le a c ) ) $.
    l2-le-betw.3 $e |- ( ph -> ( b c Le a c ) ) $.
    l2-le-betw
        $p |- ( ph -> Bet ( a b c ) )
        $= ( wffbetw wo simpr wa weq betw-sym-d wffcong wffle adantr le-LHS syl le-RHS id l1-le-betw adantl simprd le-antisymmetry cong-4321 betw-cong-equivalence betw-id ax-predB2 mpisyl simpld cong-sym-d cong-2143-d jaodan wffcol col-elim mpjaodan ) ABCDHZUQCDBHZDBCHZIZAUQJAURUQUSAURKZDCLBDDHUQVABDC VACDBAURJMVACBDBNBDBCNVACBDBVACBBDOZCBDBOVABCBDOZV BAVCURFPBCBDQRCBBDSRVACDCBOZDBCBOZURVDVEKAURCDBURT UAUBUCUDCBDBUERUFBDUGDCBDUHUIAUSKZDCBVFBCLDBBHDCBH VFDBCAUSJVFBDCDVFCDBDVFCDBDACDBDOUSGPVFBDDCOZBDCDO VFDBDCOZVGVFVHBCDCOZUSVHVIKAUSDBCUSTUAUBUJDBDCQRBD DCSRUDUKULUFDBUGBCDBUHUIMUMABCDUNUQUTIEBCDUORUP $.
$}

${
    le-betw.1 $e |- ( ph -> Col ( a b c ) ) $.
    le-betw-d
        $p |- ( ph -> ( Bet ( a b c ) <-> ( ( a b Le a c ) /\ ( b c Le a c ) ) ) )
        $= ( wffbetw wffle wa id l1-le-betw wffcol adantr simprl simprr l2-le-betw ex impbid2 ) ABCDFZBCBDGZCDBDGZHZRBCDRIJAUARAUAHBCDABCDKUAELAST MASTNOPQ $.
$}

le-betw
    $p |- ( Col ( a b c ) -> ( Bet ( a b c ) <-> ( ( a b Le a c ) /\ ( b c Le a c ) ) ) )
    $= ( wffcol id le-betw-d ) ABCDZABCGEF $.

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Rays
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare Ray symbol $)
$c Ray $.

$( Extend wff notation to include Ray $)
wffray $a wff Ray ( p a b ) $.

$( Definition of a Ray $)

df-ray $a |- ( Ray ( p a b ) <-> ( ( -. a = p /\ -. b = p ) /\ ( Bet ( p a b ) \/ Bet ( p b a ) ) ) ) $.

pred-ray-1
    $p |- ( x = y -> ( Ray ( x a b ) -> Ray ( y a b ) ) )
    $= ( weq wn wa wffbetw wo wffray equeuclr con3d anim12d ax-predB1 orim12d df-ray 3imtr4g ) ABEZCAEZFZDAEZFZGZACDHZADCHZIZGCBEZFZDBEZFZGZBCDHZ BDCHZIZGCDAJCDBJRUCUKUFUNRTUHUBUJRUGSACBKLRUIUAADB KLMRUDULUEUMABCDNABDCNOMCDAPCDBPQ $.

pred-ray-2
    $p |- ( x = y -> ( Ray ( p x b ) -> Ray ( p y b ) ) )
    $= ( weq wn wa wffbetw wo wffray equtr con3d anim1d ax-predB2 ax-predB3 orim12d anim12d df-ray 3imtr4g ) ABEZADEZFZCDEFZGZDACHZDCAHZIZGBDEZFZUCGZDBCHZDCBHZ IZGACDJBCDJTUDUJUGUMTUBUIUCTUHUAABDKLMTUEUKUFULABD CNABDCOPQACDRBCDRS $.

pred-ray-3
    $p |- ( x = y -> ( Ray ( p a x ) -> Ray ( p a y ) ) )
    $= ( weq wn wa wffbetw wo wffray equtr con3d anim2d ax-predB3 ax-predB2 orim12d anim12d df-ray 3imtr4g ) ABEZCDEFZADEZFZGZDCAHZDACHZIZGUABDEZFZGZDCBHZDBCHZ IZGCADJCBDJTUDUJUGUMTUCUIUATUHUBABDKLMTUEUKUFULABD CNABDCOPQCADRCBDRS $.

df-ray-outro
    $p |- ( Ray ( p a b ) -> ( ( -. a = p /\ -. b = p ) /\ ( Bet ( p a b ) \/ Bet ( p b a ) ) ) )
    $= ( wffray weq wn wa wffbetw wo df-ray biimpi ) ABCDACEFBCEFGCABHCBAHIGABCJK $.

df-ray-outro1
    $p |- ( Ray ( p a b ) -> -. a = p )
    $= ( wffray weq wn wffbetw wo df-ray-outro simplld ) ABCDACEFBCEFCABGCBAGHABCIJ $.

df-ray-outro2
    $p |- ( Ray ( p a b ) -> -. b = p )
    $= ( wffray weq wn wffbetw wo df-ray-outro simplrd ) ABCDACEFBCEFCABGCBAGHABCIJ $.

df-ray-outro3
    $p |- ( Ray ( p a b ) -> ( Bet ( p a b ) \/ Bet ( p b a ) ) )
    $= ( wffray weq wn wa wffbetw wo df-ray-outro simprd ) ABCDACEFBCEFGCABHCBAHIABCJK $.

df-ray-intro
    $p |- ( ( ( -. a = p /\ -. b = p ) /\ ( Bet ( p a b ) \/ Bet ( p b a ) ) ) -> Ray ( p a b ) )
    $= ( wffray weq wn wa wffbetw wo df-ray biimpri ) ABCDACEFBCEFGCABHCBAHIGABCJK $.

${
    df-ray-intro-d.1 $e |- ( ph -> -. a = p ) $.
    df-ray-intro-d.2 $e |- ( ph -> -. b = p ) $.
    df-ray-intro-d.3 $e |- ( ph -> ( Bet ( p a b ) \/ Bet ( p b a ) ) ) $.
    df-ray-intro-d
        $p |- ( ph -> Ray ( p a b ) )
        $= ( weq wn wffbetw wo wffray df-ray-intro syl21anc ) ABDHICDHIDBCJDCBJKBCDLEFGBCDMN $.
$}

$( Belonging to the same ray is an equivalence relation  $)

ray-reflexivity
    $p |- ( -. a = p -> Ray ( p a a ) )
    $= ( weq wn id wffbetw betw-id a1i orcd df-ray-intro-d ) ABCDZAABKEZLKBAAFZMMKBAGHIJ $.

ray-symmetric
    $p |- ( Ray ( p a b ) -> Ray ( p b a ) )
    $= ( wffray df-ray-outro2 df-ray-outro1 wffbetw df-ray-outro3 orcomd df-ray-intro-d ) ABCDZBACABCEABCFKCABGCBAGABCHIJ $.

ray-transitivity
    $p |- ( ( Ray ( p a b ) /\ Ray ( p b c ) ) -> Ray ( p a c ) )
    $= ( wffray wa weq wn df-ray-outro1 adantr df-ray-outro2 adantl wffbetw wo df-ray-outro3 anim12i wi betw-243 orcd a1i equcomi nsyl biantrurd connectivity-between anasss biimtrdi connectivity-between-3 ancoms olcd ccased mpd df-ray-intro-d ) ABDEZBCDEZFZACDUMADGHUNABDIJUNCDGHUMBCDKLUODABMZDB AMZNZDBCMZDCBMZNZFZDACMZDCAMZNZUMURUNVAABDOBCDOPUN VBVEQUMUNUPUSUQUTVEUPUSFZVEQUNVFVCVDDABCRSTUNUQUSF ZDBGZHZVGFVEUNVIVGUNBDGVHBCDIDBUAUBUCVIUQUSVEDBACU DUEUFUPUTFVEQUNDACBUGTUQUTFZVEQUNVJVDVCUTUQVDDCBAR UHUITUJLUKUL $.

${
    betw-implies-ray-d.1 $e |- ( ph -> -. a = b ) $.
    betw-implies-ray-d.2 $e |- ( ph -> Bet ( a b c ) ) $.
    $( Betweenness implies the latter two points are a Ray with an origin at the preceding point. $)
    betw-implies-ray-d
        $p |- ( ph -> Ray ( a b c ) )
        $= ( weq wn wffbetw wo wffray equcomi nsyl ax-predB3 syl5com ax-A6 syl6 mtod orcd df-ray-intro syl21anc ) ACBGZHDBGZHBCDIZBDCIZJCDBKABCGZUBECBLMAUCUFEAUCBCB IZUFAUDUCUGFDBBCNOBCPQRAUDUEFSCDBTUA $.
$}

betw-implies-ray
    $p |- ( ( -. a = b /\ Bet ( a b c ) ) -> Ray ( a b c ) )
    $= ( weq wn wffbetw wa simpl simpr betw-implies-ray-d ) ABDEZABCFZGABCKLHKLIJ $.

${
    ray-col-d.1 $e |- ( ph -> Ray ( a b c ) ) $.
    ray-col-d
        $p |- ( ph -> Col ( a b c ) )
        $= ( wffbetw wo wffcol wffray df-ray-outro3 syl betw-sym orcd orim2i col-intro ) ABCDFZCDBFZDBCFZGZGZBCDHAPBDCFZGZTACDBIUBECDBJKUAS PUAQRBDCLMNKBCDOK $.
$}

${
    betw-implies-betw-ray-d.1 $e |- ( ph -> -. a = p ) $.
    betw-implies-betw-ray-d.2 $e |- ( ph -> -. b = p ) $.
    betw-implies-betw-ray-d.3 $e |- ( ph -> -. c = p ) $.
    betw-implies-betw-ray-d.4 $e |- ( ph -> Bet ( a p c ) ) $.
    betw-implies-betw-ray-d
        $p |- ( ph -> ( Bet ( b p c ) <-> Ray ( p a b ) ) )
        $= ( wffbetw wffray betw-sym wa weq wn adantr wo wi betw-sym-d connectivity-between-2 expl syl expd mpd imp df-ray-intro-d ex syl5 df-ray-outro3 adantl equcomi nsyl betw-143 expcom syl6 betw-241 a1i jaod impbid ) ACEDJZBCEKZUTDECJZAVACEDLAVBVAAVBMBCEABENZOZVBFPAC ENOVBGPAVBEBCJZECBJZQZADEBJZVBVGRABEDISZAVHVBVGADE NOZVHVBMVGRHVJVHVBVGDEBCTUAUBUCUDUEUFUGUHAVAUTAVAM ZVGUTVAVGABCEUIUJVKVEUTVFVKVEVBUTVKVHVEVBRAVHVAVIP VKVHVEVBVKEBNZOZVHVEMZVBRVKVCVLAVDVAFPEBUKULVNVMVB DEBCUMUNUBUCUDDECLUOVFBCEJZVKUTECBLVKBEDJZVOUTRZAV PVAIPVPVQRVKVOVPUTBCEDUPUNUQUDUHURUDUGUS $.
$}

${
    $( Theorem 6.2 of [SST]. $)
    betw-implies-betw-ray
        $p |- ( ( ( ( -. a = p /\ -. b = p ) /\ -. c = p ) /\ Bet ( a p c ) ) -> ( Bet ( b p c ) <-> Ray ( p a b ) ) )
        $= ( weq wn wa wffbetw simplll simpllr simplr simpr betw-implies-betw-ray-d ) ADEFZBDEFZGZCDEFZGZADCHZGABCDNOQSINOQSJPQSKRSLM $.
$}

${
    $d a c $.
    $d b c $.
    $d c p $.
    l1-ray-definition-point.1 $e |- ( ph -> -. a = p ) $.
    l1-ray-definition-point.2 $e |- ( ph -> -. b = p ) $.
    l1-ray-definition-point.3 $e |- ( ph -> E. c ( ( -. c = p /\ Bet ( a p c ) ) /\ Bet ( b p c ) ) ) $.
    $( A lemma for ray-definition-point. Shows the reverse direction of the bi-implication. $)
    l1-ray-definition-point
        $p |- ( ph -> Ray ( p a b ) )
        $= ( wffbetw wo wex weq wn wa betw-sym anim2i anim1i eximi syl connectivity-between-2 ax5e df-ray-intro-d ) ABCEFGAEBCIECBIJZDKZUCADELMZDEBIZNZDECIZNZDKZUDAUG CEDIZNZDKZUJAUEBEDIZNZUKNZDKUMHUPULDUOUGUKUNUFUEBE DOPQRSULUIDUKUHUGCEDOPRSUIUCDDEBCTRSUCDUASUB $.
$}

${
    $d ph c $.
    $d a c $.
    $d c p $.
    l2-ray-definition-point.1 $e |- ( ph -> Ray ( p a b ) ) $.
    $( A lemma for ray-definition-point. Shows the forward direction of the bi-implication. $)
    l2-ray-definition-point
        $p |- ( ph -> ( ( -. a = p /\ -. b = p ) /\ E. c ( ( -. c = p /\ Bet ( a p c ) ) /\ Bet ( b p c ) ) ) )
        $= ( weq wn wffbetw wa wex wffray df-ray-outro1 syl df-ray-outro2 nfv nfe1 wi 2pimp3p a1i mpd equcomi con3i anim2i eximi simprr simprl jca wo betw-sym-d df-ray-outro3 adantr nsyl jca31 betw-143 3adant2 3expib betw-134 a1d jaodan anabsi5 19.8ad exlimdd ) ABEGZHZCEGHZDEGZHZBEDIZJZCEDIZJZDKZABCELZVEFBCEMNZ AVNVFFBCEONAVIVHJZVMDADPVLDQAVIEDGZHZJZDKZVPDKAVEV TVOVEVTRAEBBEDSTUAVSVPDVRVHVIVGVQDEUBUCUDUENAVPJZV LDWAVJVKWAVHVIAVIVHUFAVIVHUGZUHWADECWADEBIZEBCIZEC BIZUIZJZEBGZHZJZDECIZWAWCWFWIWABEDWBUJAWFVPAVNWFFB CEUKNULWAVDWHAVEVPVOULEBUBUMUNWGWIWKWCWDWJWKRWEWCW DJZWGWIWKWLWIWKWGDEBCUOUPUQWCWEJWKWJDECBURUSUTVANU JUHVBVCUN $.
$}

${
    $d a c $.
    $d b c $.
    $d c p $.
    $( Alternative definition of the 'Ray' predicate obtained by asserting the existence of a point. Theorem 6.3 of [SST]. $)
    ray-definition-point
        $p |- ( Ray ( p a b ) <-> ( ( -. a = p /\ -. b = p ) /\ E. c ( ( -. c = p /\ Bet ( a p c ) ) /\ Bet ( b p c ) ) ) )
        $= ( wffray weq wn wa wffbetw wex id l2-ray-definition-point simpll simplr simpr l1-ray-definition-point impbii ) ABDEZADFGZBDFGZHZCDFGADCIHBDCIHCJZHZRABCDRKLUCABCD STUBMSTUBNUAUBOPQ $.
$}

${
    $d ph q r $.
    $d a q r $.
    $d b q r $.
    $d c q r $.
    $d d q r $.
    $d e q r $.
    $d f q r $.
    $d a2 q r $.
    $d d2 q r $.
    ray-cong-d.1 $e |- ( ph -> Ray ( b a a2 ) ) $.
    ray-cong-d.2 $e |- ( ph -> Ray ( e d d2 ) ) $.
    ray-cong-d.3 $e |- ( ph -> Cong ( b a e d ) ) $.
    ray-cong-d.4 $e |- ( ph -> Cong ( b a2 e d2 ) ) $.
    ray-cong-d.5 $e |- ( ph -> Cong ( b c e f ) ) $.
    ray-cong-d.6 $e |- ( ph -> Cong ( a c d f ) ) $.
    $( Moving two points along their rays by matching distances preserves congruence to a third point. Step in the proof of Theorems 11.3 and 11.4 of [SST]. ( Proved by Claude Opus 5.6 ) $)
    ray-cong-d
        $p |- ( ph -> Cong ( a2 c d2 f ) )
        $= ( pointq weq wn wffbetw wa wffcong wex wffray ray-definition-point sylib
          simprd pointr ax-A4 a1i simpr adantr betw-sym-d df-ray-outro1 syl
          df-ray-outro2 cong-4321-d simpld cong-diff-d betw-implies-betw-ray-d
          mpbird jca cong-2143-d cong-sym-d ax-A5 exlimddv )
          APCQRZBCPSZTZHCPSZTZHDIGUAZPABCQRZHCQRTZVJPUBZABHCUCZVMVNTJBHPCUDUEUFAVJTZ
          EFUGSZFUGCPUAZTZVKUGVSUGUBVPUGFCPEUHUIVPVSTZPCHSZUGFISZTZPCUGFUAZTZCHFIUAZ
          TZPDUGGUAZTZCDFGUAZTZVFTVKVTWKVFVTWIWJVTWGWHVTWEWFVTWCWDVTWAWBVTHCPVPVIVSV
          PVHVIAVJUJZUFUKULVTIFUGVTIFUGSEIFUCZVPWMVSAWMVJKUKUKVTEIUGFVPEFQRZVSAWNVJA
          WMWNKEIFUMUNUKUKVPIFQRZVSAWOVJAWMWOKEIFUOUNUKUKVTPCUGFVTFUGCPVTVQVRVPVSUJZ
          UFZUPZVPVFVSVPVFVGVPVHVIWLUQZUQUKZURVTVQVRWPUQZUSUTULVAWRVAVPWFVSAWFVJMUKU
          KVAVTVGVQTZBCEFUAZTZCPFUGUAZTZBDEGUAZTZWJTZVLTWHVTXIVLVTXHWJVTXFXGVTXDXEVT
          XBXCVTVGVQVPVGVSVPVFVGWSUFUKXAVAVTCBFEVPCBFEUAZVSAXJVJLUKUKVBVAVTFUGCPWQVC
          VAVPXGVSAXGVJOUKUKVAVPWJVSAWJVJNUKUKZVAVPVLVSAVLVJAVOVLJBHCUMUNUKUKVABCPDE
          FUGGVDUNVAXKVAWTVAPCHDUGFIGVDUNVEVE $.
$}

$( Declare IntersectAt symbol $)
$c IntersectAt $.

$( Extend wff notation to include IntersectAt $)
wffintersectat $a wff IntersectAt ( a b c d x ) $.

${
    $d a p $.
    $d b p $.
    $d c p $.
    $d d p $.
    $d x p $.
    $( Two lines 'ab' and 'cd' intersect at 'x'. $)
    df-intersectat $a |- ( IntersectAt ( a b c d x ) <-> ( ( E. p ( Col ( p a b ) /\ -. Col ( p c d ) ) /\ Col ( x a b ) ) /\ Col ( x c d ) ) )  $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Midpoint
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare Midpoint symbol $)
$c Mid $.

$( Extend wff notation to include Mid $)
wffmid $a wff Mid ( a m b ) $.

$( Definition of a Midpoint $)

df-mid $a |- ( Mid ( a m b ) <-> ( Bet ( a m b ) /\ Cong ( m a m b ) ) ) $.

predM1
    $p |- ( x = y -> ( Mid ( x m b ) -> Mid ( y m b ) ) )
    $= ( weq wffbetw wffcong wa wffmid ax-predB1 ax-predC2 anim12d df-mid 3imtr4g ) ABEZADCFZDADCGZHBDCFZDBDCGZHACDIBCDIOPRQSABDCJABDD CKLACDMBCDMN $.

predM2
    $p |- ( x = y -> ( Mid ( a x b ) -> Mid ( a y b ) ) )
    $= ( weq wffbetw wffcong wa wffmid ax-predB2 ax-predC1 ax-predC3 syld anim12d df-mid 3imtr4g ) ABEZCADFZACADGZHCBDFZBCBDGZHCDAICDBIQRTSUAABCDJQSB CADGUAABCADKABBCDLMNCDAOCDBOP $.

predM3
    $p |- ( x = y -> ( Mid ( a m x ) -> Mid ( a m y ) ) )
    $= ( weq wffbetw wffcong wa wffmid ax-predB3 ax-predC4 anim12d df-mid 3imtr4g ) ABEZCDAFZDCDAGZHCDBFZDCDBGZHCADICBDIOPRQSABCDJABDC DKLCADMCBDMN $.

df-mid-outro
    $p |- ( Mid ( a m b ) -> ( Bet ( a m b ) /\ Cong ( m a m b ) ) )
    $= ( wffmid wffbetw wffcong wa df-mid biimpi ) ABCDACBECACBFGABCHI $.

df-mid-outro-cong-sym
    $p |- ( Mid ( a m b ) -> ( Bet ( a m b ) /\ Cong ( m b m a ) ) )
    $= ( wffmid wffbetw wffcong wa df-mid-outro cong-sym anim2i syl ) ABCDACBEZCACBFZGLCBCAFZGABCHMNLCACBIJK $.

df-mid-outro1
    $p |- ( Mid ( a m b ) -> Bet ( a m b ) )
    $= ( wffmid wffbetw wffcong df-mid simplbi ) ABCDACBECACBFABCGH $.

df-mid-outro2
    $p |- ( Mid ( a m b ) -> Cong ( m a m b ) )
    $= ( wffmid wffbetw wffcong df-mid simprbi ) ABCDACBECACBFABCGH $.

df-mid-intro
    $p |- ( ( Bet ( a m b ) /\ Cong ( m a m b ) ) -> Mid ( a m b ) )
    $= ( wffmid wffbetw wffcong wa df-mid biimpri ) ABCDACBECACBFGABCHI $.

${
    df-mid-intro-d.1 $e |- ( ph -> Bet ( a m b ) ) $.
    df-mid-intro-d.2 $e |- ( ph -> Cong ( m a m b ) ) $.
    df-mid-intro-d
        $p |- ( ph -> Mid ( a m b ) )
        $= ( wffbetw wffcong wffmid df-mid sylanbrc ) ABDCGDBDCHBCDIEFBCDJK $.
$}

${
    $( The Midpoint predicate is symmetric. Theorem 7.2 in [SST]. $)
    mid-symmetry
        $p |- ( Mid ( a m b ) -> Mid ( b m a ) )
        $= ( wffmid wffbetw wffcong wa df-mid-outro betw-sym cong-sym anim12i syl df-mid-intro ) ABCDZBCAEZCBCAFZGZBACDNACBEZCACBFZGQABCHROSPACBICA CBJKLBACML $.
$}


${
    $( A Midpoint identity. Theorem 7.3 in [SST]. $)
    mid-identity
        $p |- ( Mid ( a m a ) -> m = a )
        $= ( wffmid wffbetw weq df-mid-outro1 ax-A6 equcomi 3syl ) AABCABADABEBAEAABFABGABHI $.
$}

mid-identity2
    $p |- ( Mid ( a a b ) -> a = b )
    $= ( wffmid wffcong weq df-mid-outro2 A3-sym syl ) ABACAAABDABEABAFABAGH $.

mid-identity3
    $p |- ( Mid ( a b b ) -> a = b )
    $= ( wffmid wffcong weq df-mid-outro2 ax-A3 equcomi 3syl ) ABBCBABBDBAEABEABBFBABGBAHI $.

mid-identity4
    $p |- Mid ( a a a )
    $= ( wffbetw wffcong wa wffmid betw-id ax-A1 pm3.2i df-mid-intro ax-mp ) AAABZAAAACZDAAAEKLAAFAAGHAAAIJ $.

mid-identity2-converse
    $p |- ( a = b -> Mid ( a a b ) )
    $= ( weq wffmid mid-identity4 predM3 mpi ) ABCAAADABADAEABAAFG $.

mid-identity3-converse
    $p |- ( a = b -> Mid ( a b b ) )
    $= ( weq wffmid equcomi mid-identity4 predM1 mpisyl ) ABCBACBBBDABBDABEBFBABBGH $.

${
    $d m q $.
    $d p q $.
    $( The point 'p' can always be reflected across the point 'm'. Existence portion of Theorem 7.4 of [SST]. $)
    mid-outpoint-exists
        $p |- E. q Mid ( p m q )
        $= ( wffbetw wffcong wa wffmid ax-A4 cong-sym anim2i eximii df-mid-intro ) BACDZABACEZFZBCAGCMACABEZFOCCAABBHPNMACABIJKBCALK $.
$}

mid-outpoint-unique
    $p |- ( ( Mid ( a m p ) /\ Mid ( a m q ) ) -> p = q )
    $= ( weq wffmid wa wi predM1 anim12d mid-identity2 anim12i syl6 ax7 imp wn wffbetw wffcong df-mid-outro-cong-sym unique-segcon syl2ani pm2.61i ) ABEZACBFZADBFZGZCDEZHUCUFBCEZBDEZGZUGUCUFBCBFZBDBF ZGUJUCUDUKUEULABCBIABDBIJUKUHULUIBCKBDKLMUHUIUGBCD NOMUDUCPABCQBCBARGABDQBDBARGUGUEACBSADBSCDBBAATUAU B $.

${
    $( The point 'b' reflected across the point 'm' gives a unique point. Theorem 7.9 of [SST]. $)
    mid-outpoint-unique2
        $p |- ( ( Mid ( p m a ) /\ Mid ( q m a ) ) -> p = q )
        $= ( wffmid wa weq mid-symmetry anim12i mid-outpoint-unique syl ) CABEZDABEZFACBEZADBEZFCDGLNMOCABHDABHIABCDJK $.
$}

mid-outpoint-unique3
    $p |- ( ( Mid ( a m p ) /\ Mid ( q m a ) ) -> p = q )
    $= ( wffmid wa weq mid-symmetry anim1i mid-outpoint-unique2 syl ) ACBEZDABEZFCABEZMFCDGLNMACBHIABCDJK $.

${
    l1-mid-congruence-preserved.1 $e |- ( ph -> ( Bet ( r p a ) /\ Cong ( p a q m ) ) ) $.
    l1-mid-congruence-preserved.2 $e |- ( ph -> ( Bet ( s q b ) /\ Cong ( q b p m ) ) ) $.
    l1-mid-congruence-preserved.3 $e |- ( ph -> ( Bet ( a r c ) /\ Cong ( r c q m ) ) ) $.
    l1-mid-congruence-preserved.4 $e |- ( ph -> ( Bet ( b s d ) /\ Cong ( s d p m ) ) ) $.
    l1-mid-congruence-preserved.5 $e |- ( ph -> Mid ( p m r ) ) $.
    l1-mid-congruence-preserved.6 $e |- ( ph -> Mid ( q m s ) ) $.
    l1-mid-congruence-preserved.7 $e |- ( ph -> -. p = m ) $.
    l1-mid-congruence-preserved
        $p |- ( ph -> Cong ( p q r s ) )
        $= ( wffifsc wffcong wffbetw wa betw-sym adantr syl wffmid df-mid-outro1 betw-134 syl2anc betw-132-d simpld betw-241-d betw-sym-d df-mid-outro2 cong-lhs simpl2im cong-3421 simprd cong-sym-d ax-A2 segment-addition-d cong-2143-d cong-lhs-d ax-a2-sym wffofsc weq wn betw-243-d cong-rhs cong-trans-d ax-A1 a1i ofsc-intro-d ax-predB3 syl5com a1d jcad betw-equality syl6 pm2.65d jca ax-A5-alt ifsc-intro wi ifsc-cong mpd ) ABGFHDIFJRZGHIJSZABGFHDIFJABGITZGFITZBGFTAIGBTZGBH FSZUAWHKWJWHWKIGBUBUCUDZAGIFUEZWIOGIFUFUDZBGFIUGUH ZAFIDABFIDABGFIWNWLUIZABIDTZIDHFSZMUJZUKZULAFBFDAF GBFIDABGFWOULWTAWMFGFISOGIFUMUDZAHFGBSZHFIDSGBIDSA BGHFSZXBAWJWKXCKGBHFUNUOZBGHFUPUDAIDHFAWQWRMUQZURH FGBIDUSUHUTZVAAFGFIXAVAAHBJDACHFBEJFDRZHBJDSZACHFB EJFDACHJTZHFJTZCHFTAJHCTZHCGFSZUAXILXKXIXLJHCUBUCU DZAHJFUEZXJPHJFUFUDZCHFJUGUHZAFJEAHFJEXOACHJEXMACJ ETZJEGFSZNUJZUKUKZULZACHFEJFXPYAACHGFSEJGFSCHEJSAG FCHAXKXLGFCHSZLHCGFUPUOZURAJEGFAXQXRNUQZVBGFCHEJVC UHAFHFJAXNFHFJSPHJFUMUDZVAZUTYFADECBSZCBEDSABFDEEF CBVDZBFVEZVFZUAYGAYHYJABFDEEFCBABFIDWSWPVGACFEACFJ EXSACHFJXOXMUIVGULABFFESZBFEFSABGFFJEWOXTABGFHFJAX CBGFHSXDBGHFVHUDYEVIAJEGFYDURUTZBFFEVHUDAFDCFSFDFC SAFIDCHFWTXPAFIFGCHAFGFIXAURACHFGAYBCHFGSYCGFCHUPU DURVIXEUTFDCFVHUDBEEBSABEVJVKAYKFEFBSYLBFFEUPUDVLA YIGFVEZAYIIGFTZIFGTZUAYMAYIYNYOAWJYIYNAWJWKKUJBFIG VMVNAYOYIAGFIWNULVOVPIGFVQVRAYMVFYIQVOVSVTBFDEEFCB WAUDDECBUPUDXFWBXGXHWCACHFBEJFDWDVKWEVAYEWBWFWGWCA BGFHDIFJWDVKWE $.
$}

${
    $d ph a b c d $.
    $d a b c d m $.
    $d a b c d p $.
    $d a b c d q $.
    $d a b c d r $.
    $d a b c d s $.
    mid-congruence-preserved.2 $e |- ( ph -> Mid ( p m r ) ) $.
    mid-congruence-preserved.4 $e |- ( ph -> Mid ( q m s ) ) $.
    mid-congruence-preserved-d
        $p |- ( ph -> Cong ( p q r s ) )
        $= ( weq wffcong wffmid wa jca predM1 mid-identity2 syl6 imp adantrr simpl equcomd df-mid-outro2 ad2antll ax-predC1 sylc ax-predC3 sylan2 ancoms pointa wffbetw wn wi pointb pm3.21 anim1d pointc pointd wex id simplll anim12ci simpllr adantl simprlr simprr simpr simplr simp-4r ad5antr simp-5r l1-mid-congruence-preserved syl1111anc ax-A4 nfth nfv pm3.3 exlimd mp2 exlimiiv expcom pm2.61dan ) ACBIZCDEFJZWAAWBAWACEBKZDFBKZLZWBAWCWDGHMWAWELZBEI ZCDBFJZWBWAWCWGWDWAWCWGWAWCBEBKWGCBEBNBEOPQRWFBCIB DBFJZWHWFCBWAWESTWDWIWAWCDFBUAUBBCDBFUCUDBECDFUEUD UFUGECUHUICUHDBJLZAWAUJZLZWBUKUHWLWJWBFDULUIDULCBJ LZWLWJLZWBUKULWMWNWLWMLZWJLZWBWMWLWOWJWMWLUMUNUHEU OUIEUODBJLZWPWBUKUOWQWPWLWQLZWMLZWJLZWBWQWOWSWJWQW LWRWMWQWLUMUNUNULFUPUIFUPCBJLZWTLZWBUKZXAUPUQWTWBU KZXBWLXALZWQWMWJWBXAXAWTWLXAURWLWQWMWJUSUTWTWQXAWL WQWMWJVAVBXAWRWMWJVCXAWSWJVDXEWQLZWMLZWJLUHULUOUPB CDEFXGWJVEXFWMWJVFXEWQWMWJVAWLXAWQWMWJVGAWCWKXAWQW MWJGVHAWDWKXAWQWMWJHVHAWKXAWQWMWJVIVJVKZUPFCBULVLX CXAXDUPXCUPXHVMXDUPVNXAWTWBVOVPVQPUOEDBUHVLVRPULDC BFVLVRVSUHCDBEVLVRVT $.
$}

${
    $( Theorem 7.13 of [SST]. $)
    mid-congruence-preserved
        $p |- ( ( Mid ( p m r ) /\ Mid ( q m s ) ) -> Cong ( p q r s ) )
        $= ( wffmid wa simpl simpr mid-congruence-preserved-d ) BDAFZCEAFZGABCDEKLHKLIJ $.
$}

mid-col
    $p |- ( Mid ( a b c ) -> Col ( a b c ) )
    $= ( wffmid df-mid-outro1 col-intro-1-d ) ACBDABCACBEF $.

${
    mid-col-d.1 $e |- ( ph -> Mid ( a b c ) ) $.
    mid-col-d
        $p |- ( ph -> Col ( a b c ) )
        $= ( wffmid wffcol mid-col syl ) ABDCFBCDGEBCDHI $.
$}

${
    congruence-preserves-mid-d.1 $e |- ( ph -> Mid ( a b c ) ) $.
    congruence-preserves-mid-d.2 $e |- ( ph -> ( a b c C3 a2 b2 c2 ) ) $.
    congruence-preserves-mid-d
        $p |- ( ph -> Mid ( a2 b2 c2 ) )
        $= ( wffmid wffbetw df-mid-outro1 syl betw-preserved-d wffcong wffcong3 cong3-elim1 cong-2143-d df-mid-outro2 cong3-elim2 cong-trans-d ax-A2 syl2anc df-mid-intro-d ) AEGFABCDEFGABDCJZBCDKHBDCLMINACBFEOCBFGOFEFGOABCEF ABCDEFGPZBCEFOIBCDEFGQMRACBCDFGAUECBCDOHBDCSMAUFCD FGOIBCDEFGTMUACBFEFGUBUCUD $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Orthogonality
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare RightAng symbol $)
$c RightAng $.

$( Extend wff notation to include RightAng $)
wffrightang $a wff RightAng ( a b c ) $.

$( Definition of a RightAng $)

${
$d a d $.
$d b d $.
$d c d $.
df-rightang $a |- ( RightAng ( a b c ) <-> E. d ( Mid ( c b d ) /\ Cong ( a c a d ) ) ) $.
$}

${
    $d a d $.
    $d b d $.
    $d c d $.
    df-rightang-outro
        $p |- ( RightAng ( a b c ) -> E. d ( Mid ( c b d ) /\ Cong ( a c a d ) ) )
        $= ( wffrightang wffmid wffcong wa wex df-rightang biimpi ) ABCECDBFACADGHDIABCDJK $.
$}

${
    $d a d $.
    $d b d $.
    $d c d $.
    df-rightang-intro
        $p |- ( E. d ( Mid ( c b d ) /\ Cong ( a c a d ) ) -> RightAng ( a b c ) )
        $= ( wffrightang wffmid wffcong wa wex df-rightang biimpri ) ABCECDBFACADGHDIABCDJK $.
$}

${
    $d b d $.
    $d c d $.
    $d d x $.
    $d d y $.
    predRightAng1
        $p |- ( x = y -> ( RightAng ( x b c ) -> RightAng ( y b c ) ) )
        $= ( weq wffrightang wa pointd wffmid wffcong wex df-rightang-outro adantl simprl simprr wi ax-predC1 ax-predC3 syld ad2antrr mpd jca 19.8ad df-rightang-intro syl exlimddv ex ) ABEZACDFZBCDFZUHUIGZDHCIZADAHJZGZUJHUIUNHKUHACDHLM UKUNGZULBDBHJZGZHKUJUOUQHUOULUPUKULUMNUOUMUPUKULUM OUHUMUPPUIUNUHUMBDAHJUPABDAHQABBDHRSTUAUBUCBCDHUDU EUFUG $.
$}

${
    $d a d $.
    $d c d $.
    $d d x $.
    $d d y $.
    $( Equality substitution axiom for the second term of the 'RightAng' predicate. $)
    predRightAng2
        $p |- ( x = y -> ( RightAng ( a x c ) -> RightAng ( a y c ) ) )
        $= ( weq wffrightang wa pointd wffmid wffcong wex df-rightang-outro adantl simpll simprl predM2 sylc simprr jca 19.8ad df-rightang-intro syl exlimddv ex ) ABEZCADFZCBDFZUEUFGZDHAIZCDCHJZGZUGHUFUKHKUECADHLM UHUKGZDHBIZUJGZHKUGULUNHULUMUJULUEUIUMUEUFUKNUHUIU JOABDHPQUHUIUJRSTCBDHUAUBUCUD $.
$}

${
    $d a d $.
    $d b d $.
    $d d x $.
    $d d y $.
    $( Equality substitution axiom for the third term of the 'RightAng' predicate. $)
    predRightAng3
        $p |- ( x = y -> ( RightAng ( a b x ) -> RightAng ( a b y ) ) )
        $= ( weq wffrightang wa pointd wffmid wffcong wex df-rightang-outro adantl simpll simprl predM1 sylc simprr ax-predC2 jca 19.8ad df-rightang-intro syl exlimddv ex ) ABEZCDAFZCDBFZUFUGGZAHDIZCACHJZGZUHHUGULHKUFCDAHLM UIULGZBHDIZCBCHJZGZHKUHUMUPHUMUNUOUMUFUJUNUFUGULNZ UIUJUKOABHDPQUMUFUKUOUQUIUJUKRABCCHSQTUACDBHUBUCUD UE $.
$}

${
    predRightAng1-d.1 $e |- ( ph -> RightAng ( x b c ) ) $.
    predRightAng1-d.2 $e |- ( ph -> x = y ) $.
    $( Deductive form of predRightAng1. $)
    predRightAng1-d
        $p |- ( ph -> RightAng ( y b c ) )
        $= ( weq wffrightang predRightAng1 sylc ) ABCHBDEICDEIGFBCDEJK $.
$}

${
    predRightAng2-d.1 $e |- ( ph -> RightAng ( a x c ) ) $.
    predRightAng2-d.2 $e |- ( ph -> x = y ) $.
    $( Deductive form of predRightAng2. $)
    predRightAng2-d
        $p |- ( ph -> RightAng ( a y c ) )
        $= ( weq wffrightang predRightAng2 sylc ) ABCHDBEIDCEIGFBCDEJK $.
$}

${
    predRightAng3-d.1 $e |- ( ph -> RightAng ( a b x ) ) $.
    predRightAng3-d.2 $e |- ( ph -> x = y ) $.
    $( Deductive form of predRightAng3. $)
    predRightAng3-d
        $p |- ( ph -> RightAng ( a b y ) )
        $= ( weq wffrightang predRightAng3 sylc ) ABCHDEBIDECIGFBCDEJK $.
$}

${
    $d a e $.
    $d b e $.
    $d c e $.
    $d d e $.
    rightang-symmetry.1 $e |- ( ph -> Mid ( c b d ) ) $.
    rightang-symmetry.2 $e |- ( ph -> Cong ( a c a d ) ) $.
    l1-rightang-symmetry-d
        $p |- ( ph -> RightAng ( c b a ) )
        $= ( pointe wffmid wffcong wa wex wffrightang mid-symmetry syl mid-outpoint-exists a1i 19.42v sylanbrc mid-congruence-preserved anim1i anabss3 eximi 19.41v an32 exbii sylib cong-4321 anim2i ancomd ax-A2 exancom df-rightang-intro ) ABHCIZDBDHJZKHLZDCBMAUOUNKZHLZUPAEBDBJZEBDHJZKZUNK ZHLZURAUTBDBEJZKZUNKZHLZVCAUTUNKZVDKZHLZVGAVHHLZVD VJAEDCIZUNKZHLZVKAVLUNHLZVNADECIVLFDECNOVOACBHPQVL UNHRSVMVHHVLUNVHVMUTUNCEBDHTUAUBUCOGVHVDHUDSVIVFHU TUNVDUEUFUGVFVBHVEVAUNVEUTUSVDUSUTBDBEUHUIUJUAUCOV BUQHVAUOUNEBDBDHUKUAUCOUOUNHULUGDCBHUMO $.
$}

l1-rightang-symmetry
    $p |- ( ( Mid ( c b d ) /\ Cong ( a c a d ) ) -> RightAng ( c b a ) )
    $= ( wffmid wffcong wa simpl simpr l1-rightang-symmetry-d ) CDBEZACADFZGABCDKLHKLIJ $.

${
    $d a d $.
    $d b d $.
    $d c d $.
    $( Theorem 8.2 of [SST] $)
    rightang-symmetry
        $p |- ( RightAng ( a b c ) -> RightAng ( c b a ) )
        $= ( wffrightang pointd wffmid wffcong wa wex df-rightang-outro l1-rightang-symmetry exlimiv syl ) ABCDCEBFACAEGHZEICBADZABCEJNOEABCEKLM $.
$}

${
    rightang-symmetry-d.1 $e |- ( ph -> RightAng ( a b c ) ) $.
    rightang-symmetry-d
        $p |- ( ph -> RightAng ( c b a ) )
        $= ( wffrightang rightang-symmetry syl ) ABCDFDCBFEBCDGH $.
$}

${
    $d a d $.
    $d b d $.
    $( Theorem 8.5 of [SST] $)
    rightang-identity
        $p |- RightAng ( a b b )
        $= ( pointd wffmid wffcong wa wex wffrightang weq ax6evr mid-identity2-converse cong-ref ax-predC4 mpi jca eximii df-rightang-intro ax-mp ) BCBDZABACEZFZCGABBHBCIZUACCBJUBSTBCKUBABABETABLBCA BAMNOPABBCQR $.
$}

${
    $d b e $.
    $d c e $.
    $d d e $.
    rightang-line.1 $e |- ( ph -> Cong ( a c a e ) ) $.
    rightang-line.4 $e |- ( ph -> Mid ( c b e ) ) $.
    rightang-line.2 $e |- ( ph -> -. a = b ) $.
    rightang-line.3 $e |- ( ph -> Col ( b a d ) ) $.
    l1-rightang-line-d
        $p |- ( ph -> RightAng ( d b c ) )
        $= ( wffmid wffcong wa wex wffrightang wffcol col-213 syl df-mid-outro2 line-cong-d jca 19.8ad df-rightang-intro ) ADFCKZEDEFLZMZFNECDOAUFFAUDUEHABCEDFIACBEPBCEPJCBE QRGAUDCDCFLHDFCSRTUAUBECDFUCR $.
$}

${
    $d ph e $.
    $d a e $.
    $d b e $.
    $d c e $.
    $d d e $.
    rightang-line-d.1 $e |- ( ph -> RightAng ( a b c ) ) $.
    rightang-line-d.2 $e |- ( ph -> -. a = b ) $.
    rightang-line-d.3 $e |- ( ph -> Col ( b a d ) ) $.
    $( If ABC is a right angle, all points on the line AB produce a right angle with respect to C. Theorem 8.3 of [SST]. $)
    rightang-line-d
        $p |- ( ph -> RightAng ( d b c ) )
        $= ( pointe wffmid wffcong wa wffrightang wex df-rightang-outro syl simprr simprl weq wn adantr wffcol l1-rightang-line-d exlimddv ) ADICJZBDBIKZLZECDMIABCDMUGINFBCDIOPAUGLBCDEIAUEUFQ AUEUFRABCSTUGGUAACBEUBUGHUAUCUD $.
$}

${
    $( Theorem 8.3 of [SST] $)
    rightang-line
        $p |- ( ( ( RightAng ( a b c ) /\ -. a = b ) /\ Col ( b a d ) ) -> RightAng ( d b c ) )
        $= ( wffrightang weq wn wa wffcol simpll simplr simpr rightang-line-d ) ABCEZABFGZHZBADIZHABCDNOQJNOQKPQLM $.
$}

${
    $d ph d $.
    $d a c d $.
    $d b c d $.
    $d c d e $.
    rightang-reflect-d.1 $e |- ( ph -> RightAng ( a b c ) ) $.
    rightang-reflect-d.2 $e |- ( ph -> Mid ( e b c ) ) $.
    $( Theorem 8.4 of [SST]. $)
    rightang-reflect-d
        $p |- ( ph -> RightAng ( a b e ) )
        $= ( pointd wffmid wffcong wa wffrightang wex df-rightang-outro syl adantr weq mid-symmetry simprl mid-outpoint-unique syl2anc equcomd simprr ax-predC4 sylc cong-sym-d jca 19.8ad df-rightang-intro exlimddv ) ADHCIZBDBHJZKZBCELZHABCDLUMHMFBCDHNOAUMKZEDCIZBEBD JZKZDMUNUOURDUOUPUQAUPUMGPZUOBDBEUOHEQULBDBEJUOEHU ODECIZUKEHQUOUPUTUSEDCROAUKULSDCEHTUAUBAUKULUCHEBD BUDUEUFUGUHBCEDUIOUJ $.
$}

${
    $d a c $.
    $d b c $.
    $d c e $.
    $( Theorem 8.4 of [SST]. $)
    rightang-reflect
        $p |- ( ( RightAng ( a b c ) /\ Mid ( e b c ) ) -> RightAng ( a b e ) )
        $= ( wffrightang wffmid wa simpl simpr rightang-reflect-d ) ABCEZDCBFZGABCDKLHKLIJ $.
$}

${
    l1-rightang-between-d.1 $e |- ( ph -> Mid ( c b p ) ) $.
    l1-rightang-between-d.3 $e |- ( ph -> Mid ( c b q ) ) $.
    l1-rightang-between-d.2 $e |- ( ph -> Cong ( a c a p ) ) $.
    l1-rightang-between-d.4 $e |- ( ph -> Cong ( d c d q ) ) $.
    l1-rightang-between-d.5 $e |- ( ph -> Bet ( a c d ) ) $.
    l1-rightang-between-d
        $p |- ( ph -> b = c )
        $= ( weq wffbetw wffcong wffmid mid-outpoint-unique syl2anc equcomd ax-predC4 sylc distance-uniq-corollary syl21anc predM1 mid-identity syl equeuclr ) ADFMZCFMZCDMABDENEDEFOZBDBFOUHLAGFMEDEGOUJAFGADFCP ZDGCPFGMHIDCFGQRSKGFEDETUAJEBDFUBUCZAFFCPZUIAUHUKU MULHDFFCUDUAFCUEUFDCFUGUA $.
$}

${
    $d d q $.
    $d ph p q $.
    $d a p q $.
    $d b p q $.
    $d c p q $.
    rightang-between-d.2 $e |- ( ph -> RightAng ( a b c ) ) $.
    rightang-between-d.3 $e |- ( ph -> RightAng ( d b c ) ) $.
    rightang-between-d.1 $e |- ( ph -> Bet ( a c d ) ) $.
    $( Deductive form of rightang-between. $)
    rightang-between-d
        $p |- ( ph -> b = c )
        $= ( pointp wffmid wffcong wa weq wffrightang wex df-rightang-outro syl pointq adantr simprll simprrl simprlr simprrr wffbetw l1-rightang-between-d anassrs exlimddv ) ADICJZBDBIKZLZCDMZIABCDNUJIOFBCDIPQAUJLDRCJZEDERKZ LZUKRAUNROZUJAECDNUOGECDRPQSAUJUNUKAUJUNLZLBCDEIRA UHUIUNTAUJULUMUAAUHUIUNUBAUJULUMUCABDEUDUPHSUEUFUG UG $.
$}

${
    $( Theorem 8.6 of [SST]. $)
    rightang-between
        $p |- ( ( ( RightAng ( a b c ) /\ RightAng ( d b c ) ) /\ Bet ( a c d ) ) -> b = c )
        $= ( wffrightang wa wffbetw simpll simplr simpr rightang-between-d ) ABCEZDBCEZFZACDGZFABCDLMOHLMOINOJK $.
$}

${
    $d ph p $.
    $d a p $.
    $d b c2 p $.
    $d c c2 p $.
    $d a2 c2 p $.
    l1-rightang-equality-d.5 $e |- ( ph -> Mid ( a c a2 ) ) $.
    l1-rightang-equality-d.6 $e |- ( ph -> Mid ( c b c2 ) ) $.
    l1-rightang-equality-d.1 $e |- ( ph -> RightAng ( a b c ) ) $.
    l1-rightang-equality-d.2 $e |- ( ph -> RightAng ( a c b ) ) $.
    $( Lemma for rightang-equality. $)
    l1-rightang-equality-d
        $p |- ( ph -> b = c )
        $= ( weq wn wa wffrightang adantr wffmid wffcong wex simpl df-mid-outro2 3syl cong-2143-d pointp df-rightang-outro syl simprl mid-outpoint-unique syl2anc simprr ax-predC4 sylc exlimddv rightang-symmetry-d simpr mid-col-d rightang-line-d ad2antrr cong-trans-d ax-A2 jca 19.8ad df-rightang-intro wffbetw df-mid-outro1 rightang-between-d pm2.18da ) ACDKZAVGLZMZBCDEABCDNZVHIOZVIDFCPZEDEFQZMZFRECDNVI VNFVIVLVMAVLVHHOZVIBDEDQBDEFQVMVIDBDEVIABEDPZDBDEQ AVHSGBEDTUAUBVIBDBFEFVIDUCCPZBDBUCQZMZBDBFQZUCVIVJ VSUCRVKBCDUCUDUEVIVSMZUCFKZVRVTWAVQVLWBVIVQVRUFVIV LVSVOODCUCFUGUHVIVQVRUIUCFBDBUJUKULVIFBFEVIBUCDPZF BFUCQZMZFBFEQZUCVIFDBNWEUCRVICDBFVIBDCABDCNVHJOUMA VHUNVIDCFVOUOUPFDBUCUDUEVIWEMZUCEKZWDWFWGWCVPWHVIW CWDUFAVPVHWEGUQBDUCEUGUHVIWCWDUIUCEFBFUJUKULUBURBD EDEFUSUHUTVAECDFVBUEVIVPBDEVCAVPVHGOBEDVDUEVEVF $.
$}

${
    $d a a2 $.
    $d ph a2 c2 $.
    $d a2 b c2 $.
    $d a2 c c2 $.
    rightang-equality-d.1 $e |- ( ph -> RightAng ( a b c ) ) $.
    rightang-equality-d.2 $e |- ( ph -> RightAng ( a c b ) ) $.
    $( Deductive form of rightang-equality. $)
    rightang-equality-d
        $p |- ( ph -> b = c )
        $= ( pointc2 wffmid weq wex mid-outpoint-exists a1i wa pointa2 wi simpl simpr simplr wffrightang ad2antrr l1-rightang-equality-d ex exlimdv embantd mpi exlimddv ) ADGCHZCDIZGUGGJACDGKLAUGMZABNDHZNJZOUHUKADBNKLUIAU KUHAUGPUIUJUHNUIUJUHUIUJMBCDNGUIUJQAUGUJRABCDSUGUJ ETABDCSUGUJFTUAUBUCUDUEUF $.
$}

${
    $( Theorem 8.7 of [SST]. $)
    rightang-equality
        $p |- ( ( RightAng ( a b c ) /\ RightAng ( a c b ) ) -> b = c )
        $= ( wffrightang wa simpl simpr rightang-equality-d ) ABCDZACBDZEABCIJFIJGH $.
$}

${
    rightang-identity2-d.1 $e |- ( ph -> RightAng ( a b a ) ) $.
    $( Deductive form of rightang-identity2 $)
    rightang-identity2-d
        $p |- ( ph -> a = b )
        $= ( wffrightang rightang-identity a1i rightang-symmetry-d rightang-equality-d ) ABBCACBBCBBEACBFGHDI $.
$}

${
    $( Theorem 8.8 of [SST]. $)
    rightang-identity2
        $p |- ( RightAng ( a b a ) -> a = b )
        $= ( wffrightang id rightang-identity2-d ) ABACZABFDE $.
$}

${
    rightang-colinear-equality-d.1 $e |- ( ph -> RightAng ( a b c ) ) $.
    rightang-colinear-equality-d.2 $e |- ( ph -> Col ( a b c ) ) $.
    $( Deductive form of rightang-colinear-equality. $)
    rightang-colinear-equality-d
        $p |- ( ph -> ( a = b \/ b = c ) )
        $= ( weq wo animorrl wn wa wffrightang adantr simpr wffcol col-213 syl rightang-line-d wffbetw betw-id a1i rightang-between-d olcd pm2.61dan ) ABCGZUECDGZHAUEUFIAUEJZKZUFUEUHDCDDUHBCDDABCDLUGEM AUGNUHBCDOZCBDOAUIUGFMBCDPQRZUJDDDSUHDDTUAUBUCUD $.
$}

${
    $( Theorem 8.9 of [SST]. $)
    rightang-colinear-equality
        $p |- ( ( RightAng ( a b c ) /\ Col ( a b c ) ) -> ( a = b \/ b = c ) )
        $= ( wffrightang wffcol wa simpl simpr rightang-colinear-equality-d ) ABCDZABCEZFABCJKGJKHI $.
$}

${
    $d a p $.
    $d a2 d d2 $.
    $d ph d d2 p $.
    $d b d d2 p $.
    $d c d d2 p $.
    $d b2 d d2 p $.
    $d c2 d d2 p $.
    congruence-preserves-rightang-d.1 $e |- ( ph -> RightAng ( a b c ) ) $.
    congruence-preserves-rightang-d.2 $e |- ( ph -> ( a b c C3 a2 b2 c2 ) ) $.
    $( Deductive form of congruence-preserves-rightang. $)
    congruence-preserves-rightang-d
        $p |- ( ph -> RightAng ( a2 b2 c2 ) )
        $= ( weq wffrightang wa rightang-identity a1i wffcong simpr equcomd wffcong3 adantr cong3-elim2 syl ax-predC2 sylc A3-sym predRightAng3-d wn pointd wffmid wex mid-outpoint-exists pointd2 wffofsc wffbetw df-mid-outro1 ad2antlr adantl ad2antrr cong-2143-d df-mid-outro2 ax-A2 syl2anc cong3-elim3 cong3-elim1 ofsc-intro-d simpllr equcomi nsyl ax-A5-alt pointp df-rightang-outro simprl mid-outpoint-unique simprr ax-predC4 exlimddv cong-sym-d jca 19.8ad df-rightang-intro pm2.61dan ) ACDJZEFGKZAWALZFGEFEFFKWCEFMNWCCCFGOZFGJWCDCJZCDFG OZWDWCCDAWAPQWCBCDEFGRZWFAWGWAISBCDEFGTZUADCCFGUBU CFGCUDUAUEAWAUFZLZDUGCUHZWBUGWKUGUIWJCDUGUJNWJWKLZ GUKFUHZWBUKWMUKUIWLFGUKUJNWLWMLZWMEGEUKOZLZUKUIWBW NWPUKWNWMWOWLWMPWNEUKEGWNBUGEUKOBUGEGOZEUKEGOWNUGB UKEWNDCUGBGFUKEULWEUFUGBUKEOWNDCUGBGFUKEWKDCUGUMWJ WMDUGCUNUOWMGFUKUMWLGUKFUNUPWNCDFGWJWFWKWMWJWGWFAW GWIISZWHUAUQZURWNFGCUGOZFGFUKOZCUGFUKOWNWFCDCUGOZW TWSWKXBWJWMDUGCUSUOCDFGCUGUTVAWMXAWLGUKFUSUPFGCUGF UKUTVAWNBDEGWNWGBDEGOZWJWGWKWMWRUQZBCDEFGVBUAZURWN BCEFWNWGBCEFOXDBCDEFGVCUAURVDWNWAWEAWIWKWMVEDCVFVG DCUGBGFUKEVHVAURWNBDBUGOZXCWQWNDVICUHZBDBVIOZLZXFV IWNBCDKZXIVIUIWJXJWKWMAXJWIHSUQBCDVIVJUAWNXILZVIUG JZXHXFXKXGWKXLWNXGXHVKWJWKWMXIVEDCVIUGVLVAWNXGXHVM VIUGBDBVNUCVOXEBDBUGEGUTVABUGEUKEGUTVAVPVQVREFGUKV SUAVOVOVT $.
$}

${
    $( Theorem 8.10 of [SST]. $)
    congruence-preserves-rightang
        $p |- ( ( RightAng ( a b c ) /\ ( a b c C3 a2 b2 c2 ) ) -> RightAng ( a2 b2 c2 ) )
        $= ( wffrightang wffcong3 wa simpl simpr congruence-preserves-rightang-d ) ABCGZABCDEFHZIABCDEFMNJMNKL $.
$}

$( Declare PerpAt symbol $)
$c PerpAt $.

$( Extend wff notation to include PerpAt $)
wffperpat $a wff PerpAt ( a b c d x ) $.

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    $( Two lines ` a b ` and ` c d ` are perpendicular and intersect at
       ` x ` : every point ` u ` of the first line and every point ` v ` of
       the second form a right angle at ` x ` .  Definition 8.11 of [SST].
       (The quantifiers on ` u ` and ` v ` were missing in an earlier
       version, which made the definition say that any two lines through
       ` x ` are perpendicular.) $)
    df-perpat $a |- ( PerpAt ( a b c d x ) <-> ( ( ( ( -. a = b /\ -. c = d ) /\ Col ( a b x ) ) /\ Col ( c d x ) ) /\ A. u A. v ( ( Col ( u a b ) /\ Col ( v c d ) ) -> RightAng ( u x v ) ) ) ) $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    perpat-outro
        $p |- ( PerpAt ( a b c d x ) -> ( ( ( ( -. a = b /\ -. c = d ) /\ Col ( a b x ) ) /\ Col ( c d x ) ) /\ A. u A. v ( ( Col ( u a b ) /\ Col ( v c d ) ) -> RightAng ( u x v ) ) ) ) $= 
      ( wffperpat cv wceq wn wa wffcol wffrightang wi wal df-perpat biimpi )
      ADEFGHDIEIJKFIGIJKLDEAMLFGAMLCDEMBFGMLCABNOBPCPLABCDEFGQR $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    perpat-outro1.1 $e |- ( ph -> PerpAt ( a b c d x ) ) $.
    perpat-outro1
        $p |- ( ph -> -. a = b ) $= 
      ( cv wceq wn wa wffcol vu vv wffrightang wi wal wffperpat perpat-outro
      syl simp-4l )
      ACHDHIJZEHFHIJZKCDBLZKEFBLZKMCDLNEFLKMBNOPNQMQZKZUBABCDEFRUGGBNMCDEFST
      UBUCUDUEUFUAT $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    perpat-outro2.1 $e |- ( ph -> PerpAt ( a b c d x ) ) $.
    perpat-outro2
        $p |- ( ph -> -. c = d ) $= 
      ( cv wceq wn wa wffcol vu vv wffrightang wi wal wffperpat perpat-outro
      syl simp-4r )
      ACHDHIJZEHFHIJZKCDBLZKEFBLZKMCDLNEFLKMBNOPNQMQZKZUCABCDEFRUGGBNMCDEFST
      UBUCUDUEUFUAT $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    perpat-outro3.1 $e |- ( ph -> PerpAt ( a b c d x ) ) $.
    perpat-outro3
        $p |- ( ph -> Col ( a b x ) ) $= 
      ( cv wceq wn wa wffcol vu vv wffrightang wi wal wffperpat perpat-outro
      syl simpllr )
      ACHDHIJEHFHIJKZCDBLZKEFBLZKMCDLNEFLKMBNOPNQMQZKZUCABCDEFRUFGBNMCDEFSTU
      BUCUDUEUAT $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    perpat-outro4.1 $e |- ( ph -> PerpAt ( a b c d x ) ) $.
    perpat-outro4
        $p |- ( ph -> Col ( c d x ) ) $= 
      ( cv wceq wn wa wffcol vu vv wffrightang wi wal wffperpat perpat-outro
      syl simplr )
      ACHDHIJEHFHIJKCDBLKZEFBLZKMCDLNEFLKMBNOPNQMQZKZUCABCDEFRUEGBNMCDEFSTUB
      UCUDUAT $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    perpat-outro5.1 $e |- ( ph -> PerpAt ( a b c d x ) ) $.
    perpat-outro5
        $p |- ( ph -> ( ( Col ( u a b ) /\ Col ( v c d ) ) -> RightAng ( u x v ) ) ) $= 
      ( wffcol wa wffrightang wi wal cv wceq wn wffperpat perpat-outro syl
      simpr 2sp )
      ADEFJCGHJKDBCLMZCNDNZUCAEOFOPQGOHOPQKEFBJKGHBJKZUDKZUDABEFGHRUFIBCDEFG
      HSTUEUDUATUCDCUBT $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    perpat-intro
        $p |- ( ( ( ( ( -. a = b /\ -. c = d ) /\ Col ( a b x ) ) /\ Col ( c d x ) ) /\ A. u A. v ( ( Col ( u a b ) /\ Col ( v c d ) ) -> RightAng ( u x v ) ) ) -> PerpAt ( a b c d x ) ) $= 
      ( wffperpat cv wceq wn wa wffcol wffrightang wi wal df-perpat biimpri )
      ADEFGHDIEIJKFIGIJKLDEAMLFGAMLCDEMBFGMLCABNOBPCPLABCDEFGQR $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    $d u ph $.  $d v ph $.
    perpat-intro-d.5 $e |- ( ph -> -. a = b ) $.
    perpat-intro-d.1 $e |- ( ph -> -. c = d ) $.
    perpat-intro-d.2 $e |- ( ph -> Col ( a b x ) ) $.
    perpat-intro-d.3 $e |- ( ph -> Col ( c d x ) ) $.
    perpat-intro-d.4 $e |- ( ph -> ( ( Col ( u a b ) /\ Col ( v c d ) ) -> RightAng ( u x v ) ) ) $.
    perpat-intro-d
        $p |- ( ph -> PerpAt ( a b c d x ) ) $= 
      ( cv wceq wn wa wffcol wffrightang wi wal wffperpat jca alrimivv
      perpat-intro syl )
      AENFNOPZGNHNOPZQZEFBRZQZGHBRZQZDEFRCGHRQDBCSTZCUADUAZQBEFGHUBAUMUOAUKU
      LAUIUJAUGUHIJUCKUCLUCAUNDCMUDUCBCDEFGHUEUF $.
$}

${
    $d u v $.  $d u a $.  $d u b $.  $d u c $.  $d u d $.  $d u x $.
    $d v a $.  $d v b $.  $d v c $.  $d v d $.  $d v x $.
    $d u ph $.  $d v ph $.
    perpat-symmetry.1 $e |- ( ph -> PerpAt ( a b c d x ) ) $.
    perpat-symmetry-d
        $p |- ( ph -> PerpAt ( c d a b x ) ) $= 
      ( vv vu perpat-outro2 perpat-outro1 perpat-outro4 perpat-outro3 wffcol
      wffrightang wa perpat-outro5 rightang-symmetry syl6 ancomsd
      perpat-intro-d )
      ABHIEFCDABCDEFGJABCDEFGKABCDEFGLABCDEFGMAHCDNZIEFNZIBHOZAUBUCPHBIOUDAB
      IHCDEFGQHBIRSTUA $.
$}

${
    $( Theorem 8.12 of [SST] $)
    perpat-symmetry
        $p |- ( PerpAt ( a b c d x ) -> PerpAt ( c d a b x ) ) $= 
      ( wffperpat id perpat-symmetry-d )
      ABCDEFZABCDEIGH $.
$}

$( Declare Perp symbol $)
$c Perp $.

$( Extend wff notation to include Perp $)
wffperp $a wff Perp ( a b c d ) $.

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( Two lines 'ab' and 'cd' are perpendicular. $)
    df-perp $a |- ( Perp ( a b c d ) <-> E. x PerpAt ( a b c d x ) ) $.
$}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Coplanar
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare Coplanar symbol $)
$c Coplanar $.

$( Extend wff notation to include Coplanar $)
wffcoplanar $a wff Coplanar ( a b c d ) $.

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( The property of four points a,b,c,d being coplanar. $)
    df-coplanar $a |- ( Coplanar ( a b c d ) <-> E. x ( ( ( Col ( a b x ) /\ Col ( c d x ) ) \/ ( Col ( a c x ) /\ Col ( b d x ) ) ) \/ ( Col ( a d x ) /\ Col ( b c x ) ) ) ) $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    Coplanar-outro
        $p |- ( Coplanar ( a b c d ) -> E. x ( ( ( Col ( a b x ) /\ Col ( c d x ) ) \/ ( Col ( a c x ) /\ Col ( b d x ) ) ) \/ ( Col ( a d x ) /\ Col ( b c x ) ) ) )
        $= ( wffcoplanar wffcol wa wo wex df-coplanar biimpi ) BCDEFBCAGDEAGHBDAGCEAGHIBEAGCDAGHIAJABCDEKL $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    Coplanar-intro
        $p |- ( E. x ( ( ( Col ( a b x ) /\ Col ( c d x ) ) \/ ( Col ( a c x ) /\ Col ( b d x ) ) ) \/ ( Col ( a d x ) /\ Col ( b c x ) ) ) -> Coplanar ( a b c d ) )
        $= ( wffcoplanar wffcol wa wo wex df-coplanar biimpri ) BCDEFBCAGDEAGHBDAGCEAGHIBEAGCDAGHIAJABCDEKL $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( We can distribute the existential quantifier over all three disjuncts. $)
    Coplanar-existential-distribute
        $p |- ( Coplanar ( a b c d ) -> ( ( E. x ( Col ( a b x ) /\ Col ( c d x ) ) \/ E. x ( Col ( a c x ) /\ Col ( b d x ) ) ) \/ E. x ( Col ( a d x ) /\ Col ( b c x ) ) ) )
        $= ( wffcoplanar wffcol wa wo wex Coplanar-outro 19.43 sylib orbi1i ) BCDEFZBCAGDEAGHZBDAGCEAGHZIZAJZBEAGCDAGHZAJZIZPAJQ AJIZUAIORTIAJUBABCDEKRTALMSUCUAPQALNM $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( Alternate definition for the Coplanar predicate distributing the existential quantifier over all three disjuncts, simplifying some theorems. $)
    Coplanar-def-distribute
        $p |- ( Coplanar ( a b c d ) <-> ( ( E. x ( Col ( a b x ) /\ Col ( c d x ) ) \/ E. x ( Col ( a c x ) /\ Col ( b d x ) ) ) \/ E. x ( Col ( a d x ) /\ Col ( b c x ) ) ) )
        $= ( wffcoplanar wffcol wa wex wo Coplanar-existential-distribute 19.43 biimpri orim1i syl Coplanar-intro impbii ) BCDEFZBCAGDEAGHZAIBDAGCEAGHZAIJZBEAGCDAGHZAIZJZABC DEKUDSTJZUBJAIZRUDUEAIZUCJZUFUAUGUCUGUASTALMNUFUHU EUBALMOABCDEPOQ $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( Permutation of 'Coplanar' predicate. $)
    coplanar-3412
        $p |- ( Coplanar ( a b c d ) -> Coplanar ( c d a b ) )
        $= ( vx wffcol wa wex wo wffcoplanar pm3.22 eximi col-213 anim12i orim12i anim12ci Coplanar-def-distribute 3imtr4i ) ABEFZCDEFZGZEHZACEFZBDEFZGZEHZIZADEFZBCEFZGZEHZITS GZEHZCAEFZDBEFZGZEHZIZCBEFZDAEFZGZEHZIABCDJCDABJUG URUKVBUBUMUFUQUAULESTKLUEUPEUCUNUDUOACEMBDEMNLOUJV AEUHUTUIUSADEMBCEMPLOEABCDQECDABQR $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Parallel
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare ParStrict and Par symbol $)
$c ParStrict Par $.

$( Extend wff notation to include ParStrict $)
wffparstrict $a wff ParStrict ( a b c d ) $.

$( Extend wff notation to include Par $)
wffpar $a wff Par ( a b c d ) $.

${
$d a x $.
$d b x $.
$d c x $.
$d d x $.
$( The property of two lines being strictly parallel, that is not intersecting and being separate lines. $)
df-parstrict $a |- ( ParStrict ( a b c d ) <-> ( -. a = b /\ ( -. c = d /\ ( Coplanar ( a b c d ) /\ -. E. x ( Col ( x a b ) /\ Col ( x c d ) ) ) ) ) ) $.
$}

$( The property of two lines being parallel, that is not intersecting. $)
df-par $a |- ( Par ( a b c d ) <-> ( ParStrict ( a b c d ) \/ ( -. a = b /\ ( -. c = d /\ ( Col ( a c d ) /\ Col ( b c d ) ) ) ) ) ) $.

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    parstrict-outro
        $p |- ( ParStrict ( a b c d ) -> ( -. a = b /\ ( -. c = d /\ ( Coplanar ( a b c d ) /\ -. E. x ( Col ( x a b ) /\ Col ( x c d ) ) ) ) ) )
        $= ( wffparstrict weq wn wffcoplanar wffcol wa wex df-parstrict biimpi ) BCDEFBCGHDEGHBCDEIABCJADEJKALHKKKABCDEMN $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    parstrict-intro
        $p |- ( ( -. a = b /\ ( -. c = d /\ ( Coplanar ( a b c d ) /\ -. E. x ( Col ( x a b ) /\ Col ( x c d ) ) ) ) ) -> ParStrict ( a b c d ) )
        $= ( wffparstrict weq wn wffcoplanar wffcol wa wex df-parstrict biimpri ) BCDEFBCGHDEGHBCDEIABCJADEJKALHKKKABCDEMN $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    parstrict-intro-d.1 $e |- ( ph -> -. a = b ) $.
    parstrict-intro-d.2 $e |- ( ph -> -. c = d ) $.
    parstrict-intro-d.3 $e |- ( ph -> Coplanar ( a b c d ) ) $.
    parstrict-intro-d.4 $e |- ( ph -> -. E. x ( Col ( x a b ) /\ Col ( x c d ) ) ) $.
    parstrict-intro-d
        $p |- ( ph -> ParStrict ( a b c d ) )
        $= ( weq wn wffcoplanar wffcol wa wex wffparstrict jca df-parstrict sylanbrc ) ACDKLEFKLZCDEFMZBCDNBEFNOBPLZOZOCDEFQGAUAUDHAUBUCI JRRBCDEFST $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( parstrict implies its first conjunct. $)
    parstrict-outro1
        $p |- ( ParStrict ( a b c d ) -> -. a = b )
        $= ( wffparstrict weq wn wffcoplanar vx wffcol wa wex parstrict-outro simpld ) ABCDEABFGCDFGABCDHIABJICDJKILGKKIABCDMN $.
$}

${
    parstrict-outro1-d.1 $e |- ( ph -> ParStrict ( a b c d ) ) $.
    $( Deductive form of parstrict-outro1. $)
    parstrict-outro1-d
        $p |- ( ph -> -. a = b )
        $= ( wffparstrict weq wn parstrict-outro1 syl ) ABCDEGBCHIFBCDEJK $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( parstrict implies its second conjunct. $)
    parstrict-outro2
        $p |- ( ParStrict ( a b c d ) -> -. c = d )
        $= ( wffparstrict weq wn wffcoplanar vx wffcol wa wex parstrict-outro simprld ) ABCDEABFGCDFGABCDHIABJICDJKILGKIABCDMN $.
$}

${
    parstrict-outro2-d.1 $e |- ( ph -> ParStrict ( a b c d ) ) $.
    $( Deductive form of parstrict-outro2. $)
    parstrict-outro2-d
        $p |- ( ph -> -. c = d )
        $= ( wffparstrict weq wn parstrict-outro2 syl ) ABCDEGDEHIFBCDEJK $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( parstrict implies its third conjunct. $)
    parstrict-outro3
        $p |- ( ParStrict ( a b c d ) -> Coplanar ( a b c d ) )
        $= ( wffparstrict weq wn wffcoplanar vx wffcol wa wex parstrict-outro simprrl syl ) ABCDEABFGZCDFGZABCDHZIABJICDJKILGZKKKRIABCDMPQRSNO $.
$}

${
    parstrict-outro3-d.1 $e |- ( ph -> ParStrict ( a b c d ) ) $.
    $( Deductive form of parstrict-outro3. $)
    parstrict-outro3-d
        $p |- ( ph -> Coplanar ( a b c d ) )
        $= ( wffparstrict wffcoplanar parstrict-outro3 syl ) ABCDEGBCDEHFBCDEIJ $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( ParStrict implies its fourth conjunct. $)
    parstrict-outro4
        $p |- ( ParStrict ( a b c d ) -> -. E. x ( Col ( x a b ) /\ Col ( x c d ) ) )
        $= ( wffparstrict weq wn wffcoplanar wffcol wa wex parstrict-outro simprrr syl ) BCDEFBCGHZDEGHZBCDEIZABCJADEJKALHZKKKSABCDEMPQRSNO $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    parstrict-outro4-d.1 $e |- ( ph -> ParStrict ( a b c d ) ) $.
    $( Deductive form of parstrict-outro4. $)
    parstrict-outro4-d
        $p |- ( ph -> -. E. x ( Col ( x a b ) /\ Col ( x c d ) ) )
        $= ( wffparstrict wffcol wa wex wn parstrict-outro4 syl ) ACDEFHBCDIBEFIJBKLGBCDEFMN $.
$}

par-outro
    $p |- ( Par ( a b c d ) -> ( ParStrict ( a b c d ) \/ ( -. a = b /\ ( -. c = d /\ ( Col ( a c d ) /\ Col ( b c d ) ) ) ) ) )
    $= ( wffpar wffparstrict weq wn wffcol wa wo df-par biimpi ) ABCDEABCDFABGHCDGHACDIBCDIJJJKABCDLM $.

par-intro
    $p |- ( ( ParStrict ( a b c d ) \/ ( -. a = b /\ ( -. c = d /\ ( Col ( a c d ) /\ Col ( b c d ) ) ) ) ) -> Par ( a b c d ) )
    $= ( wffpar wffparstrict weq wn wffcol wa wo df-par biimpri ) ABCDEABCDFABGHCDGHACDIBCDIJJJKABCDLM $.

par-intro1
    $p |- ( ParStrict ( a b c d ) -> Par ( a b c d ) )
    $= ( wffparstrict weq wn wffcol wa wffpar par-intro orcs ) ABCDEABFGCDFGACDHBCDHIIIABCDJABCDKL $.

par-intro2
    $p |- ( ( -. a = b /\ ( -. c = d /\ ( Col ( a c d ) /\ Col ( b c d ) ) ) ) -> Par ( a b c d ) )
    $= ( wffparstrict weq wn wffcol wa wffpar par-intro olcs ) ABCDEABFGCDFGACDHBCDHIIIABCDJABCDKL $.

${
    par-intro2-d.1 $e |- ( ph -> -. a = b ) $.
    par-intro2-d.2 $e |- ( ph -> -. c = d ) $.
    par-intro2-d.3 $e |- ( ph -> Col ( a c d ) ) $.
    par-intro2-d.4 $e |- ( ph -> Col ( b c d ) ) $.
    par-intro2-d
        $p |- ( ph -> Par ( a b c d ) )
        $= ( weq wn wffcol wa wffpar jca32 jca par-intro2 syl ) ABCJKZDEJKZBDELZCDELZMMZMBCDENASUCFATUAUBGHIOPBCDE QR $.
$}

${
    $( Theorem 12.4 of [SST]. $)
    par-reflexivity
        $p |- ( -. a = b -> Par ( a b a b ) )
        $= ( weq wn id wffcol col-id a1i col-id3 par-intro2-d ) ABCDZABABKEZLAABFKABGHBABFKBAIHJ $.
$}

${
    $d a x $.
    $d b x $.
    $d c x $.
    $d d x $.
    $( Theorem 12.5(i) of [SST] $)
    parstrict-symmetry
        $p |- ( ParStrict ( a b c d ) -> ParStrict ( c d a b ) )
        $= ( wffparstrict vx parstrict-outro2 parstrict-outro1 wffcoplanar parstrict-outro3 coplanar-3412 syl wffcol wa wex wn parstrict-outro4 pm3.22 eximi con3i parstrict-intro-d ) ABCDEZFCDABABCDGABCDHUBABCDICDABIABCDJABCDKLUBFABM ZFCDMZNZFOZPUDUCNZFOZPFABCDQUHUFUGUEFUDUCRSTLUA $.
$}

${
    $(  Theorem 12.5(ii) of [SST] $)
    par-symmetry
        $p |- ( Par ( a b c d ) -> Par ( c d a b ) )
        $= ( wffpar wffparstrict weq wn wffcol wa wo par-outro parstrict-symmetry par-intro1 syl simprl col-transitivity col-231 equcomi con3i col-132 anim12i jca anim2i par-intro2 jaoi ) ABCDEABCDFZABGHZCDGZHZACDIZBCDIZJZJZJZKCDABEZABCDL UGUPUOUGCDABFUPABCDMCDABNOUOUJUHCABIZDABIZJZJZJUPU OUJUTUHUJUMPUNUSUHUNUQURUNBCAIUQBCDAQBCAROUNBDAIZU RUNDCGZHZADCIZBDCIZJZJVAUJVCUMVFVBUIDCSTUKVDULVEAC DUABCDUAUBUBBDCAQOBDAROUCUDUCCDABUEOUFO $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Angles
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)


$( Declare CongAng symbol $)
$c CongAng $.

$( Extend wff notation to include CongAng $)
wffcongang $a wff CongAng ( a b c d e f ) $.

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    $( Angles are typically represented as two rays sharing a common vertex. Here, we say two angles are congruent if there exists a2,c2,d2,f2 lying on rays ba,bc,ed,ef respectively such that triangle a2 b c2 is congruent to triangle d2 e f2. $)
    df-congang $a |- ( CongAng ( a b c d e f ) <-> ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ ( -. f = e /\ E. a2 E. c2 E. d2 E. f2 ( Bet ( b a a2 ) /\ ( Cong ( a a2 e d ) /\ ( Bet ( b c c2 ) /\ ( Cong ( c c2 e f ) /\ ( Bet ( e d d2 ) /\ ( Cong ( d d2 b a ) /\ ( Bet ( e f f2 ) /\ ( Cong ( f f2 b c ) /\ Cong ( a2 c2 d2 f2 ) ) ) ) ) ) ) ) ) ) ) ) ) ) $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    $( The definition of CongAng with its last conjuncts grouped as a triple conjunction. ( Proved by Claude Opus 5.6 ) $)
    congang-def-3an
        $p |- ( CongAng ( a b c d e f ) <-> ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ ( -. f = e /\ E. a2 E. c2 E. d2 E. f2 ( Bet ( b a a2 ) /\ ( Cong ( a a2 e d ) /\ ( Bet ( b c c2 ) /\ ( Cong ( c c2 e f ) /\ ( Bet ( e d d2 ) /\ ( Cong ( d d2 b a ) /\ Bet ( e f f2 ) /\ ( Cong ( f f2 b c ) /\ Cong ( a2 c2 d2 f2 ) ) ) ) ) ) ) ) ) ) ) ) )
        $=
          ( wffcongang weq wn wffbetw wffcong wa wex w3a anbi2i exbii 3anass bitr4i
          df-congang ) ABCDEFKABLMZCBLMZDELMZFELMZBAGNZAGEDOZBCHNZCHEFOZEDINZDIBAOZ
          EFJNZFJBCOGHIJOPZPPZPZPZPZPZPZJQZIQZHQZGQZPZPZPZPUDUEUFUGUHUIUJUKULUMUNUO
          RZPZPZPZPZPZJQZIQZHQZGQZPZPZPZPABCDEFGHIJUCWAVHUDVTVGUEVSVFUFVRVEUGVQVDGV
          PVCHVOVBIVNVAJVMUTUHVLUSUIVKURUJVJUQUKVIUPULUMUNUOUASSSSSTTTTSSSSUB $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    congang-outro
        $p |- ( CongAng ( a b c d e f ) -> ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ ( -. f = e /\ E. a2 E. c2 E. d2 E. f2 ( Bet ( b a a2 ) /\ ( Cong ( a a2 e d ) /\ ( Bet ( b c c2 ) /\ ( Cong ( c c2 e f ) /\ ( Bet ( e d d2 ) /\ ( Cong ( d d2 b a ) /\ Bet ( e f f2 ) /\ ( Cong ( f f2 b c ) /\ Cong ( a2 c2 d2 f2 ) ) ) ) ) ) ) ) ) ) ) ) )
        $= ( wffcongang weq wn wffbetw wffcong wa w3a wex congang-def-3an biimpi ) ABCDEFKABLMCBLMDELMFELMBAGNAGEDOBCHNCHEFOEDINDIBAO EFJNFJBCOGHIJOPQPPPPPJRIRHRGRPPPPABCDEFGHIJST $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    congang-outro-1
        $p |- ( CongAng ( a b c d e f ) -> -. a = b )
        $= ( wffcongang weq wn pointa2 wffbetw wffcong pointc2 pointd2 pointf2 wa w3a wex congang-outro simpld ) ABCDEFGABHICBHIDEHIFEHIBAJKAJEDLBCMKCMEFLEDNKDNBAL EFOKFOBCLJMNOLPQPPPPPORNRMRJRPPPABCDEFJMNOST $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    congang-outro-2
        $p |- ( CongAng ( a b c d e f ) -> -. c = b )
        $= ( wffcongang weq wn pointa2 wffbetw wffcong pointc2 pointd2 pointf2 wa w3a wex congang-outro simprld ) ABCDEFGABHICBHIDEHIFEHIBAJKAJEDLBCMKCMEFLEDNKDNBAL EFOKFOBCLJMNOLPQPPPPPORNRMRJRPPABCDEFJMNOST $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    congang-outro-3
        $p |- ( CongAng ( a b c d e f ) -> -. d = e )
        $= ( wffcongang weq wn pointa2 wffbetw wffcong pointc2 pointd2 pointf2 wa w3a wex congang-outro simprrl syl ) ABCDEFGABHIZCBHIZDEHIZFEHIBAJKAJEDLBCMKCMEFLEDNKDN BALEFOKFOBCLJMNOLPQPPPPPORNRMRJRPZPPPUDABCDEFJMNOS UBUCUDUETUA $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    congang-outro-4
        $p |- ( CongAng ( a b c d e f ) -> -. f = e )
        $= ( wffcongang weq wn pointa2 wffbetw wffcong pointc2 pointd2 pointf2 wa w3a wex congang-outro simprrl simpl2im ) ABCDEFGABHICBHIZDEHIZFEHIZBAJKAJEDLBCMKCMEFLEDNKDN BALEFOKFOBCLJMNOLPQPPPPPORNRMRJRZPPPUDABCDEFJMNOSU BUCUDUETUA $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    congang-outro-5
        $p |- ( CongAng ( a b c d e f ) -> E. a2 E. c2 E. d2 E. f2 ( Bet ( b a a2 ) /\ ( Cong ( a a2 e d ) /\ ( Bet ( b c c2 ) /\ ( Cong ( c c2 e f ) /\ ( Bet ( e d d2 ) /\ ( Cong ( d d2 b a ) /\ Bet ( e f f2 ) /\ ( Cong ( f f2 b c ) /\ Cong ( a2 c2 d2 f2 ) ) ) ) ) ) ) ) )
        $= ( wffcongang weq wn wffbetw wffcong wa w3a wex congang-outro simprrr simpl2im ) ABCDEFKABLMCBLMZDELMZFELMZBAGNAGEDOBCHNCHEFOEDINDI BAOEFJNFJBCOGHIJOPQPPPPPJRIRHRGRZPPPUEABCDEFGHIJSU BUCUDUETUA $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    congang-intro
        $p |- ( ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ ( -. f = e /\ E. a2 E. c2 E. d2 E. f2 ( Bet ( b a a2 ) /\ ( Cong ( a a2 e d ) /\ ( Bet ( b c c2 ) /\ ( Cong ( c c2 e f ) /\ ( Bet ( e d d2 ) /\ ( Cong ( d d2 b a ) /\ Bet ( e f f2 ) /\ ( Cong ( f f2 b c ) /\ Cong ( a2 c2 d2 f2 ) ) ) ) ) ) ) ) ) ) ) ) -> CongAng ( a b c d e f ) )
        $= ( wffcongang weq wn wffbetw wffcong wa w3a wex congang-def-3an biimpri ) ABCDEFKABLMCBLMDELMFELMBAGNAGEDOBCHNCHEFOEDINDIBAO EFJNFJBCOGHIJOPQPPPPPJRIRHRGRPPPPABCDEFGHIJST $.
$}

${
    lemma-congang-def-ray-elim.1 $e |- ( ph -> ( Bet ( b a a2 ) /\ ( Cong ( a a2 e d ) /\ ( Bet ( b c c2 ) /\ ( Cong ( c c2 e f ) /\ ( Bet ( e d d2 ) /\ ( Cong ( d d2 b a ) /\ Bet ( e f f2 ) /\ ( Cong ( f f2 b c ) /\ Cong ( a2 c2 d2 f2 ) ) ) ) ) ) ) ) ) $.
    lemma-congang-def-ray-elim.2 $e |- ( ph -> -. a = b ) $.
    lemma-congang-def-ray-elim.3 $e |- ( ph -> -. c = b ) $.
    lemma-congang-def-ray-elim.4 $e |- ( ph -> -. d = e ) $.
    lemma-congang-def-ray-elim.5 $e |- ( ph -> -. f = e ) $.
    lemma-congang-def-ray-elim
        $p |- ( ph -> ( Ray ( b a a2 ) /\ ( Ray ( b c c2 ) /\ ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( a2 b c2 C3 d2 e f2 ) ) ) ) ) )
        $= ( wffray wffcong3 wa weq equcomi nsyl wffbetw wffcong w3a simpld betw-implies-ray-d simprrl syl adantl simpl2im simprr2 ad2antll betw-sym-d simprr1 cong-3421 simprld cong-rhs-d segment-addition-d cong-lhs-d simpr3l simpr3r cong3-intro jca32 ) ABHCQDICQEJFQZGKFQZHCIJFKRZSSACBHABCTCBTMCBUAUBACB HUCZBHFEUDZCDIUCZDIFGUDZFEJUCZEJCBUDZFGKUCZGKCDUDZ HIJKUDZSZUEZSZSZSZSZLUFZUGACDIADCTCDTNCDUAUBAVHWBS VJLVHVIVJVTUHUIZUGAVEVFVGAFEJAEFTFETOFEUAUBAVHWBVL LWAVLVIVJVKVLVRUHUJUKZUGAFGKAGFTFGTPFGUAUBAVHWBVNL VTVNVIVJVMVNVQVLVKULUMUKZUGAHCIJFKACHJFACBHJEFWCAF EJWEUNAVMCBJEUDAVHWBVMLVTVMVIVJVMVNVQVLVKUOUMUKEJC BUPUIABHFEAVHVIWALUQURUSUTACIKFACDIKGFWDAFGKWFUNAV OCDKGUDAVHWBVOLWAVOVIVSVOVJVKVOVPVMVNVLVAUMUJUKGKC DUPUIADIFGAVHWBVKLVIVJVKVSUHUKURUSURAVHWBVPLWAVPVI VSVPVJVKVOVPVMVNVLVBUMUJUKVCVDVD $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    $d ph a2 $.
    $d ph c2 $.
    $d ph d2 $.
    $d ph f2 $.
    congang-def-ray-elim-d.1 $e |- ( ph -> CongAng ( a b c d e f ) ) $.
    congang-def-ray-elim-d        $p |- ( ph -> ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ E. a2 E. c2 E. d2 E. f2 ( Ray ( b a a2 ) /\ ( Ray ( b c c2 ) /\ ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( a2 b c2 C3 d2 e f2 ) ) ) ) ) ) ) ) )
        $= ( weq wn wffray wffcong3 wa wex wffcongang congang-outro-1 syl congang-outro-2 congang-outro-3 wffbetw wffcong w3a congang-outro-5 simpr adantr congang-outro-4 lemma-congang-def-ray-elim ex 2eximdv mpd jca32 jca ) ABCMNZDCMNZEFMNZBHCODICOEJFOGKFOHCIJFKPQQQQZKRJRZI RHRZQQABCDEFGSZUQLBCDEFGTUAZAURUSVBAVCURLBCDEFGUBU AZAVCUSLBCDEFGUCUAZACBHUDBHFEUECDIUDDIFGUEFEJUDEJC BUEFGKUDGKCDUEHIJKUEQUFQQQQQZKRJRZIRHRZVBAVCVILBCD EFGHIJKUGUAAVHVAHIAVGUTJKAVGUTAVGQBCDEFGHIJKAVGUHA UQVGVDUIAURVGVEUIAUSVGVFUIAGFMNZVGAVCVJLBCDEFGUJUA UIUKULUMUMUNUOUP $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 $.
    $d a c2 $.
    $d a d2 $.
    $d a f2 $.
    $d b c2 $.
    $d b d2 $.
    $d b f2 $.
    $d c c2 $.
    $d c d2 $.
    $d c f2 $.
    $d d d2 $.
    $d d f2 $.
    $d e f2 $.
    $d f f2 $.
    $d a2 b $.
    $d a2 c $.
    $d a2 d $.
    $d a2 e $.
    $d a2 f $.
    $d c2 d $.
    $d c2 e $.
    $d c2 f $.
    $d d2 e $.
    $d d2 f $.
    $( Step (2) -> (3) in the proof of Theorems 11.3 and 11.4 of [SST]. $)
    congang-def-ray-elim
        $p |- ( CongAng ( a b c d e f ) -> ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ E. a2 E. c2 E. d2 E. f2 ( Ray ( b a a2 ) /\ ( Ray ( b c c2 ) /\ ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( a2 b c2 C3 d2 e f2 ) ) ) ) ) ) ) ) )
        $= ( wffcongang id congang-def-ray-elim-d ) ABCDEFKZABCDEFGHIJNLM $.
$}

${
    $d a a2 c2 d2 f2 x y z w $.
    $d b a2 c2 d2 f2 x y z w $.
    $d c a2 c2 d2 f2 x y z w $.
    $d d a2 c2 d2 f2 x y z w $.
    $d e a2 c2 d2 f2 x y z w $.
    $d f a2 c2 d2 f2 x y z w $.
    $( Step (3) -> (4) in the proof of Theorems 11.3 and 11.4 of [SST]. If the rays of two angles carry congruent triples, then any points at matching distances on the rays are equally far apart. ( Proved by Claude Opus 5.6 ) $)
    congang-def-ray-to-all
        $p |- ( ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ E. a2 E. c2 E. d2 E. f2 ( Ray ( b a a2 ) /\ ( Ray ( b c c2 ) /\ ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( a2 b c2 C3 d2 e f2 ) ) ) ) ) ) ) ) -> ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ ( -. f = e /\ A. x A. y A. z A. w ( ( Ray ( b a x ) /\ ( Ray ( b c y ) /\ ( Ray ( e d z ) /\ ( Ray ( e f w ) /\ ( Cong ( b x e z ) /\ Cong ( b y e w ) ) ) ) ) ) -> Cong ( x y z w ) ) ) ) ) ) )
        $= ( weq wn wffray wffcong3 wa wex wffcong wi wal id simpld simprd jca
          df-ray-outro1 syl adantr ray-symmetric simpr ray-transitivity df-cong3
          sylib cong-2143-d ray-cong-d ex alrimiv exlimdv sylc )
          EFOPZGFOPZHIOPZEKFQZGLFQZHMIQZJNIQZKFLMINRZSZSZSZSZNTZMTZLTZKTZSZSZSZVBVCV
          DSZSZVQVBVCVDJIOPZEAFQZGBFQZHCIQZJDIQZFAICUAZFBIDUAZSZSZSZSZSZABCDUAZUBZDU
          CZCUCZBUCZAUCZSZSZSZSZVTVBWAVTVBVSVTUDZUEVTVCVDVTVCVRVTVBVSXEUFZUEVTVDVQVT
          VCVRXFUFZUEUGUGVTVDVQXGUFWBVPXDKWBVOXDLWBVNXDMWBVMXDNWBVMXDWBVMSZVBXCXHVBW
          AXHWBVMXHUDZUEZUEXHVCXBXHVCVDXHVBWAXJUFZUEXHVDXAXHVCVDXKUFXHWCWTXHVHWCXHVH
          VIXHVGVJXHVFVKXHVEVLXHWBVMXIUFZUFZUFZUFZUEZJNIUHUIXHWSAXHWRBXHWQCXHWPDXHWN
          WOXHWNSZBADCXQLFANICBDXQLGFQZWESLBFQXQXRWEXQVFXRXHVFWNXHVFVKXMUEUJGLFUKUIX
          QWEWLXQWDWMXHWNULZUFZUEUGLGBFUMUIXQNJIQZWGSNDIQXQYAWGXQVHYAXHVHWNXPUJJNIUK
          UIXQWGWJXQWFWKXQWEWLXTUFZUFZUEUGNJDIUMUIXHFLINUAZWNXHKFMIUAZYDXHYEYDSZKLMN
          UAZXHVIYFYGSXHVHVIXOUFKFLMINUNUOZUEZUFUJZXQWHWIXQWGWJYCUFZUFXQWHWIYKUEZXQA
          LCNXQKFLMINACXQKEFQZWDSKAFQXQYMWDXQVEYMXHVEWNXHVEVLXLUEUJEKFUKUIXQWDWMXSUE
          UGKEAFUMUIXQMHIQZWFSMCIQXQYNWFXQVGYNXHVGWNXHVGVJXNUEUJHMIUKUIXQWFWKYBUEUGM
          HCIUMUIXQKFMIXHYEWNXHYEYDYIUEUJUPYLYJXHYGWNXHYFYGYHUFUJUQUPUQUPURUSUSUSUSU
          GUGUGUGURUTUTUTUTVA $.
$}

${
    $d a a2 c2 d2 f2 $.
    $d b a2 c2 d2 f2 $.
    $d c a2 c2 d2 f2 $.
    $d d a2 c2 d2 f2 $.
    $d e a2 c2 d2 f2 $.
    $d f a2 c2 d2 f2 $.
    $( Step (4) -> (2) in the proof of Theorems 11.3 and 11.4 of [SST]. If points at matching distances on the rays are always equally far apart, then the angles are congruent. ( Proved by Claude Opus 5.6 ) $)
    congang-def-all-intro
        $p |- ( ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ ( -. f = e /\ A. a2 A. c2 A. d2 A. f2 ( ( Ray ( b a a2 ) /\ ( Ray ( b c c2 ) /\ ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( Cong ( b a2 e d2 ) /\ Cong ( b c2 e f2 ) ) ) ) ) ) -> Cong ( a2 c2 d2 f2 ) ) ) ) ) ) -> CongAng ( a b c d e f ) )
        $= ( weq wn wffray wffcong wa wi wal wffbetw wex wffcongang id simpld simprd
          jca ax-A4 a1i adantr equcomi con3i syl simpr betw-implies-ray-d betw-sym-d
          cong-3421-d cong-rhs-d segment-addition-d ex eximdv mpd alimi exim sylc
          df-congang sylibr )
          ABKZLZCBKZLZDEKZLZFEKZLZAGBMZCHBMZDIEMZFJEMZBGEINZBHEJNZOZOZOZOZOZGHIJNZPZ
          JQZIQZHQZGQZOZOZOZOZVFVHVJVLBAGRZAGEDNZBCHRZCHEFNZEDIRZDIBANZEFJRZFJBCNZWD
          OZOZOZOZOZOZOZOZJSZISZHSZGSZOZOZOZOABCDEFTWMVFXPWMVFWLWMUAZUBZWMVHXOWMVHWK
          WMVFWLXQUCZUBZWMVJXNWMVJWJWMVHWKXSUCZUBZWMVLXMWMVLWIWMVJWJYAUCZUBZWMWIWCWN
          WOWPWQWRWSWTXAOZOZOZOZOZOZOZOZJSZISZHSZGSZXMWMVLWIYCUCWMVFVHVJVLOZOZOZYPWM
          VFYRXRWMVHYQXTWMVJVLYBYDUDUDUDYSWNWOOZGSZYPUUAYSGAEDBUEUFYSYTYOGYSYTYOYSYT
          OZWPWQOZHSZYOUUDUUBHCEFBUEUFUUBUUCYNHUUBUUCYNUUBUUCOZWRWSOZISZYNUUGUUEIDBA
          EUEUFUUEUUFYMIUUEUUFYMUUEUUFOZYEJSZYMUUIUUHJFBCEUEUFUUHYEYLJUUHYEYLUUHYEOZ
          WCYKUUJVMWBUUJBAGUUJVFBAKZLUUHVFYEUUEVFUUFUUBVFUUCYSVFYTYSVFYRYSUAZUBUGUGU
          GUGUUKVEBAUHUIUJUUHWNYEUUEWNUUFUUBWNUUCUUBWNWOYSYTUKZUBUGUGUGZULUUJVNWAUUJ
          BCHUUJVHBCKZLUUHVHYEUUEVHUUFUUBVHUUCYSVHYTYSVHYQYSVFYRUULUCZUBUGUGUGUGUUOV
          GBCUHUIUJUUHWPYEUUEWPUUFUUEWPWQUUBUUCUKZUBUGUGZULUUJVOVTUUJEDIUUJVJEDKZLUU
          HVJYEUUEVJUUFUUBVJUUCYSVJYTYSVJVLYSVHYQUUPUCZUBUGUGUGUGUUSVIEDUHUIUJUUHWRY
          EUUHWRWSUUEUUFUKZUBUGZULUUJVPVSUUJEFJUUJVLEFKZLUUHVLYEUUEVLUUFUUBVLUUCYSVL
          YTYSVJVLUUTUCUGUGUGUGUVCVKEFUHUIUJUUJWTXAUUHYEUKZUBZULUUJVQVRUUJBGIEUUJBAG
          IDEUUNUUJEDIUVBUMUUJDIBAUUHWSYEUUHWRWSUVAUCUGZUNUUJAGEDUUHWOYEUUEWOUUFUUBW
          OUUCUUBWNWOUUMUCUGUGUGZUOUPUOUUJBHJEUUJBCHJFEUURUUJEFJUVEUMUUJFJBCUUJWTXAU
          VDUCUNUUJCHEFUUHWQYEUUEWQUUFUUEWPWQUUQUCUGUGZUOUPUOUDUDUDUDUDUUJWNYJUUNUUJ
          WOYIUVGUUJWPYHUURUUJWQYGUVHUUJWRYFUVBUUJWSYEUVFUVDUDUDUDUDUDUDUDUQURUSUQUR
          USUQURUSUQURUSUJWIYOXLPZGQYPXMPWHUVIGWHYNXKPZHQUVIWGUVJHWGYMXJPZIQUVJWFUVK
          IWFYLXIPZJQUVKWEUVLJWEYLXIWEYLOZWNXHUVMWNYJUVMWCYKUVMWEYLUVMUAZUCZUCZUBUVM
          WOXGUVMWOYIUVMWNYJUVPUCZUBUVMWPXFUVMWPYHUVMWOYIUVQUCZUBUVMWQXEUVMWQYGUVMWP
          YHUVRUCZUBUVMWRXDUVMWRYFUVMWQYGUVSUCZUBUVMWSXCUVMWSYEUVMWRYFUVTUCZUBUVMWTX
          BUVMWTXAUVMWSYEUWAUCZUBUVMXAWDUVMWTXAUWBUCUVMWCWDUVMWCYKUVOUBUVMWEYLUVNUBU
          SUDUDUDUDUDUDUDUDUQUTYLXIJVAUJUTYMXJIVAUJUTYNXKHVAUJUTYOXLGVAUJVBUDUDUDUDA
          BCDEFGHIJVCVD $.
$}

${
    $d a a2 c2 d2 f2 x y z w $.
    $d b a2 c2 d2 f2 x y z w $.
    $d c a2 c2 d2 f2 x y z w $.
    $d d a2 c2 d2 f2 x y z w $.
    $d e a2 c2 d2 f2 x y z w $.
    $d f a2 c2 d2 f2 x y z w $.
    $( Theorem 11.3 of [SST]. Two angles are congruent if and only if there are congruent triples of points on their rays. ( Proved by Claude Opus 5.6 ) $)
    congang-def-ray
        $p |- ( CongAng ( a b c d e f ) <-> ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ E. a2 E. c2 E. d2 E. f2 ( Ray ( b a a2 ) /\ ( Ray ( b c c2 ) /\ ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( a2 b c2 C3 d2 e f2 ) ) ) ) ) ) ) ) )
        $= ( wffcongang weq wn wffray wffcong3 wa wex congang-def-ray-elim vx vy vz
          vw wffcong wi wal congang-def-ray-to-all congang-def-all-intro syl impbii
          )
          ABCDEFKZABLMZCBLMZDELMZAGBNCHBNDIENFJENGBHIEJOPPPPJQIQHQGQPPPZABCDEFGHIJRU
          NUKULUMFELMASBNCTBNDUAENFUBENBSEUAUCBTEUBUCPPPPPSTUAUBUCUDUBUEUAUETUESUEPP
          PPUJSTUAUBABCDEFGHIJUFABCDEFSTUAUBUGUHUI $.
$}

${
    $d a a2 c2 d2 f2 x y z w $.
    $d b a2 c2 d2 f2 x y z w $.
    $d c a2 c2 d2 f2 x y z w $.
    $d d a2 c2 d2 f2 x y z w $.
    $d e a2 c2 d2 f2 x y z w $.
    $d f a2 c2 d2 f2 x y z w $.
    $( Theorem 11.4 of [SST]. Two angles are congruent if and only if points at matching distances on their rays are always equally far apart. ( Proved by Claude Opus 5.6 ) $)
    congang-def-all
        $p |- ( CongAng ( a b c d e f ) <-> ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ ( -. f = e /\ A. a2 A. c2 A. d2 A. f2 ( ( Ray ( b a a2 ) /\ ( Ray ( b c c2 ) /\ ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( Cong ( b a2 e d2 ) /\ Cong ( b c2 e f2 ) ) ) ) ) ) -> Cong ( a2 c2 d2 f2 ) ) ) ) ) ) )
        $= ( wffcongang weq wn wffray wffcong wa wi wal vx vy vz vw wffcong3 wex
          congang-def-ray-elim congang-def-ray-to-all syl congang-def-all-intro
          impbii )
          ABCDEFKZABLMZCBLMZDELMZFELMAGBNCHBNDIENFJENBGEIOBHEJOPPPPPGHIJOQJRIRHRGRPP
          PPZUJUKULUMASBNCTBNDUAENFUBENSBTUAEUBUCPPPPUBUDUAUDTUDSUDPPPUNABCDEFSTUAUB
          UEGHIJABCDEFSTUAUBUFUGABCDEFGHIJUHUI $.
$}

${
    $d a2 c2 d2 f2 $.
    $d a a2 $.
    $d a c2 $.
    $d a d2 $.
    $d a f2 $.
    $d b c2 $.
    $d b d2 $.
    $d b f2 $.
    $d c c2 $.
    $d c d2 $.
    $d c f2 $.
    $d d d2 $.
    $d d f2 $.
    $d e f2 $.
    $d f f2 $.
    $d a2 b $.
    $d a2 c $.
    $d a2 d $.
    $d a2 e $.
    $d a2 f $.
    $d c2 d $.
    $d c2 e $.
    $d c2 f $.
    $d d2 e $.
    $d d2 f $.
    congang-def-ray-intro
        $p |- ( ( -. a = b /\ ( -. c = b /\ ( -. d = e /\ E. a2 E. c2 E. d2 E. f2 ( Ray ( b a a2 ) /\ ( Ray ( b c c2 ) /\ ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( a2 b c2 C3 d2 e f2 ) ) ) ) ) ) ) ) -> CongAng ( a b c d e f ) )
        $= ( wffcongang weq wn wffray wffcong3 wa wex congang-def-ray biimpri ) ABCDEFKABLMCBLMDELMAGBNCHBNDIENFJENGBHIEJOPPPPJQIQ HQGQPPPABCDEFGHIJRS $.
$}

${
    $d a a3 b3 c3 d3 d2 f2 x y z w $.
    $d b a3 b3 c3 d3 d2 f2 x y z w $.
    $d c a3 b3 c3 d3 d2 f2 x y z w $.
    $d d a3 b3 c3 d3 d2 f2 x y z w $.
    $d e a3 b3 c3 d3 d2 f2 x y z w $.
    $d f a3 b3 c3 d3 d2 f2 x y z w $.
    $( Modified with fewer existentials. ( Proved by Claude Opus 5.6 ) $)
    congang-def-4
        $p |- ( CongAng ( a b c d e f ) <-> E. d2 E. f2 ( Ray ( e d d2 ) /\ ( Ray ( e f f2 ) /\ ( a b c C3 d2 e f2 ) ) ) )
        $= ( wffcongang wffray wffcong3 wa wex pointa3 pointc3 pointb3 pointd3 weq wn
          id congang-def-ray-elim syl simprd wffbetw wo wffcong simpld adantr
          equcomi con3i segment-construction-connectivity congang-outro-4 simpr
          cong-4321-d cong-diff-d df-ray-intro-d cong-sym-d ray-symmetric jca
          ray-transitivity df-cong3 sylib cong-2143-d ray-cong-d cong3-intro ex
          eximdv mpd exlimdv vx vy vz vw wi wal df-ray-outro2 cong-diff2-d
          df-ray-outro1 alrimiv congang-def-all-intro exlimivv impbii )
          ABCDEFIZDGEJZFHEJZABCGEHKZLZLZHMZGMZWCANBJZCOBJZDPEJZFQEJZNBOPEQKZLZLZLZLZ
          QMZPMZOMZNMZWJWCDERZSZXCWCCBRSZXEXCLZWCABRSZXFXGLZWCWCXHXILWCTZABCDEFNOPQU
          AUBZUCZUCZUCWCXBWJNWCXAWJOWCWTWJPWCWSWJQWCWSWJWCWSLZEDGUDEGDUDUEZEGBAUFZLZ
          GMZWJXNEDRZSZXRXNXEXTWCXEWSWCXEXCXMUGUHZXSXDEDUIUJUBGEDBAUKUBXNXQWIGXNXQWI
          XNXQLZEFHUDEHFUDUEZEHBCUFZLZHMZWIYBEFRZSZYFYBFERZSZYHXNYJXQWCYJWSWCWCYJXJA
          BCDEFULUBUHUHZYGYIEFUIUJUBHEFBCUKUBYBYEWHHYBYEWHYBYELZWDWGYLDGEYBXEYEXNXEX
          QYAUHUHYLABGEYLEGBAYBXPYEYBXOXPXNXQUMZUCUHZUNZYBXHYEXNXHXQWCXHWSWCXHXIXKUG
          UHUHUHUOYBXOYEYBXOXPYMUGUHUPZYLWEWFYLFHEYBYJYEYKUHYLCBHEYLEHBCYLYCYDYBYEUM
          ZUCZUNYBXFYEXNXFXQWCXFWSWCXFXGXLUGUHUHUHUOYLYCYDYQUGUPZYLABCGEHYOYLEHBCYRU
          QZYLCAHGYLOBAQEGCHYLWLOCBJYBWLYEXNWLXQXNWLWQXNWKWRWCWSUMZUCZUGUHUHCOBURUBY
          LQFEJZWELQHEJYLUUCWEYLWNUUCYBWNYEXNWNXQXNWNWOXNWMWPXNWLWQUUBUCZUCZUGUHUHFQ
          EURUBYSUSQFHEUTUBYBBOEQUFZYEXNUUFXQXNNBPEUFZUUFXNUUGUUFLZNOPQUFZXNWOUUHUUI
          LXNWNWOUUEUCNBOPEQVAVBZUGZUCUHUHZYTYLEGBAYNUQZYLAOGQYLNBOPEQAGYLWKNABJYBWK
          YEXNWKXQXNWKWRUUAUGUHUHANBURUBYLPDEJZWDLPGEJYLUUNWDYLWMUUNYBWMYEXNWMXQXNWM
          WPUUDUGUHUHDPEURUBYPUSPDGEUTUBYLNBPEYBUUGYEXNUUGXQXNUUGUUFUUKUGUHUHVCUUMUU
          LYBUUIYEXNUUIXQXNUUHUUIUUJUCUHUHVDVCVDVCVEUSUSVFVGVHVFVGVHVFVIVIVIVIVHWHWC
          GHWHXHXFXEYJAVJBJZCVKBJZDVLEJZFVMEJZBVJEVLUFZBVKEVMUFZLZLZLZLZLZVJVKVLVMUF
          ZVNZVMVOZVLVOZVKVOZVJVOZLZLZLZLWCWHXHUVNWHABGEWHABGEUFZBCEHUFZWHUVOUVPLZAC
          GHUFZWHWFUVQUVRLWHWEWFWHWDWGWHTZUCZUCABCGEHVAVBZUGZUGZWHWDGERSWHWDWGUVSUGZ
          DGEVPUBVQWHXFUVMWHCBHEWHBCEHWHUVOUVPUWBUCZVCWHWEHERSWHWEWFUVTUGZFHEVPUBVQW
          HXEUVLWHWDXEUWDDGEVRUBWHYJUVKWHWEYJUWFFHEVRUBWHUVJVJWHUVIVKWHUVHVLWHUVGVMW
          HUVEUVFWHUVELZVKVJVMVLUWGCBVJHEVLVKVMUWGUUPUVCUWGUUOUVDWHUVEUMZUCZUGUWGHFE
          JZUURLHVMEJUWGUWJUURUWGWEUWJWHWEUVEUWFUHFHEURUBUWGUURUVAUWGUUQUVBUWGUUPUVC
          UWIUCZUCZUGUSHFVMEUTUBWHUVPUVEUWEUHZUWGUUSUUTUWGUURUVAUWLUCZUCUWGUUSUUTUWN
          UGZUWGVJCVLHUWGABCGEHVJVLUWGUUOUVDUWHUGUWGGDEJZUUQLGVLEJUWGUWPUUQUWGWDUWPW
          HWDUVEUWDUHDGEURUBUWGUUQUVBUWKUGUSGDVLEUTUBUWGABGEWHUVOUVEUWCUHVCUWOUWMWHU
          VRUVEWHUVQUVRUWAUCUHVDVCVDVCVFVSVSVSVSUSUSUSUSABCDEFVJVKVLVMVTUBWAWB $.
$}

${
    $d b d2 f2 $.
    $d ph d2 f2 $.
    $d a d2 f2 $.
    $d c d2 f2 $.
    congang-reflexivity.1 $e |- ( ph -> -. a = b ) $.
    congang-reflexivity.2 $e |- ( ph -> -. c = b ) $.
    congang-reflexivity-d
        $p |- ( ph -> CongAng ( a b c a b c ) )
        $= ( pointd2 wffray pointf2 wffcong3 wa wex wffcongang weq ax6evr exdistrv mpbir2an wn ray-reflexivity syl pred-ray-3 syl5com adantrd adantld wi wffcong cong-equal-inference cong-2143-d adantr adantl ax-predC3 impel cong3-intro a1i jcad 2eximdv mpi congang-def-4 sylibr ) ABGCHZDICHZBCDGCIJZKZKZILGLZBCDBCDMABGNZDINZKZILGL ZVEVIVFGLVGILGBOIDOVFVGGIPQAVHVDGIAVHUTVCAVFUTVGAB BCHZVFUTABCNRVJEBCSTBGBCUAUBUCAVHVAVBAVGVAVFADDCHZ VGVAADCNRVKFDCSTDIDCUAUBUDVHVBUEAVHBCDGCIVFBCGCUFV GVFCBCGBGCUGUHUIVGCDCIUFVFDICUGUJVFBDBIUFBDGIUFVGB GBDIUKDIBUGULUMUNUOUOUPUQBCDBCDGIURUS $.
$}

${
    $( Theorem 11.6 of [SST]. $)
    congang-reflexivity
        $p |- ( ( -. a = b /\ -. c = b ) -> CongAng ( a b c a b c ) )
        $= ( weq wn wa simpl simpr congang-reflexivity-d ) ABDEZCBDEZFABCJKGJKHI $.
$}

${
    $d a2 a $.
    $d a2 b $.
    $d a2 c $.
    $d a2 d $.
    $d a2 e $.
    $d a2 f $.
    $d a2 g $.
    $d a2 h $.
    $d c2 a $.
    $d c2 b $.
    $d c2 c $.
    $d c2 d $.
    $d c2 e $.
    $d c2 f $.
    $d c2 g $.
    $d c2 h $.
    $d d2 a $.
    $d d2 b $.
    $d d2 c $.
    $d d2 d $.
    $d d2 e $.
    $d d2 f $.
    $d d2 g $.
    $d d2 h $.
    $d f2 a $.
    $d f2 b $.
    $d f2 c $.
    $d f2 d $.
    $d f2 e $.
    $d f2 f $.
    $d f2 g $.
    $d f2 h $.
    $d a2 c2 d2 f2 $.
    $( Angle congruence is symmetric. Theorem 11.7 of [SST]. $)
    congang-sym
        $p |- ( CongAng ( a b c d e f ) -> CongAng ( d e f a b c ) )
      $=
      ( pointd2 pointf2 pointa2 pointc2 wffcongang weq wn wffray wa
      wex simprd simpld syl jca wffcong3 congang-def-ray-elim id exlimivv sylib
      df-ray-outro1 cong3-sym-d 2eximi exrot4 congang-def-ray-intro ) ABCDEFKZD
      ELMZFELMZABLMZDGENZFHENZAIBNZCJBNZGEHIBJUAZOZOZOZOZJPIPHPGPZOZOZODEFABCKU
      KULVFUKULUQURUOUPIBJGEHUAZOZOZOZOZHPGPZJPIPZUKCBLMZULVMOZUKUNVNVOOZABCDEF
      IJGHUBZQQZRUKUMVEUKVMUMUKULVMVRQZVLUMIJVKUMGHVKUPUMVKUPVGVKUOVHVKURVIVKUQ
      VJVKUCZQZQZQZRZFHEUFSUDUDSUKUNVDUKUNVPVQRUKVMVDVSVMVCHPGPZJPIPVDVLWEIJVKV
      CGHVKUOVBVKUOVHWBRVKUPVAWDVKUQUTVKUQVJVTRVKURUSVKURVIWARVKIBJGEHVKUPVGWCQ
      UGTTTTUHUHVCIJGHUIUESTTTDEFABCGHIJUJS $.
$}

${
    $d a2 a $.
    $d a2 b $.
    $d a2 c $.
    $d a2 d $.
    $d a2 e $.
    $d a2 f $.
    $d a2 g $.
    $d a2 h $.
    $d c2 a $.
    $d c2 b $.
    $d c2 c $.
    $d c2 d $.
    $d c2 e $.
    $d c2 f $.
    $d c2 g $.
    $d c2 h $.
    $d d2 a $.
    $d d2 b $.
    $d d2 c $.
    $d d2 d $.
    $d d2 e $.
    $d d2 f $.
    $d d2 g $.
    $d d2 h $.
    $d f2 a $.
    $d f2 b $.
    $d f2 c $.
    $d f2 d $.
    $d f2 e $.
    $d f2 f $.
    $d f2 g $.
    $d f2 h $.
    $d a2 c2 d2 f2 $.
    $( An angle congruence only depends on the rays of the first angle. Part of Theorem 11.10 of [SST]. $)
    congang-ray
        $p |- ( ( CongAng ( a b c d e f ) /\ ( Ray ( b a g ) /\ Ray ( b c h ) ) ) -> CongAng ( g b h d e f ) )
      $=
      ( pointa2 pointc2 pointd2 pointf2 wffray wa weq wn wex simprd
      simpld syl wffcongang id df-ray-outro2 congang-def-ray-elim ray-symmetric
      wffcong3 ray-transitivity syl2anc jca 2eximdv mpd congang-def-ray-intro
      ex ) ABCDEFUAZAGBMZCHBMZNZNZGBOPZHBOPZDEOPZGIBMZHJBMZDKEMFLEMIBJKELUFNNZN
      ZNZLQKQZJQIQZNZNZNGBHDEFUAURUSVJURUOUSURUOUPURUNUQURUBZRZSAGBUCTURUTVIURU
      PUTURUOUPVLRCHBUCTURVAVHURVAAIBMZCJBMZVDNZNZLQKQZJQIQZURCBOPZVAVRNZURABOP
      ZVSVTNZURUNWAWBNURUNUQVKSABCDEFIJKLUDTRRZSURVRVHURVAVRWCRURVQVGIJURVPVFKL
      URVPVFURVPNZVBVEWDGABMZVMVBWDUOWEWDUOUPWDUNUQWDURVPWDUBZSRZSAGBUETWDVMVOW
      DURVPWFRZSGAIBUGUHWDVCVDWDHCBMZVNVCWDUPWIWDUOUPWGRCHBUETWDVNVDWDVMVOWHRZS
      HCJBUGUHWDVNVDWJRUIUIUMUJUJUKUIUIUIGBHDEFIJKLULT $.
$}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    Circles
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Declare OnCircle symbol $)
$c OnCircle $.

$( Extend wff notation to include OnCircle $)
wffonc $a wff OnCircle ( p o r ) $.

$( A point 'p' is on the circle with center 'o' and radius 'r'. $)
df-oncirc $a |- ( OnCircle ( p o r ) <-> Cong ( o p o r ) ) $.

predOC1
    $p |- ( x = y -> ( OnCircle ( x o r ) -> OnCircle ( y o r ) ) )
    $= ( weq wffcong wffonc ax-predC2 df-oncirc 3imtr4g ) ABECACDFCBCDFCADGCBDGABCCDHCADICBDIJ $.

predOC2
    $p |- ( x = y -> ( OnCircle ( p x r ) -> OnCircle ( p y r ) ) )
    $= ( weq wffcong wffonc ax-predC1 ax-predC3 syld df-oncirc 3imtr4g ) ABEZACADFZBCBDFZACDGBCDGMNBCADFOABCADHABBCDIJACDKB CDKL $.

predOC3
    $p |- ( x = y -> ( OnCircle ( p o x ) -> OnCircle ( p o y ) ) )
    $= ( weq wffcong wffonc ax-predC4 df-oncirc 3imtr4g ) ABECDCAFCDCBFCDAGCDBGABCDCHCDAICDBIJ $.

oncircle-intro
    $p |- ( Cong ( a p a b ) -> OnCircle ( p a b ) )
    $= ( wffonc wffcong df-oncirc biimpri ) ACBDACABEACBFG $.

oncircle-outro
    $p |- ( OnCircle ( p a b ) -> Cong ( a p a b ) )
    $= ( wffonc wffcong df-oncirc biimpi ) ACBDACABEACBFG $.

oncircle-identity
    $p |- OnCircle ( b a b )
    $= ( wffonc wffcong cong-ref df-oncirc mpbir ) ABBCABABDABEABBFG $.

oncircle-symmetry
    $p |- ( OnCircle ( p a b ) -> OnCircle ( b a p ) )
    $= ( wffcong wffonc cong-sym df-oncirc 3imtr4i ) ACABDABACDACBEABCEACABFACBGABCGH $.

${
    $( If ` a ` and ` b ` lie on the same circle with center ` o ` , then ` a ` lies on the circle with radius ` b ` and center ` o `. $)
    oncircle-transitivity
        $p |- ( ( OnCircle ( a o r ) /\ OnCircle ( b o r ) ) -> OnCircle ( a o b ) )
        $= ( wffonc wa wffcong oncircle-outro anim12i ax-a2-sym oncircle-intro 3syl ) CADEZCBDEZFCACDGZCBCDGZFCACBGCABEMONPCDAHCDBHICDCA CBJCBAKL $.
$}

${
    $( If ` a ` is a point on the circle with center ` o ` and radius ` r ` , then reflecting ` a ` across the center of the circle gives another point on the circle. $)
    oncircle-center-reflection
        $p |- ( ( OnCircle ( a o r ) /\ Mid ( a o b ) ) -> OnCircle ( b o r ) )
        $= ( wffonc wffmid wa wffcong df-mid-outro2 oncircle-outro ax-A2 syl2anr oncircle-intro syl ) CADEZABCFZGCBCDHZCBDEPCACBHCACDHQOABCICDAJCACBCDKL CDBMN $.
$}

$( Declare InCircle symbol $)
$c InCircle $.

$( Extend wff notation to include InCircle $)
wffincircle $a wff InCircle ( p o r ) $.

$( A point 'p' is inside a circle with center 'o' and radius 'r' $)
df-incircle $a |- ( InCircle ( p o r ) <-> ( o p Le o r ) ) $.

$( Declare Chord symbol $)
$c Chord $.

$( Extend wff notation to include Chord $)
wffchord $a wff Chord ( a b o r ) $.

$( A segment 'ab' is a chord of circle with center 'o' and radius 'r' if both 'a' and 'b' are on the circle. $)
df-chord $a |- ( Chord ( a b o r ) <-> ( OnCircle ( a o r ) /\ OnCircle ( b o r ) ) ) $.

chord-elim
    $p |- ( Chord ( a b o r ) -> ( OnCircle ( a o r ) /\ OnCircle ( b o r ) ) )
    $= ( wffchord wffonc wa df-chord biimpi ) ABCDECADFCBDFGABCDHI $.

chord-elim1
    $p |- ( Chord ( a b o r ) -> OnCircle ( a o r ) )
    $= ( wffchord wffonc chord-elim simpld ) ABCDECADFCBDFABCDGH $.

chord-elim2
    $p |- ( Chord ( a b o r ) -> OnCircle ( b o r ) )
    $= ( wffchord wffonc chord-elim simprd ) ABCDECADFCBDFABCDGH $.

chord-intro
    $p |- ( ( OnCircle ( a o r ) /\ OnCircle ( b o r ) ) -> Chord ( a b o r ) )
    $= ( wffchord wffonc wa df-chord biimpri ) ABCDECADFCBDFGABCDHI $.

${
    chord-intro-d.1 $e |- ( ph -> OnCircle ( a o r ) ) $.
    chord-intro-d.2 $e |- ( ph -> OnCircle ( b o r ) ) $.
    chord-intro-d
        $p |- ( ph -> Chord ( a b o r ) )
        $= ( wffonc wffchord chord-intro syl2anc ) ADBEHDCEHBCDEIFGBCDEJK $.
$}

chord-symmetry
    $p |- ( Chord ( a b o r ) -> Chord ( b a o r ) )
    $= ( wffchord wffonc wa chord-elim ancomd chord-intro syl ) ABCDEZCBDFZCADFZGBACDELNMABCDHIBACDJK $.

chord-transitivity1
    $p |- ( ( Chord ( a b o r ) /\ Chord ( c d o r ) ) -> Chord ( a c o r ) )
    $= ( wffchord wa wffonc chord-elim1 adantr adantl chord-intro-d ) ABEFGZCDEFGZHACEFNEAFIOABEFJKOECFINCDEFJLM $.

chord-transitivity2
    $p |- ( ( Chord ( a b o r ) /\ Chord ( c d o r ) ) -> Chord ( a d o r ) )
    $= ( wffchord wa wffonc chord-elim1 adantr chord-elim2 adantl chord-intro-d ) ABEFGZCDEFGZHADEFOEAFIPABEFJKPEDFIOCDEFLMN $.

chord-transitivity3
    $p |- ( ( Chord ( a b o r ) /\ Chord ( c d o r ) ) -> Chord ( b c o r ) )
    $= ( wffchord wa wffonc chord-elim2 adantr chord-elim1 adantl chord-intro-d ) ABEFGZCDEFGZHBCEFOEBFIPABEFJKPECFIOCDEFLMN $.

chord-transitivity4
    $p |- ( ( Chord ( a b o r ) /\ Chord ( c d o r ) ) -> Chord ( b d o r ) )
    $= ( wffchord wa wffonc chord-elim2 adantr adantl chord-intro-d ) ABEFGZCDEFGZHBDEFNEBFIOABEFJKOEDFINCDEFJLM $.

chord-midpoint-rightang
    $p |- ( ( Chord ( a b o r ) /\ Mid ( a m b ) ) -> RightAng ( o m a ) )
    $= ( wffchord wffmid wa simpr wffcong wffonc chord-elim1 adantr oncircle-outro syl chord-elim2 ax-a2-sym syl2anc l1-rightang-symmetry-d rightang-symmetry-d ) ABDEFZABCGZHZACDUCDCABUAUBIUCDADEJZDBDEJZDADBJUCDA EKZUDUAUFUBABDELMDEANOUCDBEKZUEUAUGUBABDEPMDEBNODE DADBQRST $.

$( Declare Diameter symbol $)
$c Diameter $.

$( Extend wff notation to include Diameter $)
wffdiameter $a wff Diameter ( a b o r ) $.

$( A segment 'ab' is a diameter of circle with center 'o' and radius 'r' if the segment passes through the center. $)
df-diameter $a |- ( Diameter ( a b o r ) <-> ( Chord ( a b o r ) /\ Bet ( a o b ) ) ) $.

diam-elim
    $p |- ( Diameter ( a b o r ) -> ( Chord ( a b o r ) /\ Bet ( a o b ) ) )
    $= ( wffdiameter wffchord wffbetw wa df-diameter biimpi ) ABCDEABCDFACBGHABCDIJ $.

diam-elim1
    $p |- ( Diameter ( a b o r ) -> Chord ( a b o r ) )
    $= ( wffdiameter wffchord wffbetw df-diameter simplbi ) ABCDEABCDFACBGABCDHI $.

diam-elim2
    $p |- ( Diameter ( a b o r ) -> Bet ( a o b ) )
    $= ( wffdiameter wffchord wffbetw df-diameter simprbi ) ABCDEABCDFACBGABCDHI $.

diam-intro
    $p |- ( ( Chord ( a b o r ) /\ Bet ( a o b ) ) -> Diameter ( a b o r ) )
    $= ( wffdiameter wffchord wffbetw wa df-diameter biimpri ) ABCDEABCDFACBGHABCDIJ $.

${
    diam-intro-d.1 $e |- ( ph -> Chord ( a b o r ) ) $.
    diam-intro-d.2 $e |- ( ph -> Bet ( a o b ) ) $.
    $( Introduce the Diameter predicate. Deductive form of diam-intro. $)
    diam-intro-d
        $p |- ( ph -> Diameter ( a b o r ) )
        $= ( wffchord wffbetw wa wffdiameter jca diam-intro syl ) ABCDEHZBDCIZJBCDEKAOPFGLBCDEMN $.
$}

$( Declare Concyclic symbol $)
$c Concyclic $.

$( Extend wff notation to include Concyclic $)
wff-concyclic $a wff Concyclic ( a b c d ) $.

$( Points ` a `, ` b `, ` c `, and ` d ` are concyclic if they all lie on some circle. $)
${
    $d a o r $.
    $d b o r $.
    $d c o r $.
    $d d o r $.
    $d o r $.
df-concyclic $a |- ( Concyclic ( a b c d ) <-> E. o E. r ( OnCircle ( a o r ) /\ ( OnCircle ( b o r ) /\ ( OnCircle ( c o r ) /\ OnCircle ( d o r ) ) ) ) ) $.
$}

${
    $d a o r $.
    $d b o r $.
    $d c o r $.
    $d d o r $.
    concyclic-elim
        $p |- ( Concyclic ( a b c d ) -> E. o E. r ( OnCircle ( a o r ) /\ ( OnCircle ( b o r ) /\ ( OnCircle ( c o r ) /\ OnCircle ( d o r ) ) ) ) )
        $= ( wff-concyclic wffonc wa wex df-concyclic biimpi ) ABCDGEAFHEBFHECFHEDFHIIIFJEJABCDEFKL $.
$}

${
    $d a o r $.
    $d b o r $.
    $d c o r $.
    $d d o r $.
    concyclic-def2-elim
        $p |- ( Concyclic ( a b c d ) -> E. o ( OnCircle ( b o a ) /\ ( OnCircle ( c o a ) /\ OnCircle ( d o a ) ) ) )
        $= ( wff-concyclic wffonc wa pointr wex concyclic-elim anass 2exbii sylibr simpl ancomd oncircle-transitivity syl 2an13 ancoms an3 jca32 2eximi ax5e eximi ) ABCDFZEBAGZECAGZEDAGZHHZIJZEJZUJEJUFEAIGZEBIGZHZEC IGZEDIGZHZHZIJEJZULUFUMUNURHHZIJEJUTABCDEIKUSVAEIU MUNURLMNUSUJEIUSUGUHUIUSUNUMHUGUSUMUNUOUROPBAEIQRU SUPUMHZUHURUOVBUPUQUMUNSTCAEIQRUSUQUMHUIUSUMUQUMUN UPUQUAPDAEIQRUBUCRUKUJEUJIUDUER $.
$}

${
    $d a o r $.
    $d b o r $.
    $d c o r $.
    $d d o r $.
    concyclic-def2-intro
        $p |- ( E. o ( OnCircle ( b o a ) /\ ( OnCircle ( c o a ) /\ OnCircle ( d o a ) ) ) -> Concyclic ( a b c d ) )
        $= ( wffonc wa wex pointr wff-concyclic oncircle-identity jctl anim1i simpr anim12dan eximi weq wi ax6evr predOC3 anim12d eximdv ax-mp 19.37iv excomim syl ax-1 pm3.2 anim12ii impl 2eximi df-concyclic sylibr 3syl ) EBAFZECAFZEDAFZGGZEHEAAFZUOGZUPGZUQGZEHZEAIFZEBIFZ GZECIFZGZEDIFZGZIHEHZABCDJZURVBEUOUPVAUQUQUOUTUPUO USEAKLMUOUQNOPVCVJEHZIHVKVCVMIAIQZIHVCVMRZIHIASVNV OIVNVBVJEVNVAVHUQVIVNUTVFUPVGVNUSVDUOVEAIEATAIEBTU AAIECTUAAIEDTUAUBPUCUDVJIEUEUFVKVDVEVGVIGZGZGZIHEH VLVJVREIVFVGVIVRVDVPVDVEVQVDVPUGVEVPUHUIUJUKABCDEI ULUMUN $.
$}

${
    $d a o $.
    $d b o $.
    $d c o $.
    $d d o $.
    $( Alternate definition of the Concyclic predicate. $)
    concyclic-def2
        $p |- ( Concyclic ( a b c d ) <-> E. o ( OnCircle ( b o a ) /\ ( OnCircle ( c o a ) /\ OnCircle ( d o a ) ) ) )
        $= ( wff-concyclic wffonc wa wex concyclic-def2-elim concyclic-def2-intro impbii ) ABCDFEBAGECAGEDAGHHEIABCDEJABCDEKL $.
$}

