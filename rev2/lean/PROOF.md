# Where the logarithmic saving enters the Lean proof

This guide follows the [Revision 2 manuscript](../A%20stronger%20superpolylogarithmic%20lower%20bound%20for%20the%20separating%20words%20problem_v2.tex). The [list of conclusions](README.md#main-declarations) gives the entry points. The mathematical input is [`DFA.Verification.Tables`](AXIOMS.md). The proof below takes a different route through several intermediate estimates. The agreement is at the level of the specified theorem statements. A successful replay does not certify every lemma in the TeX file.

## The quantity to follow

Write $k=2^r$, $L=r+1$ and $G(r)=1+\lfloor\log_2(r+1)\rfloor$. The definition [`Short f`](DFA/LogGain.lean) asks for constants $C,N$ such that for every integer $r\ge N$ there is an integer $b$ with

$$
 f(2^r)\le 2^b,\qquad bG(r)\le C L^3.
$$

The proof keeps the factor $G(r)$ in the integer inequality. Dropping it here would recover only the earlier cube-root result. [`Paper.permutation_bound`](DFA/LogPaper.lean#L20) applies this to $h_S$. [`Paper.transformation_bound`](DFA/LogPaper.lean#L27) applies it to $2h_T$, including the cost of balancing.

The argument for $h_S$ has three places where the divisor can be lost. The first is the diameter of the alternating groups. The second is a long chain of small permutation actions. The third is the use of large classical groups in tests repeated at many positions. The calendar below uses the same integer parameter $t$ throughout these estimates.

The [diagram generator](verification/Dependencies.lean) follows references in the types and proofs of selected declarations. An arrow points from a dependency to a result that uses it. Paths through other displayed declarations are shown only once. The arrows record references, so they need not show how each argument is supplied. For example, the proof of the primitive series bound takes Kohl's inequality as an argument. Both diameter and permutation identities obtain that inequality from the degree data `Coverage`, a consequence of [the full classification data](DFA/OrderLists.lean#L67-L71).

```mermaid
flowchart TD
  tab["Classification data"]
  cov["Degree data"]
  reg["Classical models"]
  prim["Primitive series"]
  row["Classical group tests"]
  avg["Finite averages"]
  diam["Alternating diameter"]
  deep["Small actions"]
  sum["Calendar cost"]
  combine["Combine degree ranges"]
  tran["Transitive diameter"]
  perm["Permutation identities"]
  tab --> reg
  avg --> deep
  tab --> combine
  cov --> combine
  diam --> combine
  deep --> combine
  sum --> combine
  cov --> tran
  prim --> tran
  diam --> tran
  reg --> perm
  prim --> perm
  row --> perm
  combine --> perm
```

## Appendices A–F. Diameter and primitive groups

[`LogDiameter`](DFA/LogDiameter.lean) states the conclusion with natural logarithms and the actual list of generators or their inverses. A transitive generating set means that for every $x,y$ the generated subgroup contains an element sending $x$ to $y$. The proof only needs [`Coverage`](DFA/Families.lean#L80-L84). It yields the simple group degree estimate and Kohl's inequality $2^{|\mathrm{Out}(T)|}<|T|$.

**Composition series.** [`primitive_series`](DFA/LengthPrimitive.lean#L92) proves that a primitive group of degree $n\ge2$ admits a series of at most $128\lfloor\log_2 n\rfloor$ simple factors. This suffices in place of the sharper literature estimate. The simultaneous induction is worth checking in two pieces.

* [Permutation degrees](DFA/LengthPermutation.lean) use subdirect products, orbits and blocks. Smaller permutation groups have length at most $12(n-1)$. For a primitive group without an abelian minimal normal subgroup, [the socle argument](DFA/LengthReduced.lean) charges the factors that enlarge the orbit against the successive orbit indices. The remaining factors centralize a transitive subgroup. The order of such a centralizer is at most $n$.
* In the affine case a minimal normal subgroup gives an irreducible linear action. The [linear induction](DFA/LengthLinear.lean) bounds the length of a faithful irreducible action on $V$, plus 12, by $127\lfloor\log_2|V|\rfloor$. If a normal subgroup has an unfaithful simple constituent, [the kernel labels](DFA/LengthTiling.lean) give smaller summands and a permutation action. The 12 per summand pays for this action. In the other case one takes a maximal abelian normal subgroup $A$. Unless it is self-centralizing, one studies a chief factor $N/A$ inside its centralizer. The centralizer of $N$ acts faithfully on a constituent of at most half the dimension. An [independence bound](DFA/CentralWeights.lean) treats an abelian chief factor. For a product of simple factors the [dimension argument](DFA/PeelComponent.lean) bounds their number by the logarithm of the dimension.

**Products of alternating quotients.** [`PackEight`](DFA/PackEight.lean) extracts disjoint eight-point sets. [`FactorList`](DFA/FactorList.lean) realizes a product of copies of $A_8$ on them. For a fixed point at most $130\lfloor\log_2 n\rfloor$ coordinates are exceptional. With at least $1000(1+\lfloor\log_2 n\rfloor)$ coordinates, [averaging](DFA/OrbitLoss.lean) finds a single coordinate good on a set $U$ with $50|U^c|\le8n$. [`SingleChart`](DFA/SingleChart.lean) keeps the kernel fixed while passing to this coordinate. This lets the construction use the same corrections on the good orbits. [`Phase.batch`](DFA/PackedGrowth.lean#L68) extends a list of size $m$ by $i$ points in one step whenever $i(1+\lfloor\log_2 n\rfloor)\le tm$, under its width and radius conditions.

**Recurrence.** For $j=\lfloor\log_2 n\rfloor$ the [induction](DFA/GainDiameter.lean) uses

$$
 E(c,t,j)=\left\lfloor 10^8 j^3/t\right\rfloor+c\,2^{512t}j .
$$

The second term pays for the old cubic bound when $j\le 2^{256t}$. Products of smaller diameters are charged using superadditivity in $j$. The local estimates include $22300(j+1)^2$ for the transitive reduction. For a decrease of $b\ge t$ bits, `budget_bound` charges the extension cost and this extra term together at most $10^8 b j^2/t$. The cubic difference pays for both. For the standalone diameter result [`diameter_price`](DFA/DiameterConclusion.lean) takes $t=1+\lfloor\log_2(j+1)/512\rfloor$. The [change to natural logarithms](DFA/LogDiameter.lean) allows the coefficient $64(22300+10^8\cdot512+c\,2^{512})$ in front of $(\log n)^3/\log\log n$ for $n\ge5$. In the identity proof [`expense_cost`](DFA/FirstVisits.lean) instead uses the global $t$ at each degree.

## Sections 2–6 and 11–12. Simultaneous tests and classical groups

Labels in the changing alphabet stand for distinct binary words of one length. The construction compares products of differences of these labels. A comparison that is suitable for all assignments lets [normal replacement](DFA/Preparation.lean) pass to a smaller subgroup while retaining a binary alphabet of words. The statements use the same literal words on every assignment. In particular, a signed name for one element in one group is insufficient.

**From a Boolean test to one word.** The proof uses [finite averages](DFA/FiniteAverages.lean) in place of the two-class covering theorem. The key point is to keep the cost exponential in Boolean depth with an absolute base. For a finite perfect group, [`uniform_bound`](DFA/UniformBrackets.lean) gives a bias bound of $17/32$ for the commutator of two independent uniform inputs. Here bias is the uniform bound on the normalized correlation in [`FiniteBias`](DFA/FiniteBias.lean). After the two input replacements and averaging over the conjugator the bound is $37/64$. The product of eight independent copies restores a bound of $1/64$ since $(37/64)^8\le1/64$. See [`stable`](DFA/StableBias.lean) and [`power_bias`](DFA/BiasPowers.lean).

Projection of the common random word to a coordinate commutes with these operations. Independence between coordinates is unnecessary. [`BracketTree`](DFA/BracketTree.lean), [`SignalDepth`](DFA/SignalDepth.lean) and [`WalkGate`](DFA/WalkGate.lean) produce candidate words before choosing the test for the first matching candidate. The final gate returns the requested value on the true coordinates and the identity on the others. The loss in the exponent is recorded by [`gate_charge`](DFA/Costs.lean#L205). The corresponding test for sections uses [`Deep.gates`](DFA/SectionGates.lean#L83) with the additive cost $7s+E$ for depth $s$ and group order at most $2^E$.

**Which simple groups remain.** At a scale $g$ with $t\le g\le2L$, the target charge for a comparison is a constant times

$$
 P(r,g,t)=L\left(L+\lfloor g^2/t\rfloor\right).
$$

[`FirstVisits`](DFA/FirstVisits.lean) treats the natural alternating groups and every group of order at most $2^{64L+\lfloor g^2/t\rfloor}$. The latter construction uses [the list of possible orders](DFA/OrderLists.lean) in the positive inverse step. [`LastRange`](DFA/LastRange.lean) specifies the remaining simple groups by a proper subgroup of index at most $2^g$, the order cutoff and the exclusion of the large alternating groups.

[`ClassicalData.registry`](DFA/ClassicalRegistry.lean#L63) obtains the required models from `Tables`. [`qualifying`](DFA/FieldLimit.lean) bounds the field size $q$, dimension $d$, weight $z$ and order of a remaining model $T$ by

$$
 q\le2^{2048t},\qquad d\le10g,\qquad z=(d+1)G(q)\le48g,
 \qquad |T|\le2^{64L+4096g^2}.
$$

In the unitary case $q$ here counts the entries' field. [`ClassicalTags`](DFA/ClassicalTags.lean) includes the small residual quadratic form in the label and proves uniqueness up to isomorphism for a fixed label. The [orthogonal argument](DFA/OrthogonalModel.lean) includes the [lift through the radical](DFA/RadicalLift.lean). The list uses at most $2^{10240t+G(r)+16}$ labels. This bound is important because the list of full group orders enters the positive construction.

**Small matrix changes.** Lean uses [a copy of $A_8$](DFA/PairedBlock.lean) acting on eight pairs of coordinates. Its updates factor through 16 slots. The constant 16 replaces the smaller rank in the paper. The field and dimension estimates leave room for this change. The proof [constructs a list of eleven generators](DFA/NaturalRows.lean) for the required models and [bounds the auxiliary quotient](DFA/FormIndex.lean) by $q^{36}$. Both figures enter the calculation.

* Given one nonidentity conjugacy class of size at most $D$ in a nonabelian simple group of order at most $2^a$, [`ClassWalk.all_classes`](DFA/ClassDiameter.lean#L77) bounds the signed diameter for any nonidentity class by $256 D^2(a+1)$. The proof uses a [spectral gap](DFA/ClassGap.lean) and a nontrivial commutator with a member of the small class.
* [`commutator_diameter`](DFA/CommutatorWidth.lean) gives width at most $a+1$ in a finite perfect group of order at most $2^a$. [`SimpleSections`](DFA/SimpleSections.lean) gives the bound $512k^2$ on derived length for solvable linear images of dimension below $2^k$ over an algebraically closed field. [`LinearParts`](DFA/LinearParts.lean) passes to the algebraic closure. With coordinate order at most $2^a$, [`SeriesDiameter`](DFA/SeriesDiameter.lean) allows $645G(a)^2$ rounds. The length of each round depends separately on the ambient group.
* [`compress`](DFA/ShortMatrix.lean) writes a matrix product as a linear combination of at most $d^2$ products of length at most $d^2$. The coefficients continue to work under simultaneous conjugation. This controls the depth of [reading the conjugated matrices](DFA/ObserveMatrix.lean) while the cost of spelling the group elements is charged separately. [`Orbit.mixed_law`](DFA/OrbitLaw.lean#L54) places the signed calculation into a prescribed positive interval.

The [row estimate](DFA/ReaderRow.lean) thus costs at most $c(z+1)G(z)^2$ bits for an absolute $c$. In [`RangePrices`](DFA/RangePrices.lean) the inequality $G(r)^j\le (j+1)^j L$ and the split at $g=tG(r)^j$ bound $gG(r)^j$ by a constant times $L+\lfloor g^2/t\rfloor$ for each fixed $j$. [`HighMask`](DFA/HighMask.lean) multiplies the row price by a linear function of $r$. The full order cost enters separately as the product of the bit bounds for the order and the list size, each increased by one. [`list_bound`](DFA/RangePrices.lean) charges that product to $P(r,g,t)$ as well. This is where paying the full order at every position would have lost the saving.

## Sections 7–10. Periods may drop to divisors

For a small permutation degree $D=2^{2t}$ let $E=2tD$. [`Settings.config`](DFA/EpochAssembly.lean) proves $D!\le 2^E$ and $E^2\le 2r+1$ in the range used here. Write $p=2r$ for the bit bound on the period. One word must serve many possible periods and quotient groups.

[`PeriodMass`](DFA/PeriodMass.lean) uses keys $(h,j)$, where $h$ is a period and $j\le E$ bounds the remaining drops. The weight of a key is

$$
 h^2\,2^{(2E+8)j}.
$$

Each child retains its own periods and every present key below another present key in the divisor order with strictly smaller second coordinate. Since $\sum_{d\mid h}d^2\le2h^2$, the latter keys cost a fraction at most $2^{-(E+6)}$ of the current weight. A usual split retaining at most $7/8$ of the weight in a branch leaves at most $15/16$ after the extra keys are added. If a heavy branch causes a repeated test, a return followed by a miss forces a drop. [`ResilientTree`](DFA/ResilientTree.lean) charges that entire string of tests together.

The [periodic construction](DFA/SectionTree.lean) uses the resulting tree of depth at most $400(p+1)$ under $E^2\le p+1$. It allows $10^9(p+1)^2$ bits for the periodic word. [`AllSections`](DFA/AllSections.lean) adds $(17p+7)(E+1)$ bits in passing to all sections. [`Deep.bounded_round`](DFA/DeepRound.lean#L99) then spends at most $5\cdot10^9 L^2$ bits on the comparison for all actions of degree $D$. This is one comparison for the entire small range. The additional [abelian steps](DFA/RadicalSweep.lean) bring the cost at the start of each epoch to $5{,}000{,}025{,}000 L^2$.

## Section 13. Summing the costs

The [primitive action argument](DFA/PrimitiveDays.lean) and [induction for all actions](DFA/ActionDays.lean) bound the number of epochs by $1+\lfloor128r/t\rfloor$. At level $i$, set $g=t2^i$ and visit only at multiples of $2^i$. The levels end at $\lfloor\log_2\lfloor 2L/t\rfloor\rfloor$. All three kinds of visits above have a common bound $cP(r,g,t)$ after combining constants in [`LastRange`](DFA/LastRange.lean).

Let $F=5{,}000{,}025{,}000$. In [`FrequencyGain`](DFA/FrequencyGain.lean) the two parts of the average cost at level $i$ are controlled by a decreasing and an increasing geometric sum. The cost of any $a$ initial epochs is at most $a(F+10c)L^2$. Consequently the final number $b$ of bits satisfies

$$
 bt \le 129(F+10c)L^3.
$$

[`DFA.Revision.law`](DFA/EpochAssembly.lean) uses the assembled sequence to produce distinct binary words agreeing on every permutation assignment. [`High.comparison`](DFA/HighVisit.lean#L109) permits $J=512$ and $N=128$ in [`select`](DFA/LastRange.lean#L74). For $r\ge 2^{JN}$ the choice $t=\lfloor\lfloor\log_2(r+1)\rfloor/J\rfloor$ gives $2^{Jt}\le r+1$ and $G(r)\le 2Jt$. This yields `Short hS` with constant $129(F+10c)\cdot2J$. This very large sufficient threshold gives an asymptotic statement with no practical estimate for small degrees.

## Section 14 and Theorems 1.1–1.2. Transfer and inversion

The second diagram follows the proofs from permutation identities to the state and rank bounds. The finite rank comparison in Section 15 uses the universal block code and the cut automaton. Only the code is needed for the asymptotic lower bound on ranks.

```mermaid
flowchart TD
  perm["Permutation identities"]
  maps["Finite transfer"]
  code["Universal block code"]
  reset["Cut automaton"]
  length["Identity lengths"]
  states["State lower bound"]
  rank["Uniform rank bound"]
  finite["Finite rank comparison"]
  perm --> length
  maps --> length
  perm --> states
  maps --> states
  perm --> rank
  maps --> rank
  code --> rank
  code --> finite
  reset --> finite
```

[`IdentityDegrees`](DFA/IdentityDegrees.lean) identifies the two minima with equal-length identities tested on exactly $k$ points. Bijective transitions are extended by fixing unused points. Taking the inverses of the letter permutations reconciles reading order with multiplication in Lean. For arbitrary maps, agreement on the labeled table is equivalent to agreement on every smaller automaton.

For $k\ge2$, [`pair_shortest_transfer`](DFA/Transfer.lean#L314) proves

$$
 h_S(k)\le h_T(k)\le k^{460\lceil\log_2 k\rceil+126} h_S(k).
$$

The [real comparison](DFA/IdentityDegrees.lean#L66) bounds this multiplier by $\exp(2100(\log k)^2)$ for all $k\ge2$. Exchanging the two equal-length blocks in the concatenation doubles length and gives balance. At $k=2^r$ the transfer and balancing therefore add $1+r(460r+126)$ bits. Since $G(r)\le r+1$, [`transfer`](DFA/LogGain.lean) changes the permutation constants $C_S,N_S$ in `Short` to $C=C_S+461$ and $N=N_S+1$ for twice the transformation length. Rounding a general degree up to a power of two in `length_real` gives the natural-log coefficient $27(C+1)$. The balanced identity is available at $k\ge 2^N+256$ and the statement about both minima at $k\ge 2^N+258$.

For separation let $s(n)$ be the cost of the [computable balanced pair](DFA/Inversion.lean) and $j=\lfloor\log_2 s(n)\rfloor$. A balanced identity short enough to pad to length $n$ at degree $2^{j+1}$ would force $s(n)>2^{j+1}$. This contradicts the definition of $j$. For the constant $C$ in `Short` **after** transfer, [`invert`](DFA/LogGain.lean) gives, for all sufficiently large $n$,

$$
 (1+\lfloor\log_2 n\rfloor)G(\lfloor\log_2 n\rfloor)
 \le (C+3)(27C)\,j^3.
$$

Put $D=(C+3)(27C)$. The steps `lower_real` and `Inverted.real_bound` give $\log n\log\log n\le 8(D+1)(\log s(n))^3$. Thus a sufficient constant in the exponent of the state lower bound is $[8(D+1)]^{-1/3}$. The proof of [`witnesses`](DFA/LogGain.lean) works for $n\ge 2h_T(2^{N+1})+260$. This is a sufficient threshold expressed in terms of the identity length. The search is finite and is used only to specify common witnesses.

## Section 15. Rank of every short word

[`RankExtrema`](DFA/RankExtrema.lean) defines the least bound that works for every pair. The Boolean argument restricts the pairs to balanced ones when true. A separator can have any finite number of states. The rank of a word uses all its starting states. [`Rank.upto_rank`](DFA/RankExtrema.lean#L101) proves the equivalence of the exact and at-most length conventions by appending letters.

* **Lower comparison.** [`UniversalBlock`](DFA/UniversalBlock.lean) constructs a de Bruijn block of length $b=2^d+d-1$ by joining cycles of a shift permutation. With $m=\lfloor(n-b)/(b+1)\rfloor$, [`CoveredRank`](DFA/CoveredRank.lean) starts with the block, appends it after each encoded letter and pads to length $n$. In any separator the rank of each word of length at most $d$ is at least the cost of the original pair. The formal subtraction is truncated at zero, which is harmless under $m\ge1$, or $m\ge2$ in the balanced part of Theorem 15.1.
* **Upper comparison.** [`RankPieces`](DFA/RankPieces.lean) cuts after each occurrence of a rare factor, counts overlaps and appends the last piece even when empty. The shortened words can have different lengths, so the upper comparison uses the at-most extremum at $1+\lfloor 2(n-d+1)/2^d\rfloor$. [`RankMachine`](DFA/RankMachine.lean) retains the suffix after a cut. It keeps the first $n$ letters of the unfinished piece. This cap is immaterial on the tested inputs. From every possible initial memory the cutting word forces its own suffix and an empty piece. Only the short separator's state can vary. [`Rank.comparison`](DFA/RankComparison.lean#L71) combines the inequalities.
* **Uniform consequence.** [`RankScale`](DFA/RankScale.lean) uses $w=n/2^d$ in the reals and $w\le 2(m+2)$. For sufficiently large $w$, the comparison costs a factor $4^{1/3}$ in the exponential constant. The [conclusion](DFA/LogResults.lean#L38) fixes the pair before both the automaton and the word. The [tips statement](DFA/LogResults.lean#L52) uses only that every 1-transition lands at a tip. At $d=\lfloor\log_2 n\rfloor$, [a prefix automaton](DFA/CoveredRank.lean#L73) suffices for the upper bound two.

For the [fixed-fraction bound](DFA/LogGain.lean) at $0\le\alpha<1$, [choose](DFA/Fractions.lean#L11) an integer $a>3/(1-\alpha)$. This ensures $\alpha(a+2)\le a-1$. At the smaller length $2^{\lfloor(\log_2 n)/(a+2)\rfloor}$, the rescaling in `Inverted.rescale` replaces $D$ above by $(a+2)(a+3)D$ before conversion to natural logarithms.

The finite comparisons are unconditional. The asymptotic rank lower bounds use the same classification input as Theorem 1.1. The [independent checks](verification/README.md#rank-comparison) include overlapping cuts and starts with arbitrary memory.
