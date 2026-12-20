# Round 5 graph reduction and certificate interface

This replaces the Round 4 prose. The original Python row formulas are retained.
For a simple graph G on n vertices, D(G) is the minimum, over partitions
whose sizes differ by at most one, of the larger induced edge count. First
find fractional sides of mass 1/2 with both edge masses ≤C. Section 7 turns
that certificate into D(G) ≤ C n²+n.
**A hypothetical failure gives strict positivity. The covering lemma proves
a selected combination is nonpositive.** Both signs matter. Assuming a
nonnegative decomposition of the target row would leave the endpoint
obligation unproved.

## 1. Graph quantities and a valid order

Use normalized nonnegative vertex masses of sum 1. Discard vertices of zero
mass. The zero-total case is trivial. Denote unordered edge mass by E, so
each edge ij contributes wᵢwⱼ once. Let p=E(G). Fix C>1/16. If p≤4C assign half
of every mass to each side. Otherwise choose v of maximum weighted degree d,
X=N(v), Y the complement, c=1-d, r=1/2-c. Then d≥2p>1/2 and c≥wᵥ>0.

The graph on X is triangle-free. For a graph of clique number at most k and
total mass m, E≤(1-1/k)m²/2. To see this, whenever two positive-mass vertices
are nonadjacent, transfer all the mass of the one with smaller weighted
degree to the other. Their degrees stay unchanged, edge mass cannot decrease,
and the support shrinks. Once the support is a clique, apply Cauchy to its
squared weights. This proves all uses of weighted Mantel and Turán below,
including arbitrary fractional reweightings.

Use **z=E(Y)/c²**. Put η=d²/4-E(X) and let δ be the average degree deficit
on Y. The exact relations are

    δ = d - (E(X,Y)+2E(Y))/c ≥ 0
    0 ≤ z ≤ 1/3,  η ≥ 0
    p = d c + d²/4 - η - c² z - c δ.

In particular η+E(Y) < d c + d²/4 - 4C. The old 8/27 budget is unavailable
at this threshold and is unnecessary. Since dc≤1/4, E(X)>0.

For i in X write dᵢ=deg_X(i), Vᵢ=Σ_{j∈N_X(i)} wⱼ dⱼ.
**Choose u maximizing Vᵢ**, and P=N_X(u), R the complement of P in X.
The symbols P,R also denote their masses. P is independent. Put
t=E(P,R)=Vᵤ>0, s=E(R), g=s/R², h=t/(PR). Both masses are positive.
Weighted Mantel and the cross capacity give 0≤g≤1/4 and 0≤h≤1.

Order the two sets as S,T with masses a,b. If either has mass ≥1/2 put that
one first. Otherwise both orders are available. For q∈[y₀,c] put mass
m(q)=1/2-q uniformly in S and q uniformly in Y, none in T. The complement
takes n(q)=a-m(q) of S, b of T and e(q)=c-q of Y. Set y₀=max(0,1/2-a).
Write A(q), B(q) for the two edge costs. At c the complement lies entirely
in X, so B(c)≤1/16. In the large regime a≥1/2, also A(y₀)≤1/16.
In the small regime a,b<1/2 the cuts at y₀ in the two orders are complementary.
If no good cut exists, choose the order with B(y₀)>C. Also the cut taking
mass r from T with all of Y must cost W>C on that side because its complement
lies in X. This W is used only in the small regime.

Under failure A(c)>C and B(y₀)>C. There exists y strictly between y₀ and c
with A(y), B(y)>C. Indeed continuity gives the two strict conditions near
their respective endpoints. Their open sets cover the connected open interval
by failure, so they intersect. Alternatively, the difference A-B is affine
in q. If neither endpoint has both costs strictly above C, interpolate the
two differences to zero. If an endpoint has both costs above C, perturb it
slightly inward. In particular y is a cut mass, **e=c-y is the complementary
Y mass**, and e>0.

## 2. The extra deficit from triangles in Y

Put τ=Σ_{triangles ijk in Y} wᵢwⱼwₖ and qᵢ=d-deg_G(i)≥0 for i in Y.
A triangle has no vertex adjacent to all three, so the sum of its three full
degrees is ≤2. Its deficit sum is ≥1-3c. With c≤1/3, double counting yields

    (1-3c) τ ≤ Σ_{i∈Y} wᵢ qᵢ E(N_Y(i)) ≤ (c²/4) Σ wᵢ qᵢ = c³ δ/4.

Each N_Y(i) is triangle-free. On each Y-edge ij the common neighbor mass is
at least deg_Y(i)+deg_Y(j)-c. Thus

    3 τ ≥ Σ_{i∈Y} wᵢ deg_Y(i)² - c E(Y)
        ≥ 4 E(Y)²/c - c E(Y) = c³ z(4z-1).

Combine these to get δ≥(1-3c)4z(4z-1)/3≥(1-3c)(4z-1)/3, using
(4z-1)²≥0. The last lower bound can be negative. It is useful specifically
when z>1/4. A proof assuming 4z≤1 would lose this case.

## 3. Both ellipses from one vertex choice

For i in R put xᵢ=deg_P(i), yᵢ=deg_R(i). Their weighted sums over R are t,2s.
For θ=1 or 1/2 put f=(1-θ)²/(4θ). Summing Vᵢ≤t with weight θwᵢ on P and wᵢ
on R and reversing the order gives

    (R+θP)t ≥ Σ_P wᵢ dᵢ² + Σ_R wᵢ (xᵢ+yᵢ)(θxᵢ+yᵢ)
             ≥ t²/P + (t+2s)(θt+2s)/R - f(Rs-4s²/R).

Subtract the last right side from the middle. The remainder is the sum
of these three nonnegative expressions.

    Σ_P wᵢ(dᵢ-t/P)²
    Σ_R wᵢ [2θ(xᵢ-t/R)+(1+θ)(yᵢ-2s/R)]²/(4θ)
    f [Rs - Σ_R wᵢ yᵢ²]

The last sign follows by summing yᵢ+yⱼ≤R over edges of the triangle-free
graph on R with edge weights wᵢwⱼ. This is why the maximum of Vᵢ matters.

Put k=1-h. Subtract the upper bound from the lower one, divide by R and
multiply by the scale in the table. The result is

    Q = A g² - 2b₂ g k + E k² + M g - E k ≤ 0
    M=2b₂-D,  K=A E-b₂²>0.

| θ | scale | A | b₂ | D | E | K |
|---|---:|---|---|---|---|---|
| 1 | 1 | 4R² | 2PR | 0 | P(P+R) | 4PR³ |
| 1/2 | 8 | 36R² | 12PR | R² | 4P²+8PR | 288PR³ |

The Round 4 prose labeled b₂ as the full cross coefficient. The checker
uses twice this number in M. In particular the tangent slopes use 4PR and
24PR-R².

## 4. From actual cut costs to the twenty slots

Let α=1-E(S,Y)/(ac), β=1-E(T,Y)/(bc), so α,β∈[0,1] and aα+bβ=2cz+δ.
Define χ(x,t)=t² if S=P, and χ(x,t)=x² if T=P. Abbreviate
m=m(q), n=n(q), E'=c-q. Define affine expressions in g,h,z as follows.

    J      = dc-4C + R²g + abh - c²z
    L(q)   = m q-C + χ(m,0)g + q²z
    U(q)   = (n+b)E'-C + χ(n,b)g + nb h + E'(E'-2c)z
    V      = b(rc-C) + bχ(0,r)g + c²(b-2r)z

Direct edge summation gives the equalities

    J       = p-4C + cδ
    L(q)    = A(q)-C + m q α
    U(q)    = B(q)-C - m E' α + E' δ
    V       = b(W-C) - a r c α + r c δ.

Set m=m(y), m₀=m(y₀), e₀=c-y₀, and write L,Lc,U,U₀ for values at y,c,y,y₀.
The following are exactly the rows for N=1 after removing the positive
denominator. The last column is the multiplier of the dropped deficit δ.
It differs from the multiplier of α in the two-cost combinations.

| j | row | κ |
|---:|---|---|
| 0 | J | c |
| 1 | L | 0 |
| 2 | Lc | 0 |
| 3 | e L + y U | ey |
| 4 | m₀e₀ L + my U₀ | my e₀ |
| 5 | me Lc + rc U | rc e |
| 6 | m₀e₀ Lc + rc U₀ | rc e₀ |
| 7 | arc L + my V | my rc |
| 8 | arc Lc + rc V | r²c² |
| 9 | U₀ + m₀e₀ | e₀ |

Rows 3–8 cancel α. Row 9 uses α≤1. Every applicable row is strictly positive
under failure by the displayed equalities and positive cut multipliers.
When c≤1/3, row j+10 replaces κδ by κ(δ-(1/3-c)(4z-1)) in that argument.
Equivalently add κ(1/3-c) to its constant and subtract 4κ(1/3-c) from its
z coefficient. Slots 11 and 12 duplicate 1 and 2 and are disabled in the
original checker. Slots 7,8,17,18 are disallowed for a≥1/2.

## 5. Exact support obligations

For a row L+Gg+Hh+Zz with Z eliminated, G,H≥0, put t₀=-L-H. Prove
Gg-Hk≤t₀. Every branch checks t₀≥0.

* Box uses G≤4t₀, g≤1/4, Hk≥0.
* Tangent uses line=EG-MH≤0. Since K>0, the quadratic part of Q is
  nonnegative by completing a square. Thus Mg≤Ek, and
  E G g≤M H g≤E H k. No division by M is required.
* Ellipse puts md=E(D-b₂)G-(AE-b₂ M)H. Check
  2K t₀-md≥0 and 4(K t₀-md)t₀-line²≥0.

For a direct polynomial identity set u=2Ag-2b₂k+M, v=2Ek-2b₂g-E,
S=EG²-2b₂GH+AH²≥0, w=Gg-Hk. Then

    md² + K line² - (2K w-md)² = K(Gv+Hu)² - 4K Q S ≥ 0
    (2K t₀-md)² - (md² + K line²) = K[4(K t₀-md)t₀-line²] ≥ 0.

Comparison of squares using 2K t₀-md≥0 gives w≤t₀. In all three cases the
conclusion is L+Gg+Hh≤0, contradicting strict failure.

## 6. Tree interpreter

Type bit 0 says S=P. Bit 1 says a≥1/2. In the small case the four coordinates
before doubling are (r,b-r,y-y₀,e). In the large case they are (b,y,e,a-1/2).
They are nonnegative with sum 1/2. Multiply by 2 for the unit simplex.
This gives all four root maps used by the code without assuming a≥b.
A split [code,left,right] has i,j=divmod(code mod 16,4), i≠j. With λ=1/2
for code<16 and 2/3 otherwise, replace vertex i on the left or vertex j
on the right by (1-λ)vᵢ+λvⱼ. In parent barycentric coordinates x, the left
child applies if λxᵢ≤(1-λ)xⱼ. Use weights xᵢ/(1-λ), xⱼ-λxᵢ/(1-λ) there.
For the right child the weights at i,j are xᵢ-(1-λ)xⱼ/λ, xⱼ/λ.
All other weights are unchanged. Both children include equality. This
proves coverage by induction.

A leaf [method,i,j] uses one pair. A leaf [method,i,j,u,v,k] adds a second
pair with weight 2^q(16+t)/16, q=floor(k/16), t=k-16q. This is positive
also for negative k. Raise the lower degree to the other by N powers first.
Methods 0,1,2,3,4 denote box, tangent 1, ellipse 1, tangent 1/2, ellipse 1/2.
For pairs the following rules act on normalized rows.

* (-1,j) requires Zⱼ≤0 and replaces z by zero, increasing the row.
* (i,-2) requires Zᵢ≥0 and replaces z by 1/3, increasing the row.
* (-3,j) keeps the affine row. After mixing, prove both endpoints 0 and
  1/3 nonpositive. Interpolate by the nonnegative weights 1-3z and 3z.
* (i,j) with both nonnegative indices forms (-Zⱼ)rowᵢ+Zᵢrowⱼ. Check
  Zᵢ≥0≥Zⱼ and that the multipliers cannot both vanish. Rows 1,2 have strictly
  positive Z. Rows 0,3,9,10,13,19 have strictly negative Z on the open path.
  In particular Z₃=-cey. Another sufficient test is that at each of the four
  vertices at least one of the two pure power coefficients is positive.
  One barycentric coordinate is positive. Its pure power proves strictness
  even when the choice of sign differs across vertices.

The general test also handles excluded faces. For each of the 15 nonempty
subsets I of the four coordinates, let live(f,I) mean that f has a strictly
positive coefficient on a monomial whose variables all belong to I. For a
polynomial with nonnegative coefficients, f(x)>0 is equivalent to live(f,I)
when I is the set of positive coordinates of x. Check coefficient signs
first. For every I on which r, b, e and y-y₀ are all live, require that
Zᵢ or -Zⱼ is live. Those four path forms are strictly positive at the
selected failure point. Faces on which e=0, for example, need no strict
eliminator. This one rule can replace all shortcuts. The standalone replay
uses it for every genuine elimination, including the pure-vertex cases.

In the integer implementation Δ=3 denominator(C), Kcost=3 numerator(C),
N=2(u+v+w+t) after clearing one common denominator on all four vertices.
Multiply every normalized row of degree j by ΔN^j. For a triangle row the
correction is f=(Δ/3)κ(N-3c) using homogeneous κ. Pair normalization is 3Δ²
times the appropriate power of N. Common positive factors may be removed.
Sparse integer polynomial evaluation and a proof that all coefficients are
≥0 suffice. No floating-point acceptance enters the mathematical argument.

## 7. Rounding

For unit weights in the original graph, keep variables xᵢ in [0,1]. The
difference of the costs is Σ deg(i)xᵢ-|E|. On any four fractional vertices
there is a two-dimensional subspace of zero-sum directions on which the
edge quadratic is nonpositive. Use the zero-sum plane on a triple spanning
0,2,3 edges (forms 0, minus the center square, minus half the sum of squares).
If every triple spans exactly one edge, the four vertices form a matching,
so use (u,-u,v,-v) in matching order. Intersect with the degree kernel,
choose the sign of a nonzero direction so the first derivative is nonpositive,
and go to the boundary. Both costs decrease weakly and a coordinate becomes
integral. Repeat. For the final at most three fractional values with sum
q=0,1/2,1,3/2,2,5/2,3, round the largest 0,0,1,1,2,3,3 of them up. The total
positive change in either color is ≤1 (at q=3/2 use the largest ≥1/2,
at q=2 the two increases equal the smallest value). A unit change costs at
most n edges by the degree bound. This gives a balanced cut with both costs
at most C n²+n. The supplied scripts check integer-twin rounding directly.

## 8. Selecting and decoding a tree

The rational coefficient C⁺ is exactly

    0.067098629737746009803239156131623043189237364878660144933366052327035560033

Use the following table to pick a port. Each row is a complete forest of
four roots. The local rule is confined to the two large regimes.

| Lean definition | Packed JSON | C | Leaves | Local | Depth | Distinct records | Ordinary coefficient entries |
|---|---|---|---:|---:|---:|---:|---:|
| reduced | r5_small_tree.json | C⁺ | 471 | 4 | 39 | 250 | 487,327 |
| compact | r5_compact_tree.json | C⁺ | 471 | 4 | 39 | 149 | 686,965 |
| reducedDirect | r5_small_direct.json | 0.06709863 | 534 | 0 | 51 | 250 | 516,173 |
| direct | r5_compact_direct.json | 0.06709863 | 534 | 0 | 51 | 149 | 716,101 |
| full | r5_compact_native.json | C⁺ | 8,342 | 0 | 490 | 163 | 4,625,457 |

For C⁺ try reduced first. It uses the proved local exclusion in section 9.
For a port using only the original five ordinary methods try reducedDirect.
Both simplified versions use only the elementary nonvanishing shortcuts of
section 6. The compact and direct versions each require one general support
test. The full version has only ordinary methods and is available through
the optional --include-full flag to r5_lean_emit.py.

The format game7-r5-postorder-1 stores a sorted list of distinct leaf records
in records. The uses array counts the occurrences in the expanded trees.
Each of the four programs starts with an empty stack. Keep a shared table
of previous splits, initially empty, between programs.

| token | operation |
|---|---|
| t < 0 | Push records[-1-t]. |
| 0 ≤ t < 32 | Pop the right tree, then the left. Build [t,left,right], append this tree to the split table, and push it. Require different endpoint indices. |
| t ≥ 32 | Push split table entry t-32, which must already exist. |

The final stack must have exactly one tree. Process programs in order 0..3.
The table shares syntax. Each occurrence must be checked in its own cell.
The header supplies the original tree metadata. The expanded tree has a
canonical JSON serialization and SHA-256 digest. r5_pack.py check takes the
expanded file first, then the packed file, and compares every expanded byte.
A check of r5_compact_tree.json, for example, takes r5_min_exterior.json as
its first input. The corresponding expansions for reduced, reducedDirect,
direct and full are r5_simple_exterior.json, r5_simple_direct.json,
r5_min_direct.json and r5_min_native.json.

## 9. The rational contact-box rule

A leaf [5,0,0] may be used only in the large regimes. Its four vertices in
normalized (b,c,e) must each lie within 1/512 in every coordinate of
(0.19745,0.27730,0.04360). Affineness implies containment of the whole cell.
The ordinary leaves of these forests are replayed at the slightly lower
C₀=0.06709862973774. A strict failure at C⁺ is a strict failure at C₀ on
those cells, since all cost multipliers in section 4 have the indicated sign.
The local rule itself uses C⁺. In particular the header's C₀ is not an upper
bound on the whole problem.

The exact local calculation is in r5_floor_proof.md. The parameters of the
substitution are stored as decimal strings in local.reference, in order
x₀, y₀′, z₀, ρ. Set

    U=(b-x₀)/4,  V=(c-y₀′)/4,  W=e-z₀+U-V.

They satisfy |2000U|≤1, |2000V|≤1, |2000W|≤6 by the triangle inequality
and the three checked radius comparisons. In Lean use
Game7.Round5.Contact.no_active_point with ind equal to the low bit of the
type, g as in section 1, k=1-h, and z the graph density E(Y)/c². The three
Bounded hypotheses are the inequalities just stated.

The Lean definitions use integer-scaled masses B=S b, Cc=S c, Ee=S e
with S=10^42. They equal bCoord U, cCoord V, eCoord U V W respectively.
The only costs needed in this leaf are the normalized rows of section 4.
The correspondence to the arguments of Active is as follows.

| Lean expression on scaled masses | normalized expression |
|---|---|
| thetaOne | S² Q for θ=1 |
| scaled3 | 4 S³ row₃ |
| scaled4 | 8 S⁴ row₄ |
| scaled13 | 12 S³ row₁₃ |
| contactRow U V W | 24 S⁸ H at C⁺, as defined in r5_floor_proof.md |

These scale factors are all positive. The factors 4 and 12 account for the
contact value z=1/4 and the correction at 1/3. The initial excesses in
the Lean file are the costs at g=0, h=1, z=1/4. The scaled rows restore
the actual g, k and z. The two margin polynomials have positive integer
lower bounds after the substitution. The proof combines explicit monomial
bounds, the identity for the same list of 104 coefficients, completion of
squares, and the θ=1 ellipse. It concludes that the indicated three rows
cannot all be strictly positive on this box. The calculation requires no
calculus lemma or numerical root in Lean.

## 10. Exact pruning and its scope

r5_prune.py computes a minimum under pruning of each supplied binary
subdivision. A pruning can replace a subtree by a terminal on the identical
parent cell. It keeps every remaining split, including its edge, fraction,
and orientation. The two local forests also permit the single fixed box
rule tested in section 9. The full and direct forests disallow it.

At a pair of terminal children, enumerate every admissible single pair and
every ordered pair of distinct pairs. Mixing a pair with itself only changes
a positive scale. The enumeration includes raw rows even when Z has one
sign. For a mixture q, first raise both rows to the maximum of their two
degrees. All coefficient tests are then linear in q, except for the
discriminants, which are quadratic. Also check the second z endpoint if
either row is raw. If the mixed Z vanishes identically the second endpoint
just repeats the first up to positive scaling. Point tests on vertices and
the centroid only reject impossible candidates. The full coefficient test
determines acceptance.

r5_grid.py covers every signed integer exponent k. For a quadratic
a+bq+cq², handle the linear and zero-constant cases by division by positive
q where appropriate. Opposite signs of a and c imply a single positive
root. With equal signs and b of opposite sign, split at the grid neighbors
of -b/(2c) and search each monotone part. Put M equal to 16 times three
plus 16 times the largest bit length of the coefficients. At exponents
-M and M, the nonzero constant and leading terms respectively dominate
the other two. Integer bisection therefore gives closed integer intervals
with both infinite tails accounted for. Intersect these intervals over all
the tested coefficients. All returned records are replayed exactly.

Substitution from a parent to a child is linear with nonnegative entries.
It preserves every nonnegative-coefficient certificate and every necessary
strict sign on the open path. The general support test is equivalent to
nonvanishing there under the checked coefficient signs. Membership in the
fixed box is hereditary as well. Thus any possible terminal at an ancestor
would also cover every remaining descendant pair of sibling leaves. Once
none can be merged, no pruning with fewer leaves exists.

| Input subdivision | Starting leaves | Merges | Minimum | Final sibling pairs |
|---|---:|---:|---:|---:|
| r5_compact_exterior.json | 486 | 15 | 471 | 82 |
| r5_lean_direct.json | 549 | 15 | 534 | 88 |
| r5_tree.json | 10,051 | 1,709 | 8,342 | 1,215 |

The three r5_prune_*.json receipts give all merges by root and path. The
record refinements in r5_simplify.py keep the exact same subdivision. This
is a minimum for the specified pruning problem. Different splits, different
local lemmas, and minimization of the dictionary size are separate problems.

## 11. Lean integration status

The three files use core Lean 4.37.1. They may be concatenated in the order
r5_algebra.lean, r5_contact.lean, r5_lean_data.lean. All declarations are in
Game7.Round5 or a subnamespace. r5_lean_check.py regenerates the data and
local calculation, compares their bytes, checks the files together and
queries the axioms of each theorem and each forest. No native_decide,
bv_decide or sorry occurs in the Lean sources. The only axioms reported
are propext, Quot.sound and Classical.choice.

* Algebra includes the elementary cut equalities, cancellation, both
  ellipse expansions, triangle_linear, interval_endpoints, box_support,
  tangent_support, ellipse_support, strict_elimination, split_coverage
  and coeff_nonneg.
* Contact includes a proof of no_active_point over an arbitrary linearly
  ordered commutative ring, using the exact constants of this package.
* Tree b n is indexed by local-rule permission and its number of leaves.
  Forest b n stores four such roots and the size equation. Tree.sound
  supplies induction from ordinary, local and split soundness to a cell.

The remaining port must derive the graph hypotheses, the existence of the
interior path, and rounding in Lean. It must connect ordinary leaf records
to actual coefficient calculations and kernel-check those results on the
four root cells. It must also connect box membership and the normalized
rows to the scaled local definitions above. Tree.sound alone does not
establish any of those hypotheses. The proof package contains no completed
Lean theorem about D(G), and no external grader run is claimed.
