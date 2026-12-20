# The exact limit of the twenty-row relaxation

## Meaning of the result

The relaxation here is exactly the failure system in the graph reduction.
It has four regimes, the box, the two ellipse constraints, the z bounds and
the applicable strict rows. Define its floor as the infimum of C for which
no strict failing point exists. The floor is an algebraic number C★.
The script r5_floor.py verifies the following rational enclosure of width
10⁻⁷⁵, including a feasible scalar point at the lower end.

    0.067098629737746009803239156131623043189237364878660144933366052327035560032
      < C★ <
    0.067098629737746009803239156131623043189237364878660144933366052327035560033

The result limits this particular system of inequalities. The obstruction is
a tuple of scalars. A graph with those parameters need not exist. In particular
this argument does not disprove the proposed graph constant 425/6498.

## Root and lower bound

Normalize N=1. In either large regime write a=1-b-c, y=c-e, m=1/2-y,
n=a-m and r=1/2-c. At g=0, h=1, z=1/4 define

    L  = m y + y²/4 - C
    U  = (n+b)e + n b - e(c+y)/4 - C
    U₀ = r c + (a-1/2)b - c²/4 - C
    F₃ = e L + y U
    F₄ = (c/2) L + m y U₀.

These are rows 3 and 4 at that point. Rows 13 and 14 have the same values
because their corrections vanish at z=1/4. With x=(b,c,e), solve for
(x,C,λ) in the five-equation system

    F₃ = F₄ = 0,    ∇ₓ [ λF₃ + (1-λ)F₄ ] = 0.

The center and radius of the isolating cube are in the root object in
r5_floor.json. All five coordinates have radius 10⁻⁸⁰. The handwritten
seed is used only to specify rational data. Let f denote the system, x₀
its five-dimensional center, J its Jacobian and B=J(x₀)⁻¹. Exact Gaussian
elimination checks invertibility. Taylor expansion with the triangle
inequality encloses each entry of J on the closed cube. In the max norm
the checker proves

    q = sup ||I - B J||∞ < 1/2,
    ||B f(x₀)||∞ + q · radius < radius.

Here the stored q is an upper bound. Hence x↦x-B f(x) maps the closed cube
to itself and is a strict contraction by the mean value inequality.
The contraction theorem gives a unique root there. The rational interval
also certifies an invertible Jacobian at that root, so it is an isolated
simple zero of rational polynomials.

At the root both ellipses hold with equality, and all other applicable
rows are strictly positive by the interval enclosures. All their derivatives
with respect to C are negative, including those of the four zero rows.
Thus for every smaller C this point satisfies the full strict failure system.
The obstruction object additionally records exact rational positive slacks
at the lower decimal endpoint, using only rational b,c,e and both large
regimes. Slots 7,8,17,18 are disabled here. The two aliases 11,12 duplicate
rows 1,2.

## Local upper bound

For x in the closed box with center (0.19745,0.27730,0.04360) and coordinate
radius 1/512, a>1/2, e,y>0, c<1/3. The row coefficients of z satisfy

    Z₃  = -c e y < 0
    Z₄  = c y²/2 - m y c² > 0
    Z₁₃ = Z₃ - 4 e y (1/3-c) < 0.

Evaluate the following ratio once at the isolated root and then keep it
constant as x varies.

    ρ = -[(1-λ)Z₄+λZ₃] / [(1-λ)Z₄+λZ₁₃] > 0.

Its enclosure is contained in (0.66489336919776547,0.66489336919776549).
Use the positive row combination

    T = Z₄ (row₃ + ρ row₁₃) - (Z₃+ρ Z₁₃) row₄.

The z term cancels. The theta-one tangent test holds for both orientations
throughout this box, so T≤T(g=0,h=1). The latter equals the polynomial

    H(x) = (1+ρ) Z₄ F₃ - (Z₃+ρ Z₁₃) F₄,    C=C★.

At x★ the two F terms vanish. The gradient terms from differentiating their
multipliers therefore vanish as well. The remaining gradient is proportional
to λ∇F₃+(1-λ)∇F₄ by the definition of ρ. Consequently H(x★)=0 and
∇H(x★)=0 exactly.

For the matrix -∇²H use the basis (4,0,-1), (0,4,1), (0,0,1). Its determinant
is 16. The checker expands each transformed entry around the rational box
center, including narrow rational bounds for the constant values C★ and ρ.
For a polynomial Σ aᵢ uⁱ in centered coordinates of radii r, the absolute
variation from a₀ is bounded by Σ_{i≠0} |aᵢ| rⁱ. This proves that every
diagonal entry exceeds the sum of the off-diagonal absolute values in its
row, with a positive lower gap recorded for each row. The inequality
2|uv|≤u²+v² proves positive definiteness. Therefore H is strictly concave.
Restriction to any segment from x★ gives H≤0. It follows that T≤0,
contradicting the strict failure rows in the entire box.

## Exterior and exact rational certificates

The exterior tree covers the four original simplices. Its ordinary leaves are
verified by the original integer arithmetic plus strict multiplier and G,H
checks at the slightly smaller C₀=0.06709862973774. At any larger coefficient,
strict positivity would imply strict positivity at C₀ because the rows are
decreasing in C. A leaf [5,0,0] is used only in this exterior tree. The
checker requires the large regime and tests membership of all four vertices
in the local box by exact rational comparisons. Convexity includes their
whole tetrahedron. Thus the exterior tree and the local proof rule out
every strict failure at C★, matching the lower bound. No claim here relies
on a failed search, a numerical optimizer or a purported realizing graph.

Use the ordinary tree files for a purely finite rational verification without
a local calculus lemma. Their records use only the five original methods.

## A finite rational local lemma for the upper endpoint

For just the upper endpoint C⁺ there is a second proof that needs no fixed
point or derivative argument. All constants in this section are exact
rationals. They are embedded in the compact certificate. Use

    x = 0.197451142513243723345465815369645610898070
    y = 0.277298619953544423880886836360507026641929
    z = 0.043599284052849735253003508996913001108163
    ρ = 0.664893369197765477972381719230801663681308
    b = x + 4U,   c = y + 4V,   e = z - U + V + W.

Here x,y,z are only center coordinates. The graph parameter z has already
been eliminated from T. The radius-1/512 box is contained in the image of
|U|≤1/2000, |V|≤1/2000, |W|≤3/1000. For example the W bound follows from
|e-z|+|U|+|V|. The checkers verify the three containment inequalities exactly.

Expand Z₄, -Z₃, -Z₁₃ and the theta-one tangent margin 4PR·Hₕ-P(P+R)·G
in these three variables. Here Hₕ and G denote the h and g coefficients of T.
For each polynomial a₀+Σ aₖ tᵏ, subtract Σ |aₖ| rᵏ from a₀, using only
nonconstant terms and the three radii r. The resulting lower bounds are
strictly positive for both orientations, as are b, e, c-e, a-1/2, 1/3-c.
For this fixed rational ρ the same elimination therefore gives T≤H.

The polynomial H at C⁺ has degree seven and 104 terms. The complete exact
coefficient list is in r5_local_terms.json, in increasing lexicographic order
of exponents. Each entry [i,j,k,q] denotes q Uⁱ Vʲ Wᵏ. Keep the constant,
linear terms and pure squares. In any other term choose two factors with
largest radii, allowing repetition. Bound all remaining factors by their
radii and the two chosen factors by |tᵢ tⱼ|≤(tᵢ²+tⱼ²)/2. The resulting upper
bounds on all three quadratic coefficients are at most -1/200. Writing v
for the constant and ℓ for the three linear coefficients gives

    H ≤ v + Σ (ℓᵢ tᵢ - tᵢ²/200)
      ≤ v + 50 Σ ℓᵢ² < -2.2869341199 · 10⁻⁷⁸.

The last comparison uses exact rational arithmetic. This contradicts T>0.
Both r5_local_exact.py and the independent r5_standalone.py reconstruct the
coefficients from the row formulas and check the final bound. The 104-term
file is a convenience for a port and supplies no trusted numerical input.
The exterior cells still use C₀, with the same monotonicity implication.

## What the enclosure means

C⁺ is the smallest passing coefficient on the 10⁻⁷⁵ decimal grid. The
neighbor immediately below it has a rational strict obstruction. The
algebraic floor is specified by its isolating equations, with a real upper
proof at the root itself. No claim of a least rational strictly above that
root is needed. The graph reduction proves the finite bound with C⁺ even
if one elects to use only the rational proof.
