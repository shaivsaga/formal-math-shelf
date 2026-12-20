import Poly4Sound

/-!
# Kernel verification of the 471-leaf forest

Each occurrence of a leaf is checked in its own cell. For ordinary leaves
the expensive sparse products are certified by a packed integer evaluation
(Kronecker substitution). The packing is used only to prove acceptance by
the original checker. The final theorem uses `forest_sound` on all four
trees of `reduced`.

* First we prove ordering, homogeneity and size bounds for the sparse lists.
* We then show that a single bit mask detects negative coefficients and
  transfer that test through every operation used in an ordinary leaf.
* The four roots are proved by splitting the tree and checking individual
  leaves in the kernel. Contact leaves use the original radius test.
-/

/-!
## Order, degree and coefficient bounds

The sign test in the forest verifier will read the coefficients as digits.
For this we need three invariants of the original list operations. A list is
ordered without duplicate monomials, its monomials have a common degree, and
the sum of absolute values is bounded. None of these invariants requires an
assumption about which cancellations occur.
-/

namespace Game7.Round5.Packed

abbrev Term := Mono × Int

def degree (m : Mono) := m.e0 + m.e1 + m.e2 + m.e3

/-- The sum of the absolute coefficients bounds every digit before packing. -/
def mass : Poly4 → Nat
  | [] => 0
  | t :: p => t.2.natAbs + mass p

def Before (a b : Mono) : Prop := a.lt b = true

def Above (a : Mono) (p : Poly4) : Prop := ∀ t ∈ p, Before a t.1

structure Shape (d : Nat) (p : Poly4) : Prop where
  ordered : p.Pairwise (fun a b => Before a.1 b.1)
  homogeneous : ∀ t ∈ p, degree t.1 = d

variable {d e : Nat} {a b c : Mono} {p q : Poly4} {t : Term}

-- The sparse checker keeps its merge, division and multiplication helpers
-- private. In each abbreviation below, unification infers the helper from
-- the public operation's defining equation. The proof by reflexivity pins
-- the abbreviation to the actual implementation, including its recursion.
private def emit (t : Term) (p : Poly4) : Poly4 := if t.2 = 0 then p else t :: p

private def times (a : Term) (q : Poly4) : Poly4 :=
  q.map (fun b => (Mono.add a.1 b.1, a.2 * b.2))

private abbrev merge : Poly4 → Poly4 → Poly4 :=
  let get (op : Poly4 → Poly4 → Poly4)
      (_ : ∀ p q, addNorm p q = op (normalize p) (normalize q)) := op
  get _ (fun _ _ => rfl)

private abbrev divide : Poly4 → Int → Poly4 :=
  let get (op : Poly4 → Int → Poly4) (_ : ∀ p k, divExact p k = normalize (op p k)) := op
  get _ (fun _ _ => rfl)

private abbrev products : Poly4 → Poly4 → List Poly4 :=
  let get (op : Poly4 → Poly4 → List Poly4)
      (_ : ∀ p q, mulNorm p q = (op (normalize p) (normalize q)).foldr merge []) := op
  get _ (fun _ _ => rfl)

private abbrev insert : Term → (Poly4 → Poly4) → Poly4 → Poly4 :=
  let get (op : Term → (Poly4 → Poly4) → Poly4 → Poly4)
      (_ : ∀ t p, merge (t :: p) = op t (merge p)) := op
  get _ (fun _ _ => rfl)

private abbrev carry : Poly4 → List Poly4 → List Poly4 :=
  let get (op : Poly4 → List Poly4 → List Poly4)
      (_ : ∀ p q, products p q = p.foldr (fun a qs => op (times a q) qs) []) := op
  get _ (fun _ _ => rfl)

private theorem emit_eq (t : Term) (p : Poly4) :
    emit t p = if t.2 = 0 then p else t :: p := rfl

private theorem insert_nil (t : Term) (r : Poly4 → Poly4) :
    insert t r [] = emit t (r []) := rfl

private theorem insert_cons (t : Term) (r : Poly4 → Poly4) (b : Term) (q : Poly4) :
    insert t r (b :: q) =
      if t.1.lt b.1 then emit t (r (b :: q))
      else if t.1 = b.1 then emit (t.1, t.2 + b.2) (r q)
      else b :: insert t r q := rfl

private theorem merge_nil (q : Poly4) : merge [] q = q := rfl

private theorem merge_cons (t : Term) (p q : Poly4) :
    merge (t :: p) q = insert t (merge p) q := rfl

private theorem insert_eq (a : Term) (q : Poly4) :
    insertTerm a q = merge [a] q := rfl

private theorem add_eq (p q : Poly4) :
    add p q = merge (normalize p) (normalize q) := rfl

private theorem mul_eq (p q : Poly4) :
    mul p q = (products (normalize p) (normalize q)).foldr merge [] := rfl

private theorem scale_cons (k : Int) (m : Mono) (z : Int) (p : Poly4) :
    scaleInt k ((m, z) :: p) = emit (m, k * z) (scaleInt k p) := rfl

private theorem div_eq (p : Poly4) (k : Int) :
    divExact p k = normalize (divide p k) := rfl

/-! ### Insertion, merging and normalization -/

private theorem before_iff (a b : Mono) : Before a b ↔
    a.e0 < b.e0 ∨ a.e0 = b.e0 ∧ (a.e1 < b.e1 ∨ a.e1 = b.e1 ∧
      (a.e2 < b.e2 ∨ a.e2 = b.e2 ∧ a.e3 < b.e3)) := by
  unfold Before Mono.lt
  simp only [bne_iff_ne, ne_eq]
  split_ifs <;> simp only [decide_eq_true_eq] <;> omega

theorem Before.trans (hab : Before a b) (hbc : Before b c) : Before a c := by
  rw [before_iff] at *
  omega

private theorem before_rev (h : ¬ Before a b) (hne : a ≠ b) : Before b a := by
  cases a
  cases b
  simp only [before_iff, ne_eq, Mono.mk.injEq] at *
  omega

private theorem before_add (k : Mono) (h : Before a b) :
    Before (k.add a) (k.add b) := by
  simp only [before_iff, Mono.add] at *
  omega

theorem shape_nil : Shape d [] := ⟨.nil, by simp⟩

theorem shape_cons : Shape d (t :: p) ↔ degree t.1 = d ∧ Above t.1 p ∧ Shape d p := by
  constructor
  · rintro ⟨ho, hh⟩
    rw [List.pairwise_cons] at ho
    rw [List.forall_mem_cons] at hh
    exact ⟨hh.1, ho.1, ho.2, hh.2⟩
  · rintro ⟨hd, ha, ho, hh⟩
    exact ⟨List.pairwise_cons.mpr ⟨ha, ho⟩, List.forall_mem_cons.mpr ⟨hd, hh⟩⟩

private theorem above_cons : Above a (t :: p) ↔ Before a t.1 ∧ Above a p :=
  List.forall_mem_cons

private theorem above_emit (ht : Before a t.1) (hp : Above a p) : Above a (emit t p) := by
  rw [emit_eq]
  split
  · exact hp
  · exact above_cons.mpr ⟨ht, hp⟩

private theorem above_insert {r : Poly4 → Poly4} (ht : Before a t.1)
    (hr : ∀ q, Above a q → Above a (r q)) (hp : Above a p) : Above a (insert t r p) := by
  induction p with
  | nil => exact above_emit ht (hr _ hp)
  | cons b p ih =>
    rw [insert_cons]
    obtain ⟨hb, hq⟩ := above_cons.mp hp
    split
    · exact above_emit ht (hr _ hp)
    · split
      · exact above_emit ht (hr _ hq)
      · exact above_cons.mpr ⟨hb, ih hq⟩

private theorem above_merge (hp : Above a p) (hq : Above a q) : Above a (merge p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons t p ih =>
    obtain ⟨ht, hp'⟩ := above_cons.mp hp
    rw [merge_cons]
    exact above_insert ht (fun _ h => ih hp' h) hq

private theorem shape_emit (ht : degree t.1 = d) (ha : Above t.1 p) (hp : Shape d p) :
    Shape d (emit t p) := by
  rw [emit_eq]
  split
  · exact hp
  · exact shape_cons.mpr ⟨ht, ha, hp⟩

private theorem shape_insert {r : Poly4 → Poly4} (ht : degree t.1 = d)
    (hr : ∀ q, Shape d q → Shape d (r q))
    (ha : ∀ m, m = t.1 ∨ Before m t.1 → ∀ q, Above m q → Above m (r q))
    (hp : Shape d p) : Shape d (insert t r p) := by
  induction p with
  | nil => exact shape_emit ht (ha _ (.inl rfl) _ (by simp [Above])) (hr _ hp)
  | cons b p ih =>
    obtain ⟨hb, hab, hq⟩ := shape_cons.mp hp
    rw [insert_cons]
    split
    · rename_i h
      have hup : Above t.1 (b :: p) :=
        above_cons.mpr ⟨h, fun x hx => Before.trans h (hab x hx)⟩
      exact shape_emit ht (ha _ (.inl rfl) _ hup) (hr _ hp)
    · rename_i h
      split
      · rename_i he
        exact shape_emit ht (ha _ (.inl rfl) _ (he.symm ▸ hab)) (hr _ hq)
      · rename_i he
        have hbt := before_rev h he
        exact shape_cons.mpr ⟨hb, above_insert hbt (ha _ (.inr hbt)) hab, ih hq⟩

private theorem shape_merge (hp : Shape d p) (hq : Shape d q) : Shape d (merge p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons t p ih =>
    obtain ⟨ht, ha, hp'⟩ := shape_cons.mp hp
    rw [merge_cons]
    refine shape_insert ht (fun _ h => ih hp' h) ?_ hq
    intro m hm r hr
    apply above_merge _ hr
    rcases hm with rfl | h
    · exact ha
    · exact fun x hx => h.trans (ha x hx)

private theorem mass_emit (t : Term) (p : Poly4) : mass (emit t p) = t.2.natAbs + mass p := by
  rw [emit_eq]
  split
  · rename_i h
    simp [h]
  · rfl

private theorem mass_insert (t : Term) (r : Poly4 → Poly4) (w : Nat)
    (hr : ∀ q, mass (r q) ≤ w + mass q) (p : Poly4) :
    mass (insert t r p) ≤ t.2.natAbs + w + mass p := by
  induction p with
  | nil =>
    rw [insert_nil, mass_emit]
    have := hr []
    omega
  | cons b q ih =>
    rw [insert_cons]
    split
    · rw [mass_emit]
      have := hr (b :: q)
      omega
    · split
      · rw [mass_emit, mass]
        have := hr q
        have := Int.natAbs_add_le t.2 b.2
        dsimp only
        omega
      · rw [mass, mass]
        omega

private theorem mass_merge (p q : Poly4) : mass (merge p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [merge_nil, mass]
  | cons t p ih =>
    rw [merge_cons, mass]
    exact mass_insert t _ _ ih q

theorem shape_normalize (h : ∀ t ∈ p, degree t.1 = d) : Shape d (normalize p) := by
  induction p with
  | nil => exact shape_nil
  | cons t p ih =>
    rw [List.forall_mem_cons] at h
    change Shape d (insertTerm t (normalize p))
    rw [insert_eq]
    exact shape_merge (shape_cons.mpr ⟨h.1, by simp [Above], shape_nil⟩) (ih h.2)

theorem mass_normalize (p : Poly4) : mass (normalize p) ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih =>
    change mass (insertTerm t (normalize p)) ≤ _
    rw [insert_eq]
    exact (mass_merge _ _).trans (by simpa [mass] using ih)

theorem Shape.add (hp : Shape d p) (hq : Shape d q) : Shape d (add p q) := by
  rw [add_eq]
  exact shape_merge (shape_normalize hp.homogeneous) (shape_normalize hq.homogeneous)

theorem mass_add (p q : Poly4) : mass (add p q) ≤ mass p + mass q := by
  rw [add_eq]
  exact (mass_merge _ _).trans (Nat.add_le_add (mass_normalize _) (mass_normalize _))

/-! ### Signs, scaling and division -/

private theorem above_neg (ha : Above a p) : Above a (neg p) := by
  induction p with
  | nil => exact ha
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [neg]
    obtain ⟨h, h'⟩ := above_cons.mp ha
    exact above_cons.mpr ⟨h, ih h'⟩

theorem Shape.neg (hp : Shape d p) : Shape d (neg p) := by
  induction p with
  | nil => exact shape_nil
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [Game7.Round5.neg]
    obtain ⟨h, ha, h'⟩ := shape_cons.mp hp
    exact shape_cons.mpr ⟨h, above_neg ha, ih h'⟩

theorem mass_neg (p : Poly4) : mass (neg p) = mass p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    simp [neg, mass, ih]

private theorem above_scale (k : Int) (ha : Above a p) : Above a (scaleInt k p) := by
  induction p with
  | nil => exact ha
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [scale_cons]
    obtain ⟨h, h'⟩ := above_cons.mp ha
    exact above_emit h (ih h')

theorem Shape.scale (hp : Shape d p) (k : Int) : Shape d (scaleInt k p) := by
  induction p with
  | nil => exact shape_nil
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [scale_cons]
    obtain ⟨h, ha, h'⟩ := shape_cons.mp hp
    exact shape_emit h (above_scale k ha) (ih h')

theorem mass_scale (k : Int) (p : Poly4) : mass (scaleInt k p) = k.natAbs * mass p := by
  induction p with
  | nil => simp [scaleInt, mass]
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [scale_cons, mass_emit, ih, mass]
    simp only [Int.natAbs_mul, Nat.mul_add]

private theorem divide_cons (m : Mono) (z : Int) (p : Poly4) (k : Int) :
    divide ((m, z) :: p) k = (m, z / k) :: divide p k := rfl

theorem Shape.divExact (hp : Shape d p) (k : Int) : Shape d (divExact p k) := by
  rw [div_eq]
  apply shape_normalize
  induction p with
  | nil => exact hp.homogeneous
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [divide_cons, List.forall_mem_cons]
    obtain ⟨h, _, h'⟩ := shape_cons.mp hp
    exact ⟨h, ih h'⟩

theorem mass_div (p : Poly4) (k : Nat) (hd : ∀ t ∈ p, (k : Int) ∣ t.2) :
    k * mass (divExact p k) ≤ mass p := by
  rw [div_eq]
  refine (Nat.mul_le_mul_left k (mass_normalize _)).trans (le_of_eq ?_)
  induction p with
  | nil => exact Nat.mul_zero _
  | cons t p ih =>
    rcases t with ⟨m, z⟩
    rw [List.forall_mem_cons] at hd
    rw [divide_cons, mass, mass, Nat.mul_add, ih hd.2]
    have h := congrArg Int.natAbs (Int.mul_ediv_cancel' hd.1)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg (· + mass p) h

/-! ### Products and binary carries -/

private theorem shape_times (t : Term) (hq : Shape e q) :
    Shape (degree t.1 + e) (times t q) := by
  change Shape _ (q.map (fun b => (Mono.add t.1 b.1, t.2 * b.2)))
  constructor
  · rw [List.pairwise_map]
    exact hq.ordered.imp (fun h => before_add _ h)
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    rw [← hq.homogeneous b hb]
    simp only [degree, Mono.add]
    omega

private theorem mass_times (t : Term) (q : Poly4) : mass (times t q) = t.2.natAbs * mass q := by
  change mass (q.map (fun b => (Mono.add t.1 b.1, t.2 * b.2))) = _
  induction q with
  | nil => simp [mass]
  | cons b q ih => simp only [List.map_cons, mass, ih, Int.natAbs_mul, Nat.mul_add]

private theorem carry_nil (p : Poly4) : carry p [] = [p] := rfl
private theorem carry_empty (p : Poly4) (qs : List Poly4) : carry p ([] :: qs) = p :: qs := rfl
private theorem carry_full (p : Poly4) (t : Term) (q : Poly4) (qs : List Poly4) :
    carry p ((t :: q) :: qs) = [] :: carry (merge p (t :: q)) qs := rfl

private theorem shape_carry {qs : List Poly4} (hp : Shape d p) (hs : ∀ q ∈ qs, Shape d q) :
    ∀ q ∈ carry p qs, Shape d q := by
  induction qs generalizing p with
  | nil =>
    rw [carry_nil, List.forall_mem_cons]
    exact ⟨hp, by simp⟩
  | cons q qs ih =>
    rw [List.forall_mem_cons] at hs
    cases q with
    | nil =>
      rw [carry_empty, List.forall_mem_cons]
      exact ⟨hp, hs.2⟩
    | cons b q =>
      rw [carry_full, List.forall_mem_cons]
      exact ⟨shape_nil, ih (shape_merge hp hs.1) hs.2⟩

private def masses (qs : List Poly4) := (qs.map mass).sum

private theorem masses_cons (q : Poly4) (qs : List Poly4) :
    masses (q :: qs) = mass q + masses qs := by simp [masses]

private theorem masses_carry (p : Poly4) (qs : List Poly4) :
    masses (carry p qs) ≤ mass p + masses qs := by
  induction qs generalizing p with
  | nil => rw [carry_nil, masses_cons]
  | cons q qs ih =>
    cases q with
    | nil => simp only [carry_empty, masses_cons, mass, Nat.zero_add, le_refl]
    | cons b q =>
      rw [carry_full, masses_cons, show mass [] = 0 from rfl, Nat.zero_add, masses_cons]
      exact (ih _).trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (mass_merge _ _) _)

private theorem products_cons (a : Term) (p q : Poly4) :
    products (a :: p) q = carry (times a q) (products p q) := rfl

private theorem shape_products (hp : Shape d p) (hq : Shape e q) :
    ∀ r ∈ products p q, Shape (d + e) r := by
  induction p with
  | nil => change ∀ r ∈ ([] : List Poly4), Shape _ r; simp
  | cons a p ih =>
    obtain ⟨ha, _, hp'⟩ := shape_cons.mp hp
    rw [products_cons]
    refine shape_carry ?_ (ih hp')
    exact ha ▸ shape_times a hq

private theorem masses_products (p q : Poly4) : masses (products p q) ≤ mass p * mass q := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    rw [products_cons, mass, Nat.add_mul]
    apply (masses_carry _ _).trans
    rw [mass_times]
    exact Nat.add_le_add_left ih _

private theorem shape_fold {qs : List Poly4} (hs : ∀ q ∈ qs, Shape d q) :
    Shape d (qs.foldr merge []) := by
  induction qs with
  | nil => exact shape_nil
  | cons q qs ih =>
    rw [List.forall_mem_cons] at hs
    exact shape_merge hs.1 (ih hs.2)

private theorem mass_fold (qs : List Poly4) : mass (qs.foldr merge []) ≤ masses qs := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [List.foldr_cons, masses_cons]
    exact (mass_merge _ _).trans (Nat.add_le_add_left ih _)

theorem Shape.mul (hp : Shape d p) (hq : Shape e q) : Shape (d + e) (mul p q) := by
  rw [mul_eq]
  exact shape_fold (shape_products (shape_normalize hp.homogeneous)
    (shape_normalize hq.homogeneous))

theorem mass_mul (p q : Poly4) : mass (mul p q) ≤ mass p * mass q := by
  rw [mul_eq]
  exact (mass_fold _).trans ((masses_products _ _).trans
    (Nat.mul_le_mul (mass_normalize _) (mass_normalize _)))

end Game7.Round5.Packed

/-!
## A sign test by integer evaluation

For a homogeneous polynomial of degree less than r, the first three
exponents determine the fourth. In lexicographic order their base-r codes
are strictly increasing. Use each code as a digit position in base
B = 2^(w+1). The test checks the high bit of every digit simultaneously.

The proof carries the lower digits as a nonnegative prefix below the next
place value. A negative coefficient with magnitude below B/2 would set its
high bit, regardless of any coefficients at higher positions.
-/

namespace Game7.Round5.Packed

structure Ctx where
  r : Nat
  w : Nat

namespace Ctx

def half (C : Ctx) := 2 ^ C.w
def base (C : Ctx) := 2 ^ (C.w + 1)
def slot (C : Ctx) (m : Mono) := (m.e0 * C.r + m.e1) * C.r + m.e2

/-- The geometric sum places one high bit at every possible slot. -/
def mask (C : Ctx) := C.half * ((C.base ^ (C.r ^ 3) - 1) / (C.base - 1))

variable (C : Ctx)

theorem half_pos : 0 < C.half := by unfold half; positivity
theorem base_eq : C.base = C.half * 2 := pow_succ _ _
theorem base_ge : 2 ≤ C.base := by rw [base_eq]; have := C.half_pos; omega
theorem base_pos : 0 < C.base := by have := C.base_ge; omega

private theorem digit_lt {a b m : Nat} (n : Nat) (h : a < b) (hm : m < C.r) :
    a * C.r + m < b * C.r + n := by
  calc
    _ < a * C.r + C.r := Nat.add_lt_add_left hm _
    _ = (a + 1) * C.r := (Nat.succ_mul _ _).symm
    _ ≤ b * C.r + n := (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)

theorem slot_lt {m : Mono} (h : degree m < C.r) : C.slot m < C.r ^ 3 := by
  unfold degree at h
  have h1 := C.digit_lt (a := m.e0) (b := C.r) (m := m.e1) 0 (by omega) (by omega)
  have h2 := C.digit_lt (m := m.e2) 0 h1 (by omega)
  simpa only [slot, Nat.add_zero, pow_succ, pow_zero, Nat.one_mul] using h2

theorem slot_mono {m n : Mono} (h : Before m n) (he : degree m = degree n)
    (hd : degree m < C.r) : C.slot m < C.slot n := by
  have hv : m.e0 < n.e0 ∨ m.e0 = n.e0 ∧ (m.e1 < n.e1 ∨ m.e1 = n.e1 ∧ m.e2 < n.e2) := by
    unfold degree at he
    rw [before_iff] at h
    omega
  unfold degree at hd
  unfold slot
  rcases hv with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩
  · exact C.digit_lt _ (C.digit_lt _ h0 (by omega)) (by omega)
  · rw [h0]
    exact C.digit_lt _ (Nat.add_lt_add_left h1 _) (by omega)
  · rw [h0, h1]
    exact Nat.add_lt_add_left h2 _

/-- Integer evaluation, presented as a sum of powers indexed by slots. -/
def encode (C : Ctx) : Poly4 → Int
  | [] => 0
  | t :: p => t.2 * (C.base : Int) ^ C.slot t.1 + C.encode p

/-- The same evaluation point as a vector for the real-valued lemmas. -/
noncomputable def point (C : Ctx) : Fin 4 → ℝ :=
  ![(C.base : ℝ) ^ (C.r * C.r), (C.base : ℝ) ^ C.r, (C.base : ℝ), 1]

private theorem point_mono (m : Mono) :
    m.eval C.point = (C.base : ℝ) ^ C.slot m := by
  change ((C.base : ℝ) ^ (C.r * C.r)) ^ m.e0 * ((C.base : ℝ) ^ C.r) ^ m.e1 *
    (C.base : ℝ) ^ m.e2 * 1 ^ m.e3 = _
  rw [one_pow, mul_one, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  unfold slot
  ring

theorem eval_point (p : Poly4) : evalPoly4 p C.point = (C.encode p : ℝ) := by
  induction p with
  | nil => simp [evalPoly4, encode]
  | cons t p ih =>
    rw [evalPoly4_cons, termEval, C.point_mono, ih, encode]
    push_cast
    rfl

private theorem geom_digit {i n : Nat} (h : i < n) :
    (∑ k ∈ Finset.range n, C.base ^ k) / C.base ^ i % 2 = 1 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_zero, Nat.div_one, geom_sum_succ, C.base_eq, Nat.mul_right_comm, Nat.mul_comm _ 2,
        Nat.mul_add_mod]
      decide
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, geom_sum_succ, Nat.mul_add_div C.base_pos,
        Nat.div_eq_of_lt (show 1 < C.base from C.base_ge), Nat.add_zero]
      exact ih (by omega)

private theorem mask_bit {i : Nat} (hi : i < C.r ^ 3) :
    C.mask.testBit (C.w + (C.w + 1) * i) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_add, pow_mul]
  change C.mask / (C.half * C.base ^ i) % 2 = 1
  rw [mask, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ C.half_pos,
    ← Nat.geomSum_eq C.base_ge]
  exact C.geom_digit hi

theorem digit_lt_half {x : Nat} (hx : x &&& C.mask = 0) {i : Nat} (hi : i < C.r ^ 3) :
    x % C.base ^ (i + 1) < C.base ^ i * C.half := by
  have ht := congrArg (fun n : Nat => n.testBit (C.w + (C.w + 1) * i)) hx
  rw [Nat.testBit_and, C.mask_bit hi, Bool.and_true,
    Nat.testBit_lt_two_pow (x := 0) (i := C.w + (C.w + 1) * i) (by positivity),
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, pow_add, pow_mul] at ht
  change x / (C.half * C.base ^ i) % 2 ≠ 1 at ht
  rw [Nat.mul_comm] at ht
  have hp := Nat.mul_pos (Nat.pow_pos (n := i) C.base_pos) C.half_pos
  have hpow : C.base ^ (i + 1) = C.base ^ i * C.half * 2 := by
    rw [pow_succ, Nat.mul_assoc, ← C.base_eq]
  have hb : x % C.base ^ (i + 1) / (C.base ^ i * C.half) < 1 := by
    rw [hpow, Nat.mod_mul_right_div_self]
    omega
  simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul hp).mp hb

/-- At place value `m`, the accumulated lower digits `r` are smaller than
`m`. All higher digits are multiples of `m * (h * 2)`. If `a` were negative,
the residue would be at least `m * h`, contradicting the bit test. -/
private theorem signed_step {x m h r a : Int} (hm : 0 < m)
    (hr : 0 ≤ r) (hr' : r < m) (ha : |a| < h)
    (hd : m * (h * 2) ∣ x - (r + a * m))
    (hx : x % (m * (h * 2)) < m * h) :
    0 ≤ a ∧ 0 ≤ r + a * m ∧ r + a * m < m * (h * 2) := by
  obtain ⟨hal, hau⟩ := abs_lt.mp ha
  have hlo : -(m * h) < r + a * m := by nlinarith
  have upper : r + a * m < m * h := by
    have hh' : a + 1 ≤ h := by omega
    nlinarith
  have hlo' : 0 ≤ r + a * m := by
    by_contra! hn
    obtain ⟨q, hq⟩ := hd
    have hq' : x = (r + a * m + m * (h * 2)) + m * (h * 2) * (q - 1) := by
      linear_combination hq
    rw [hq', Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by nlinarith) (by nlinarith)] at hx
    nlinarith
  refine ⟨?_, hlo', by nlinarith⟩
  by_contra! hn
  have : a ≤ -1 := by omega
  nlinarith

variable {C : Ctx} {p : Poly4} {d s : Nat}

private theorem encode_dvd (i : Nat) (hp : ∀ t ∈ p, i ≤ C.slot t.1) :
    (C.base : Int) ^ i ∣ C.encode p := by
  induction p with
  | nil => exact dvd_zero _
  | cons t p ih =>
    rw [List.forall_mem_cons] at hp
    rw [encode]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ hp.1) _) (ih hp.2)

private theorem read_digits {x : Int} (hx : 0 ≤ x) (hm : x.toNat &&& C.mask = 0)
    (hs : 0 < s) (hd : d < C.r) (hp : Shape d p) (hw : s * mass p < C.half)
    (r : Int) (hr : 0 ≤ r) (hr' : ∀ t ∈ p, r < (C.base : Int) ^ C.slot t.1)
    (he : x = r + s * C.encode p) : allNonneg p = true := by
  induction p generalizing r with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨ht, ha, hq⟩ := shape_cons.mp hp
    have hs' : (0 : Int) < s := by exact_mod_cast hs
    have hb : (0 : Int) < C.base := by exact_mod_cast C.base_pos
    have hi := C.slot_lt (m := t.1) (ht ▸ hd)
    let i := C.slot t.1
    have hrest : ∀ u ∈ p, i + 1 ≤ C.slot u.1 := fun u hu =>
      C.slot_mono (ha u hu) (ht.trans (hq.homogeneous u hu).symm) (ht ▸ hd)
    have hx' := C.digit_lt_half hm hi
    have hx'' : x % ((C.base : Int) ^ i * ((C.half : Int) * 2)) <
        (C.base : Int) ^ i * C.half := by
      have : (↑(x.toNat % C.base ^ (i + 1)) : Int) < ↑(C.base ^ i * C.half) :=
        Int.ofNat_lt.mpr hx'
      rw [Int.natCast_emod, Int.toNat_of_nonneg hx, Int.natCast_pow, pow_succ,
        Int.natCast_mul, Int.natCast_pow] at this
      exact this
    rw [mass, Nat.mul_add] at hw
    have habs : |(s : Int) * t.2| < C.half := by
      rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
      exact Int.ofNat_lt.mpr (by omega)
    rw [List.forall_mem_cons] at hr'
    have hdvd : (C.base : Int) ^ i * ((C.half : Int) * 2) ∣
        x - (r + (s : Int) * t.2 * (C.base : Int) ^ i) := by
      have hpow : (C.base : Int) ^ i * ((C.half : Int) * 2) = (C.base : Int) ^ (i + 1) := by
        rw [pow_succ]
        congr 1
      rw [hpow, he, encode]
      convert dvd_mul_of_dvd_right (encode_dvd (C := C) (i + 1) hrest) (s : Int) using 1
      dsimp only [i]
      ring
    obtain ⟨htn, hrn, hru⟩ := signed_step (pow_pos hb i)
      hr hr'.1 habs hdvd hx''
    have hnon := nonneg_of_mul_nonneg_right htn hs'
    change (decide (0 ≤ t.2) && allNonneg p) = true
    rw [Bool.and_eq_true_iff, decide_eq_true_eq]
    refine ⟨hnon, ih hq (by omega) _ hrn ?_ ?_⟩
    · intro u hu
      have hh := pow_le_pow_right₀ (show (1 : Int) ≤ C.base by omega) (hrest u hu)
      rw [pow_succ] at hh
      have hb' : (C.base : Int) = (C.half : Int) * 2 := by exact_mod_cast C.base_eq
      exact hru.trans_le (by rwa [← hb'])
    · rw [he, encode]
      dsimp only [i]
      ring

theorem nonneg_of_mask {x : Int} (hx : 0 ≤ x) (hm : x.toNat &&& C.mask = 0)
    (hs : 0 < s) (hd : d < C.r) (hp : Shape d p) (hw : s * mass p < C.half)
    (he : x = s * C.encode p) : allNonneg p = true := by
  have hb : (0 : Int) < C.base := by exact_mod_cast C.base_pos
  exact read_digits hx hm hs hd hp hw 0 le_rfl (fun _ _ => pow_pos hb _) (by simpa using he)

end Ctx

end Game7.Round5.Packed

/-!
## Arithmetic on packed values

A value stores one integer evaluation and a bound on the sum of absolute
coefficients. The relation `Holds` includes a positive integer scale. This
allows the original checker's exact common division to remain implicit in
the packed calculation.
-/

namespace Game7.Round5.Packed

structure Value where
  z : Int
  bound : Nat

namespace Value

instance : Zero Value := ⟨⟨0, 0⟩⟩
instance : Add Value := ⟨fun x y => ⟨x.z + y.z, x.bound + y.bound⟩⟩
instance : Neg Value := ⟨fun x => ⟨-x.z, x.bound⟩⟩
instance : Sub Value := ⟨fun x y => x + -y⟩
instance : Mul Value := ⟨fun x y => ⟨x.z * y.z, x.bound * y.bound⟩⟩

def scale (k : Int) (x : Value) : Value := ⟨k * x.z, k.natAbs * x.bound⟩

def nonneg (C : Ctx) (d : Nat) (x : Value) : Bool :=
  decide (d < C.r) && decide (x.bound < C.half) &&
    decide (0 ≤ x.z) && (x.z.toNat &&& C.mask == 0)

def zero (C : Ctx) (d : Nat) (x : Value) : Bool :=
  decide (d < C.r) && decide (x.bound < C.half) && (x.z == 0)

end Value

structure Holds (C : Ctx) (s d : Nat) (p : Poly4) (v : Value) : Prop where
  pos : 0 < s
  shape : Shape d p
  size : s * mass p ≤ v.bound
  eval : (v.z : ℝ) = (s : ℝ) * evalPoly4 p C.point

namespace Holds

variable {C : Ctx} {s t d e : Nat} {p q : Poly4} {v u : Value}

theorem nil (hs : 0 < s) : Holds C s d [] 0 :=
  ⟨hs, shape_nil, by change s * 0 ≤ 0; simp,
    by change ((0 : Int) : ℝ) = _; simp [evalPoly4]⟩

theorem add (hp : Holds C s d p v) (hq : Holds C s d q u) : Holds C s d (add p q) (v + u) := by
  refine ⟨hp.pos, hp.shape.add hq.shape, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left s (mass_add _ _)).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add hp.size hq.size
  · change ((v.z + u.z : Int) : ℝ) = _
    rw [Int.cast_add, hp.eval, hq.eval, evalPoly4_add, mul_add]

theorem neg (hp : Holds C s d p v) : Holds C s d (neg p) (-v) := by
  refine ⟨hp.pos, hp.shape.neg, ?_, ?_⟩
  · rw [mass_neg]
    exact hp.size
  · change ((-v.z : Int) : ℝ) = _
    rw [Int.cast_neg, hp.eval, evalPoly4_neg, mul_neg]

theorem sub (hp : Holds C s d p v) (hq : Holds C s d q u) : Holds C s d (sub p q) (v - u) :=
  hp.add hq.neg

theorem scale (hp : Holds C s d p v) (k : Int) :
    Holds C s d (scaleInt k p) (v.scale k) := by
  refine ⟨hp.pos, hp.shape.scale k, ?_, ?_⟩
  · rw [mass_scale, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hp.size
  · change ((k * v.z : Int) : ℝ) = _
    rw [Int.cast_mul, hp.eval, evalPoly4_scale, mul_left_comm]

theorem product (hp : Holds C s d p v) (hq : Holds C t e q u) :
    Holds C (s * t) (d + e) (mul p q) (v * u) := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, hp.shape.mul hq.shape, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left _ (mass_mul _ _)).trans
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul hp.size hq.size
  · change ((v.z * u.z : Int) : ℝ) = _
    rw [Int.cast_mul, hp.eval, hq.eval, evalPoly4_mul, Nat.cast_mul, mul_mul_mul_comm]

theorem mul (hp : Holds C s d p v) (hq : Holds C 1 e q u) :
    Holds C s (d + e) (mul p q) (v * u) := by
  simpa only [Nat.mul_one] using hp.product hq

theorem left (hp : Holds C 1 e p v) (hq : Holds C s d q u) :
    Holds C s (d + e) (Game7.Round5.mul p q) (v * u) := by
  simpa only [Nat.one_mul, Nat.add_comm e d] using hp.product hq

theorem divide (hp : Holds C 1 d p v) {k : Nat} (hk : 0 < k)
    (hd : ∀ x ∈ p, (k : Int) ∣ x.2) : Holds C k d (divExact p k) v := by
  refine ⟨hk, hp.shape.divExact k, (mass_div _ _ hd).trans ?_, ?_⟩
  · simpa only [one_mul] using hp.size
  · have h := evalPoly4_divExact p k (by omega) hd C.point
    simpa only [Int.cast_natCast, hp.eval, Nat.cast_one, one_mul] using h.symm

theorem code (hp : Holds C s d p v) : v.z = s * C.encode p := by
  apply Int.cast_injective (α := ℝ)
  rw [hp.eval, C.eval_point, Int.cast_mul, Int.cast_natCast]

theorem nonneg (hp : Holds C s d p v) (h : v.nonneg C d = true) :
    allNonneg p = true := by
  simp only [Value.nonneg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Ctx.nonneg_of_mask h.1.2 h.2 hp.pos h.1.1.1 hp.shape (hp.size.trans_lt h.1.1.2) hp.code

private theorem both_signs (h : allNonneg p = true) (hn : allNonneg (Game7.Round5.neg p) = true) :
    isZero p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨m, z⟩
    rw [Game7.Round5.neg] at hn
    change (decide (0 ≤ z) && allNonneg p) = true at h
    change (decide (0 ≤ -z) && allNonneg (Game7.Round5.neg p)) = true at hn
    change (z == 0 && isZero p) = true
    rw [Bool.and_eq_true_iff, decide_eq_true_eq] at h hn
    rw [Bool.and_eq_true_iff, beq_iff_eq]
    exact ⟨by omega, ih h.2 hn.2⟩

theorem zero (hp : Holds C s d p v) (h : v.zero C d = true) : isZero p = true := by
  simp only [Value.zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  apply both_signs
  · apply hp.nonneg
    simp [Value.nonneg, h.1.1, h.1.2, h.2]
  · apply hp.neg.nonneg
    change (Value.nonneg C d ⟨-v.z, v.bound⟩) = true
    simp [Value.nonneg, h.1.1, h.1.2, h.2]

theorem zero_of_all (hp : Holds C s d p v) (hz : ∀ x ∈ p, x.2 = 0) : v.z = 0 := by
  have h : C.encode p = 0 := by
    clear hp
    induction p with
    | nil => rfl
    | cons x p ih =>
      rw [List.forall_mem_cons] at hz
      rw [Ctx.encode, hz.1, ih hz.2, zero_mul, zero_add]
  rw [hp.code, h, mul_zero]

end Holds

def readLinear (C : Ctx) (c : Cell) (i : Fin 4) : Value :=
  let p := [(Mono.basis 0, c.v 0 i), (Mono.basis 1, c.v 1 i),
            (Mono.basis 2, c.v 2 i), (Mono.basis 3, c.v 3 i)]
  ⟨C.encode p, mass p⟩

theorem holds_linear (C : Ctx) (c : Cell) (i : Fin 4) :
    Holds C 1 1 (c.toPoly i) (readLinear C c i) := by
  unfold Cell.toPoly readLinear
  refine ⟨Nat.one_pos, shape_normalize ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [one_mul]
    exact mass_normalize _
  · rw [Nat.cast_one, one_mul, evalPoly4_normalize, C.eval_point]

end Game7.Round5.Packed

/-!
## Computing the exterior rows at one packed evaluation point

`FormsHolds` and `RowHolds` relate the packed values to every component of
the sparse forms and rows in the original verifier. They also record the
degrees used when rows of different degrees are combined.
-/

namespace Game7.Round5.Packed

local infixr:73 " •ᵥ " => Value.scale

structure VForms where
  half : Value
  N : Value
  a : Value
  b : Value
  c : Value
  d : Value
  r : Value
  y : Value
  y0 : Value
  e : Value
  P : Value
  R : Value
  cost : Value

def VForms.make (indep large : Bool) (half b c e : Value) : VForms :=
  let N := 2 •ᵥ half
  let a := N - b - c
  ⟨half, N, a, b, c, N - c, half - c, c - e, if large then 0 else half - a,
    e, if indep then a else b, if indep then b else a, CD_ext •ᵥ (N * N)⟩

def forms (C : Ctx) (cell : Cell) (indep large : Bool) : VForms :=
  let u := readLinear C cell 0
  let v := readLinear C cell 1
  let w := readLinear C cell 2
  let t := readLinear C cell 3
  let half := u + v + w + t
  if large then VForms.make indep large half u (v + w) w
  else VForms.make indep large half (u + v) (v + w + t) t

structure VRow where
  deg : Nat
  L : Value
  G : Value
  H : Value
  Z : Value

namespace VRow

def plus (u v : VRow) : VRow :=
  ⟨u.deg, u.L + v.L, u.G + v.G, u.H + v.H, u.Z + v.Z⟩

def times (u : VRow) (p : Value) (d : Nat) : VRow :=
  ⟨u.deg + d, u.L * p, u.G * p, u.H * p, u.Z * p⟩

def scale (u : VRow) (k : Int) : VRow :=
  ⟨u.deg, k •ᵥ u.L, k •ᵥ u.G, k •ᵥ u.H, k •ᵥ u.Z⟩

def shift (u : VRow) (f : Value) : VRow :=
  {u with L := u.L + f, Z := u.Z - 4 •ᵥ f}

def zeroEnd (u : VRow) : VRow := {u with Z := 0}

def thirdEnd (u : VRow) : VRow :=
  ⟨u.deg, 3 •ᵥ u.L + u.Z, 3 •ᵥ u.G, 3 •ᵥ u.H, 0⟩

end VRow

namespace VForms

/-- Homogenized χ, with the marked independent side selected by the low bit. -/
def chiPoly (indep : Bool) (x t : Value) : Value :=
  let q := if indep then t else x
  q * q

def density (f : VForms) : VRow :=
  ⟨2, D_ext •ᵥ (f.d * f.c) - 4 •ᵥ f.cost,
    D_ext •ᵥ (f.R * f.R), D_ext •ᵥ (f.a * f.b), (-D_ext) •ᵥ (f.c * f.c)⟩

def left (f : VForms) (indep : Bool) (q : Value) : VRow :=
  let m := f.half - q
  ⟨2, D_ext •ᵥ (m * q) - f.cost, D_ext •ᵥ (chiPoly indep m 0), 0,
    D_ext •ᵥ (q * q)⟩

def right (f : VForms) (indep : Bool) (q : Value) : VRow :=
  let n := f.a - (f.half - q)
  let e := f.c - q
  ⟨2, D_ext •ᵥ ((n + f.b) * e) - f.cost, D_ext •ᵥ (chiPoly indep n f.b),
    D_ext •ᵥ (n * f.b), D_ext •ᵥ (e * (e - 2 •ᵥ f.c))⟩

def other (f : VForms) (indep : Bool) : VRow :=
  ⟨3, f.b * (D_ext •ᵥ (f.r * f.c) - f.cost),
    D_ext •ᵥ (f.b * chiPoly indep 0 f.r), 0,
    D_ext •ᵥ (f.c * f.c * (f.b - 2 •ᵥ f.r))⟩

def initial (f : VForms) (indep : Bool) : VRow :=
  let u := f.right indep f.y0
  {u with L := u.L + D_ext •ᵥ ((f.half - f.y0) * (f.c - f.y0))}

def base (f : VForms) (indep : Bool) : Nat → VRow
  | 0 => f.density
  | 1 => f.left indep f.y
  | 2 => f.left indep f.c
  | 3 => ((f.left indep f.y).times f.e 1).plus ((f.right indep f.y).times f.y 1)
  | 4 => ((f.left indep f.y).times ((f.half - f.y0) * (f.c - f.y0)) 2).plus
      ((f.right indep f.y0).times ((f.half - f.y) * f.y) 2)
  | 5 => ((f.left indep f.c).times ((f.half - f.y) * f.e) 2).plus
      ((f.right indep f.y).times (f.r * f.c) 2)
  | 6 => ((f.left indep f.c).times ((f.half - f.y0) * (f.c - f.y0)) 2).plus
      ((f.right indep f.y0).times (f.r * f.c) 2)
  | 7 => ((f.left indep f.y).times (f.a * f.r * f.c) 3).plus
      ((f.other indep).times ((f.half - f.y) * f.y) 2)
  | 8 => ((f.left indep f.c).times (f.a * f.r * f.c) 3).plus
      ((f.other indep).times (f.r * f.c) 2)
  | _ => f.initial indep

def kappa (f : VForms) : Nat → Value
  | 0 => f.c
  | 1 | 2 => 0
  | 3 => f.e * f.y
  | 4 => (f.half - f.y) * f.y * (f.c - f.y0)
  | 5 => f.r * f.c * f.e
  | 6 => f.r * f.c * (f.c - f.y0)
  | 7 => (f.half - f.y) * f.y * (f.r * f.c)
  | 8 => f.r * f.c * (f.r * f.c)
  | _ => f.c - f.y0

def domain (f : VForms) : Value := f.N - 3 •ᵥ f.c

def row (f : VForms) (indep : Bool) (idx : Nat) : VRow :=
  let j := idx % 10
  let u := f.base indep j
  if idx < 10 then u
  else u.shift ((D_ext / 3) •ᵥ (f.kappa j * f.domain))

end VForms

structure FormsHolds (C : Ctx) (f : Forms) (v : VForms) : Prop where
  half : Holds C 1 1 f.half v.half
  N : Holds C 1 1 f.N v.N
  a : Holds C 1 1 f.a v.a
  b : Holds C 1 1 f.b v.b
  c : Holds C 1 1 f.c v.c
  d : Holds C 1 1 f.d v.d
  r : Holds C 1 1 f.r v.r
  y : Holds C 1 1 f.y v.y
  y0 : Holds C 1 1 f.y0 v.y0
  e : Holds C 1 1 f.e v.e
  P : Holds C 1 1 f.P v.P
  R : Holds C 1 1 f.R v.R
  cost : Holds C 1 2 f.cost v.cost

structure RowHolds (C : Ctx) (s : Nat) (u : PolyRow) (v : VRow) : Prop where
  deg : u.deg = v.deg
  L : Holds C s u.deg u.L v.L
  G : Holds C s u.deg u.G v.G
  H : Holds C s u.deg u.H v.H
  Z : Holds C s u.deg u.Z v.Z

variable {C : Ctx} {s d : Nat} {p : Poly4} {x : Value}

namespace RowHolds

variable {u w : PolyRow} {v z : VRow}

theorem plus (hu : RowHolds C s u v) (hw : RowHolds C s w z) (he : u.deg = w.deg) :
    RowHolds C s (u.plus w) (v.plus z) :=
  ⟨hu.deg, hu.L.add (he.symm ▸ hw.L), hu.G.add (he.symm ▸ hw.G),
    hu.H.add (he.symm ▸ hw.H), hu.Z.add (he.symm ▸ hw.Z)⟩

theorem times (hu : RowHolds C s u v) (hp : Holds C 1 d p x) :
    RowHolds C s (u.times p d) (v.times x d) :=
  ⟨congrArg (· + d) hu.deg, hu.L.mul hp, hu.G.mul hp, hu.H.mul hp, hu.Z.mul hp⟩

theorem scale (hu : RowHolds C s u v) (k : Int) : RowHolds C s (u.scale k) (v.scale k) :=
  ⟨hu.deg, hu.L.scale k, hu.G.scale k, hu.H.scale k, hu.Z.scale k⟩

theorem shift (hu : RowHolds C s u v) (hp : Holds C s u.deg p x) :
    RowHolds C s (u.shift p) (v.shift x) :=
  ⟨hu.deg, hu.L.add hp, hu.G, hu.H, hu.Z.sub (hp.scale 4)⟩

theorem zeroEnd (hu : RowHolds C s u v) : RowHolds C s u.zeroEnd v.zeroEnd :=
  ⟨hu.deg, hu.L, hu.G, hu.H, Holds.nil hu.Z.pos⟩

theorem thirdEnd (hu : RowHolds C s u v) : RowHolds C s u.thirdEnd v.thirdEnd :=
  ⟨hu.deg, (hu.L.scale 3).add hu.Z, hu.G.scale 3, hu.H.scale 3, Holds.nil hu.Z.pos⟩

/-- Retain the packed values and multiply their interpretation by the
common positive divisor of the unnormalized row. -/
theorem primitive (hu : RowHolds C 1 u v) : RowHolds C (primitiveScale u.coeffs) u.primitive v := by
  have hd (r : Poly4) (h : ∀ t ∈ r, t ∈ u.coeffs) :
      ∀ t ∈ r, (primitiveScale u.coeffs : Int) ∣ t.2 :=
    fun t ht => primitiveScale_dvd _ _ (h t ht)
  have hk := primitiveScale_pos u.coeffs
  exact ⟨hu.deg, hu.L.divide hk (hd _ (by intro t ht; simp [PolyRow.coeffs, ht])),
    hu.G.divide hk (hd _ (by intro t ht; simp [PolyRow.coeffs, ht])),
    hu.H.divide hk (hd _ (by intro t ht; simp [PolyRow.coeffs, ht])),
    hu.Z.divide hk (hd _ (by intro t ht; simp [PolyRow.coeffs, ht]))⟩

end RowHolds

namespace FormsHolds

variable {f : Forms} {v : VForms}

private theorem make (i l : Bool) {b c e : Poly4} {B D E : Value}
    (hh : Holds C 1 1 p x) (hb : Holds C 1 1 b B)
    (hc : Holds C 1 1 c D) (he : Holds C 1 1 e E) :
    FormsHolds C (Forms.make i l p b c e) (VForms.make i l x B D E) := by
  have hn := hh.scale 2
  have ha := (hn.sub hb).sub hc
  refine ⟨hh, hn, ha, hb, hc, hn.sub hc, hh.sub hc, hc.sub he, ?_, he, ?_, ?_,
    (hn.mul hn).scale CD_ext⟩
  · cases l
    · exact hh.sub ha
    · exact Holds.nil Nat.one_pos
  · cases i
    · exact hb
    · exact ha
  · cases i
    · exact ha
    · exact hb

theorem cell (C : Ctx) (c : Cell) (i l : Bool) :
    FormsHolds C (c.forms i l) (forms C c i l) := by
  have hu := holds_linear C c 0
  have hv := holds_linear C c 1
  have hw := holds_linear C c 2
  have ht := holds_linear C c 3
  have hh := ((hu.add hv).add hw).add ht
  cases l
  · exact make i false hh (hu.add hv) ((hv.add hw).add ht) ht
  · exact make i true hh hu (hv.add hw) hw

private theorem chi (i : Bool) {q : Poly4} {y : Value}
    (hp : Holds C 1 1 p x) (hq : Holds C 1 1 q y) :
    Holds C 1 2 (Forms.chiPoly i p q) (VForms.chiPoly i x y) := by
  cases i
  · exact hp.mul hp
  · exact hq.mul hq

private theorem density (h : FormsHolds C f v) : RowHolds C 1 f.density v.density :=
  ⟨rfl, ((h.d.mul h.c).scale D_ext).sub (h.cost.scale 4),
    (h.R.mul h.R).scale D_ext, (h.a.mul h.b).scale D_ext, (h.c.mul h.c).scale (-D_ext)⟩

private theorem left (h : FormsHolds C f v) (i : Bool) (hp : Holds C 1 1 p x) :
    RowHolds C 1 (f.left i p) (v.left i x) := by
  have hm := h.half.sub hp
  exact ⟨rfl, ((hm.mul hp).scale D_ext).sub h.cost,
    (chi i hm (.nil Nat.one_pos)).scale D_ext, .nil Nat.one_pos, (hp.mul hp).scale D_ext⟩

private theorem right (h : FormsHolds C f v) (i : Bool) (hp : Holds C 1 1 p x) :
    RowHolds C 1 (f.right i p) (v.right i x) := by
  have hn := h.a.sub (h.half.sub hp)
  have he := h.c.sub hp
  exact ⟨rfl, (((hn.add h.b).mul he).scale D_ext).sub h.cost,
    (chi i hn h.b).scale D_ext, (hn.mul h.b).scale D_ext,
    (he.mul (he.sub (h.c.scale 2))).scale D_ext⟩

private theorem other (h : FormsHolds C f v) (i : Bool) :
    RowHolds C 1 (f.other i) (v.other i) :=
  ⟨rfl, h.b.mul (((h.r.mul h.c).scale D_ext).sub h.cost),
    (h.b.mul (chi i (.nil Nat.one_pos) h.r)).scale D_ext, .nil Nat.one_pos,
    ((h.c.mul h.c).mul (h.b.sub (h.r.scale 2))).scale D_ext⟩

private theorem initial (h : FormsHolds C f v) (i : Bool) :
    RowHolds C 1 (f.initial i) (v.initial i) := by
  have hu := h.right i h.y0
  exact ⟨hu.deg, hu.L.add (((h.half.sub h.y0).mul (h.c.sub h.y0)).scale D_ext),
    hu.G, hu.H, hu.Z⟩

private theorem base (h : FormsHolds C f v) (i : Bool) (j : Nat) (hj : j < 10) :
    RowHolds C 1 (f.base i j) (v.base i j) := by
  have hm := h.half.sub h.y
  have hm₀ := h.half.sub h.y0
  have he₀ := h.c.sub h.y0
  have hr := h.r.mul h.c
  interval_cases j
  · exact h.density
  · exact h.left i h.y
  · exact h.left i h.c
  · exact ((h.left i h.y).times h.e).plus ((h.right i h.y).times h.y) rfl
  · exact ((h.left i h.y).times (hm₀.mul he₀)).plus ((h.right i h.y0).times (hm.mul h.y)) rfl
  · exact ((h.left i h.c).times (hm.mul h.e)).plus ((h.right i h.y).times hr) rfl
  · exact ((h.left i h.c).times (hm₀.mul he₀)).plus ((h.right i h.y0).times hr) rfl
  · exact ((h.left i h.y).times ((h.a.mul h.r).mul h.c)).plus ((h.other i).times (hm.mul h.y)) rfl
  · exact ((h.left i h.c).times ((h.a.mul h.r).mul h.c)).plus ((h.other i).times hr) rfl
  · exact h.initial i

theorem domain (h : FormsHolds C f v) : Holds C 1 1 f.domain v.domain :=
  h.N.sub (h.c.scale 3)

private theorem correction (h : FormsHolds C f v) (i : Bool) (j : Nat) (hj : j < 10) :
    Holds C 1 (f.base i j).deg (mul (f.kappa j) f.domain) (v.kappa j * v.domain) := by
  have he₀ := h.c.sub h.y0
  have hm := (h.half.sub h.y).mul h.y
  have hr := h.r.mul h.c
  have hz : Holds C 1 1 [] 0 := .nil Nat.one_pos
  interval_cases j
  · exact h.c.mul h.domain
  · exact hz.mul h.domain
  · exact hz.mul h.domain
  · exact (h.e.mul h.y).mul h.domain
  · exact (hm.mul he₀).mul h.domain
  · exact (hr.mul h.e).mul h.domain
  · exact (hr.mul he₀).mul h.domain
  · exact (hm.mul hr).mul h.domain
  · exact (hr.mul hr).mul h.domain
  · exact he₀.mul h.domain

theorem row (h : FormsHolds C f v) (i : Bool) (idx : Nat) :
    RowHolds C 1 (f.row i idx) (v.row i idx) := by
  have hj := Nat.mod_lt idx (show 0 < 10 by decide)
  have hb := h.base i _ hj
  simp only [Forms.row, VForms.row]
  split
  · exact hb
  · exact hb.shift ((h.correction i _ hj).scale _)

end FormsHolds

def VRow.raiseBy (N : Value) : Nat → VRow → VRow
  | 0, u => u
  | k + 1, u => VRow.raiseBy N k (u.times N 1)

def mix (N : Value) (u v : VRow) (code : Int) : VRow :=
  let a := VRow.raiseBy N (v.deg - u.deg) u
  let b := VRow.raiseBy N (u.deg - v.deg) v
  (a.scale (weights code).1).plus (b.scale (weights code).2)

namespace RowHolds

variable {u w : PolyRow} {v z : VRow}

private theorem raised (hu : RowHolds C 1 u v) (hn : Holds C 1 1 p x) (k : Nat) :
    RowHolds C 1 (PolyRow.raiseBy p k u) (VRow.raiseBy x k v) := by
  induction k generalizing u v with
  | zero => exact hu
  | succ k ih => exact ih (hu.times hn)

private theorem raised_deg (p : Poly4) (k : Nat) (u : PolyRow) :
    (PolyRow.raiseBy p k u).deg = u.deg + k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [PolyRow.raiseBy, ih]
    change u.deg + 1 + k = _
    omega

theorem mixed (hu : RowHolds C 1 u v) (hw : RowHolds C 1 w z) (hn : Holds C 1 1 p x)
    (code : Int) : RowHolds C 1 (mixRows p u w code) (mix x v z code) := by
  simp only [mixRows, mix, ← hu.deg, ← hw.deg]
  apply RowHolds.plus ((hu.raised hn _).scale _) ((hw.raised hn _).scale _)
  simp only [PolyRow.scale, raised_deg]
  omega

theorem gcd_pos (hu : RowHolds C 1 u v)
    (h : (v.L.z != 0 || v.G.z != 0 || v.H.z != 0 || v.Z.z != 0) = true) :
    0 < polyGcd u.coeffs := by
  by_contra! hz
  have hzero : ∀ a ∈ u.coeffs, a.2 = 0 := by
    intro a ha
    have hd := polyGcd_dvd _ a ha
    rw [show polyGcd u.coeffs = 0 by omega, zero_dvd_iff] at hd
    omega
  simp only [PolyRow.coeffs, List.forall_mem_append] at hzero
  simp [hu.L.zero_of_all hzero.1.1.1, hu.G.zero_of_all hzero.1.1.2,
    hu.H.zero_of_all hzero.1.2, hu.Z.zero_of_all hzero.2] at h

end RowHolds

end Game7.Round5.Packed

/-!
## Packed checks for ordinary leaves

The accelerated test has a one-way correctness theorem. It can only certify
an ordinary leaf if the original sparse checker accepts that same rule in
that same cell. It retains the original admissibility and strictness tests.
-/

namespace Game7.Round5.Packed

local infixr:73 " •ᵥ " => Value.scale

structure Ellipse where
  A : Value
  B : Value
  E : Value
  M : Value
  K : Value

namespace Ellipse

def one (f : VForms) : Ellipse :=
  let pr := f.P * f.R
  let A := 4 •ᵥ (f.R * f.R)
  ⟨A, 2 •ᵥ pr, f.P * (f.P + f.R), 4 •ᵥ pr, A * pr⟩

def half (f : VForms) : Ellipse :=
  let pr := f.P * f.R
  let rr := f.R * f.R
  let A := 36 •ᵥ rr
  ⟨A, 12 •ᵥ pr, 4 •ᵥ (f.P * f.P) + 8 •ᵥ pr, 24 •ᵥ pr - rr, 8 •ᵥ (A * pr)⟩

def test (q : Ellipse) (C : Ctx) (tangent : Bool) (d : Nat) (G H t : Value) : Bool :=
  let line := q.E * G - q.M * H
  if tangent then (-line).nonneg C (d + 2)
  else
    let md := q.E * (q.B - q.M) * G - (q.A * q.E - q.B * q.M) * H
    let prod := q.K * t
    (2 •ᵥ prod - md).nonneg C (d + 4) &&
      (4 •ᵥ ((prod - md) * t) - line * line).nonneg C (d + 4 + d)

end Ellipse

structure EllipseHolds (C : Ctx) (q : EllipsePoly) (v : Ellipse) : Prop where
  A : Holds C 1 2 q.A v.A
  B : Holds C 1 2 q.B v.B
  E : Holds C 1 2 q.E v.E
  M : Holds C 1 2 q.M v.M
  K : Holds C 1 4 q.K v.K

variable {C : Ctx} {s d : Nat} {f : Forms} {b : VForms} {u : PolyRow} {v : VRow}

theorem FormsHolds.one (h : FormsHolds C f b) : EllipseHolds C (.one f) (.one b) := by
  have pr := h.P.mul h.R
  have a := (h.R.mul h.R).scale 4
  exact ⟨a, pr.scale 2, h.P.mul (h.P.add h.R), pr.scale 4, a.mul pr⟩

theorem FormsHolds.halfEllipse (h : FormsHolds C f b) :
    EllipseHolds C (.half f) (.half b) := by
  have pr := h.P.mul h.R
  have rr := h.R.mul h.R
  have a := rr.scale 36
  exact ⟨a, pr.scale 12, ((h.P.mul h.P).scale 4).add (pr.scale 8),
    (pr.scale 24).sub rr, (a.mul pr).scale 8⟩

theorem EllipseHolds.check {q : EllipsePoly} {w : Ellipse} (h : EllipseHolds C q w)
    {G H t : Poly4} {x y z : Value} (hg : Holds C s d G x) (hh : Holds C s d H y)
    (ht : Holds C s d t z) {tangent : Bool} (hok : w.test C tangent d x y z = true) :
    q.check tangent G H t = true := by
  have line := (h.E.left hg).sub (h.M.left hh)
  cases tangent with
  | true => exact line.neg.nonneg hok
  | false =>
    have md := ((h.E.mul (h.B.sub h.M)).left hg).sub
      (((h.A.mul h.E).sub (h.B.mul h.M)).left hh)
    have prod := h.K.left ht
    have sq := line.product line
    rw [show d + 2 + (d + 2) = d + 4 + d by omega] at sq
    have h1 := (prod.scale 2).sub md
    have h2 := (((prod.sub md).product ht).scale 4).sub sq
    simp only [Ellipse.test, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    exact Bool.and_eq_true_iff.mpr ⟨h1.nonneg hok.1, h2.nonneg hok.2⟩

def VRow.corner (v : VRow) : Value := -v.L - v.H

def support (C : Ctx) (f : VForms) (method : Method) (v : VRow) : Bool :=
  let t := v.corner
  v.G.nonneg C v.deg && v.H.nonneg C v.deg && t.nonneg C v.deg &&
    match method with
    | .box => (4 •ᵥ t - v.G).nonneg C v.deg
    | .tangentOne => (Ellipse.one f).test C true v.deg v.G v.H t
    | .ellipseOne => (Ellipse.one f).test C false v.deg v.G v.H t
    | .tangentHalf => (Ellipse.half f).test C true v.deg v.G v.H t
    | .ellipseHalf => (Ellipse.half f).test C false v.deg v.G v.H t

theorem RowHolds.support_ok (hu : RowHolds C s u v) (hf : FormsHolds C f b)
    {method : Method} (h : support C b method v = true) : supportPoly f method u = true := by
  have ht : Holds C s u.deg u.corner v.corner := hu.L.neg.sub hu.H
  simp only [support, ← hu.deg, Bool.and_eq_true] at h
  simp only [supportPoly, Bool.and_eq_true]
  refine ⟨⟨⟨hu.G.nonneg h.1.1.1, hu.H.nonneg h.1.1.2⟩, ht.nonneg h.1.2⟩, ?_⟩
  cases method with
  | box => exact ((ht.scale 4).sub hu.G).nonneg h.2
  | tangentOne => exact hf.one.check hu.G hu.H ht (tangent := true) h.2
  | ellipseOne => exact hf.one.check hu.G hu.H ht (tangent := false) h.2
  | tangentHalf => exact hf.halfEllipse.check hu.G hu.H ht (tangent := true) h.2
  | ellipseHalf => exact hf.halfEllipse.check hu.G hu.H ht (tangent := false) h.2

def endpoints (C : Ctx) (f : VForms) (method : Method) (raw : Bool) (v : VRow) : Bool :=
  (v.L.z != 0 || v.G.z != 0 || v.H.z != 0 || v.Z.z != 0) &&
    support C f method v && (v.Z.zero C v.deg || (raw && support C f method v.thirdEnd))

theorem RowHolds.endpoints_ok (hu : RowHolds C 1 u v) (hf : FormsHolds C f b)
    {method : Method} {raw : Bool} (h : endpoints C b method raw v = true) :
    checkEndpoints f method raw u = true := by
  simp only [endpoints, Bool.and_eq_true, Bool.or_eq_true] at h
  simp only [checkEndpoints, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨hu.gcd_pos (by simpa only [Bool.or_eq_true] using h.1.1),
    hu.primitive.support_ok hf h.1.2⟩, ?_⟩
  rcases h.2 with hz | ⟨hr, ht⟩
  · exact .inl (hu.primitive.Z.zero (by rw [hu.primitive.deg]; exact hz))
  · exact .inr ⟨hr, hu.primitive.thirdEnd.support_ok hf ht⟩

structure VCheckedRow where
  ok : Bool
  row : VRow

def pair (C : Ctx) (indep large : Bool) (c : Cell) (p : Pair) : VCheckedRow :=
  let f := c.forms indep large
  let get := fun r : Row => (forms C c indep large).row indep r.index
  let valid := rowOK large f
  match p with
  | .raw j => ⟨valid j, (get j).scale (3 * D_ext)⟩
  | .atZero j =>
    let v := get j
    ⟨valid j && (-v.Z).nonneg C v.deg, v.zeroEnd.scale (3 * D_ext)⟩
  | .atThird i =>
    let u := get i
    ⟨valid i && u.Z.nonneg C u.deg, u.thirdEnd.scale D_ext⟩
  | .eliminate i j =>
    let u := get i
    let v := get j
    let lo := u.Z
    let hi := -v.Z
    let result := (u.times hi v.deg).plus (v.times lo u.deg)
    let strict := strictPair f i j (f.row indep i.index) (f.row indep j.index)
    ⟨valid i && valid j && lo.nonneg C u.deg && hi.nonneg C v.deg &&
      strict && result.Z.zero C result.deg, result.scale 3⟩

theorem pair_ok {i l : Bool} {c : Cell} {p : Pair} (h : (pair C i l c p).ok = true) :
    (pairPoly i l c p).ok = true ∧ RowHolds C 1 (pairPoly i l c p).row (pair C i l c p).row := by
  have get := (FormsHolds.cell C c i l).row i
  cases p with
  | raw j => exact ⟨h, (get j.index).scale _⟩
  | atZero j =>
    have hv := get j.index
    simp only [pair, pairPoly, Bool.and_eq_true, ← hv.deg] at h ⊢
    exact ⟨⟨h.1, hv.Z.neg.nonneg h.2⟩, hv.zeroEnd.scale _⟩
  | atThird j =>
    have hu := get j.index
    simp only [pair, pairPoly, Bool.and_eq_true, ← hu.deg] at h ⊢
    exact ⟨⟨h.1, hu.Z.nonneg h.2⟩, hu.thirdEnd.scale _⟩
  | eliminate a b =>
    have hu := get a.index
    have hv := get b.index
    have hr := (hu.times hv.Z.neg).plus (hv.times hu.Z) (Nat.add_comm _ _)
    simp only [pair, pairPoly, Bool.and_eq_true, ← hu.deg, ← hv.deg] at h ⊢
    obtain ⟨⟨⟨⟨hab, hlo⟩, hhi⟩, hstrict⟩, hz⟩ := h
    exact ⟨⟨⟨⟨⟨hab, hu.Z.nonneg hlo⟩, hv.Z.neg.nonneg hhi⟩, hstrict⟩,
      hr.Z.zero (by rw [hr.deg]; exact hz)⟩, hr.scale 3⟩

def ordinary (C : Ctx) (i l : Bool) (c : Cell) (r : Rule) : Bool :=
  let f := forms C c i l
  match r with
  | .single method p =>
    let a := pair C i l c p
    a.ok && endpoints C f method p.isRaw a.row
  | .mix method p q code =>
    let a := pair C i l c p
    let b := pair C i l c q
    a.ok && b.ok && endpoints C f method (p.isRaw || q.isRaw) (mix f.N a.row b.row code)

/-- Transfer each successful packed leaf to the exact sparse Boolean
consumed by `checkTree`. No information about the particular forest is used. -/
theorem ordinary_ok {i l : Bool} {c : Cell} {r : Rule} (h : ordinary C i l c r = true) :
    checkOrdinary i l c r = true := by
  have hf := FormsHolds.cell C c i l
  cases r with
  | single method p =>
    simp only [ordinary, checkOrdinary, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hu⟩ := pair_ok h.1
    exact ⟨ha, hu.endpoints_ok hf h.2⟩
  | mix method p q code =>
    simp only [ordinary, checkOrdinary, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hu⟩ := pair_ok h.1.1
    obtain ⟨hb, hv⟩ := pair_ok h.1.2
    exact ⟨⟨ha, hb⟩, (hu.mixed hv hf.N code).endpoints_ok hf h.2⟩

/-- Choose the digit layout per terminal. The tests themselves verify both
degree and magnitude bounds. An undersized layout cannot certify a sign. -/
def layout (i l : Bool) (c : Cell) (r : Rule) : Ctx :=
  let d := fun p => (pairPoly i l c p).row.deg
  let degree := fun (method : Method) (m : Nat) =>
    match method with
    | .box => m
    | .tangentOne | .tangentHalf => m + 2
    | .ellipseOne | .ellipseHalf => 2 * m + 4
  let top := match r with
    | .single method p => degree method (d p)
    | .mix method p q _ => degree method (max (d p) (d q))
  -- Reserve space for the exterior-cost factors, then allow growth per
  -- degree from the cell scale and the sums of the linear forms.
  ⟨top + 1, 256 + (c.scale.log2 + 11) * top⟩

/-- Keep the tree visible during proof search. Each terminal is a separate
kernel reduction, so its temporary arithmetic can be released immediately. -/
structure Verified (i l : Bool) (c : Cell) {n : Nat} (t : Tree true n) : Prop where
  ok : checkTree i l c t = true

namespace Verified
variable {i l : Bool} {c : Cell}

theorem terminal {r : Rule} (h : ordinary (layout i l c r) i l c r = true) :
    Verified i l c (.terminal r) := ⟨ordinary_ok (C := layout i l c r) h⟩

theorem contact {a : true = true} (h : checkContact c l = true) :
    Verified i l c (.contact a) := ⟨h⟩

theorem split {n m : Nat} {e : Edge} {left : Tree true n} {right : Tree true m}
    (hl : Verified i l (c.divide e).1 left)
    (hr : Verified i l (c.divide e).2 right) :
    Verified i l c (.split e left right) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨hl.ok, hr.ok⟩⟩

end Verified
end Game7.Round5.Packed

/-!
## The four roots

The low bit is `indep` and the high bit is `large`. Each split passes the
actual two children of `Cell.divide` to its subproofs. The terminal tactic
runs separately for each of the 467 ordinary and four contact occurrences.
-/

namespace Game7.FinalClosure
open Game7.Round5 Game7.Round5.Packed

section

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- Small regime, second side independent, 120 leaves. -/
theorem root0_ok : checkTree false false rootCell reduced.root0 = true := by
  apply Verified.ok
  repeat' first
    | apply Verified.split
    | apply Verified.terminal; decide +kernel

/-- Small regime, first side independent, 136 leaves. -/
theorem root1_ok : checkTree true false rootCell reduced.root1 = true := by
  apply Verified.ok
  repeat' first
    | apply Verified.split
    | apply Verified.terminal; decide +kernel

/-- Large regime, second side independent, 114 leaves. -/
theorem root2_ok : checkTree false true rootCell reduced.root2 = true := by
  apply Verified.ok
  repeat' first
    | apply Verified.split
    | apply Verified.terminal; decide +kernel
    | apply Verified.contact; decide +kernel

/-- Large regime, first side independent, 101 leaves. -/
theorem root3_ok : checkTree true true rootCell reduced.root3 = true := by
  apply Verified.ok
  repeat' first
    | apply Verified.split
    | apply Verified.terminal; decide +kernel
    | apply Verified.contact; decide +kernel

end

/-- The split on the two Boolean fields visits the roots in order 0, 2, 1, 3. -/
theorem scalar_state_impossible (s : ScalarState) : False := by
  cases hi : s.indep <;> cases hl : s.large
  · exact forest_sound reduced.root0 root0_ok s hi hl
  · exact forest_sound reduced.root2 root2_ok s hi hl
  · exact forest_sound reduced.root1 root1_ok s hi hl
  · exact forest_sound reduced.root3 root3_ok s hi hl

end Game7.FinalClosure
