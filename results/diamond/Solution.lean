import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Lattice.Nat

namespace Arxiv.«2606.06831»
open SimpleGraph
variable {V : Type*}
def IsDColoring (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  (∀ u v w (huv : G.Adj u v) (huw : G.Adj u w), v ≠ w →
    c ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ≠ c ⟨s(u, w), G.mem_edgeSet.mpr huw⟩) ∧
  ∀ a b x y (hax : G.Adj a x) (hay : G.Adj a y) (hbx : G.Adj b x) (hby : G.Adj b y),
    G.Adj a b → x ≠ y →
    c ⟨s(a, x), G.mem_edgeSet.mpr hax⟩ ≠ c ⟨s(b, y), G.mem_edgeSet.mpr hby⟩ ∧
    c ⟨s(a, y), G.mem_edgeSet.mpr hay⟩ ≠ c ⟨s(b, x), G.mem_edgeSet.mpr hbx⟩

noncomputable def dChromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : G.edgeSet → Fin k, IsDColoring G c}

namespace Diamond
variable {G : SimpleGraph V}
noncomputable section
open scoped Classical

/-- A choice of a distinct non-neighbour at every vertex with two specified mutual pairs. -/
structure Partners (G : SimpleGraph V) where
  a : V
  b : V
  c : V
  d : V
  f : V → V
  fa : f a = b
  fb : f b = a
  fc : f c = d
  fd : f d = c
  ca : c ≠ a
  cb : c ≠ b
  apart : ∀ x, x ≠ f x
  miss : ∀ x, ¬ G.Adj x (f x)

theorem partners_exist (hne : Nonempty V) (hadj : ∀ v, ∃ w, G.Adj v w)
    (hmiss : ∀ v, ∃ w, v ≠ w ∧ ¬G.Adj v w) : Nonempty (Partners G) := by
  choose g hg hng using hmiss
  obtain ⟨a⟩ := hne
  let b := g a
  have hab : a ≠ b := hg a
  have hm : ¬G.Adj a b := hng a
  have hex : ∃ i j k l : V, i ≠ j ∧ k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
      ¬ G.Adj i j ∧ ¬ G.Adj k l := by
    obtain ⟨x, hx⟩ := hadj a
    obtain ⟨y, hy⟩ := hadj b
    have hxa := hx.ne
    have hyb := hy.ne
    have hxb : x ≠ b := by grind
    have hya : y ≠ a := fun e => hm (e ▸ hy.symm)
    have hgx := hg x
    have hgy := hg y
    have hnx := hng x
    have hny := hng y
    by_cases h1 : g x ≠ b
    · exact ⟨a,b,x,g x,hab,hgx,hxa.symm,hxb,fun e => hnx (e.symm ▸ hx.symm),h1,hm,hnx⟩
    by_cases h2 : g y ≠ a
    · exact ⟨a,b,y,g y,hab,hgy,hya,hyb.symm,h2,fun e => hny (e.symm ▸ hy.symm),hm,hny⟩
    have h1' : g x = b := by grind
    have h2' : g y = a := by grind
    rw [h1'] at hnx
    rw [h2'] at hny
    exact ⟨x,b,y,a,hxb,hya,fun e => hnx (e ▸ hy.symm),hyb.symm,hxa,hab,hnx,hny⟩
  obtain ⟨i,j,k,l,hij,hkl,hki,hkj,hli,hlj,hnij,hnkl⟩ := hex
  let f := fun x => if x = i then j else if x = j then i else if x = k then l else
    if x = l then k else g x
  refine ⟨⟨i,j,k,l,f,by simp [f],by simp [f,hij.symm],by simp [f,hki,hkj],
    by simp [f,hli,hlj,hkl.symm],hki,hkj,?_,?_⟩⟩
  · intro x
    have := hg x
    unfold f
    split_ifs <;> grind
  · intro x
    have := hng x
    have hnij' : ¬G.Adj j i := fun h => hnij h.symm
    have hnkl' : ¬G.Adj l k := fun h => hnkl h.symm
    unfold f
    split_ifs <;> grind

namespace Partners
variable (P : Partners G)

/-- The other mutual pairs supply the edges that can share an unordered pair label. -/
def Active (x : V) : Prop := x ≠ P.a ∧ x ≠ P.b ∧ P.f (P.f x) = x

lemma active_partner {x : V} (h : P.Active x) : P.Active (P.f x) := by
  unfold Active at *
  have := P.fa
  have := P.fb
  grind

/-- A different unused unordered pair for each vertex. -/
def hole (x : V) : Sym2 V :=
  if x = P.a then s(P.a,P.b) else if x = P.b then s(P.c,P.d)
  else if P.Active x then s(P.a,x) else s(x,P.f x)

lemma ab : P.a ≠ P.b := P.fa ▸ P.apart P.a
lemma cd : P.c ≠ P.d := P.fc ▸ P.apart P.c
lemma da : P.d ≠ P.a := by
  have := P.fd
  have := P.fa
  have := P.cb
  grind
lemma db : P.d ≠ P.b := by
  have := P.fd
  have := P.fb
  have := P.ca
  grind

lemma hole_distinct (x : V) : ¬(P.hole x).IsDiag := by
  have := P.ab
  have := P.cd
  have := P.apart x
  unfold hole
  split_ifs <;> rw [Sym2.mk_isDiag_iff] <;> grind

theorem hole_injective : Function.Injective P.hole := by
  intro x y
  have := P.fa
  have := P.fb
  have := P.fc
  have := P.fd
  have := P.ca
  have := P.cb
  have := P.da
  have := P.db
  unfold hole Active
  split_ifs <;> rw [Sym2.eq_iff] <;> grind

/-- Reroute labels on edges from a to active vertices onto their partners at b. -/
def paint (x y : V) : Sym2 V :=
  if x = P.a ∧ P.Active y then s(P.b,P.f y) else
  if y = P.a ∧ P.Active x then s(P.b,P.f x) else s(x,y)

lemma paint_symm (x y : V) : P.paint x y = P.paint y x := by
  unfold paint
  split_ifs <;> rw [Sym2.eq_iff] <;> grind

def ink : Sym2 V → Sym2 V := Sym2.lift ⟨P.paint, P.paint_symm⟩

lemma special_free {y : V} (hy : P.Active y) (z : V) :
    s(P.b,P.f y) ≠ P.hole z := by
  have hy' := P.active_partner hy
  have := P.ab
  have := P.cb
  have := P.db
  unfold hole
  split_ifs <;> rw [Ne, Sym2.eq_iff] <;> grind [Active]

lemma regular_free {x y : V} (h : G.Adj x y)
    (h₁ : ¬(x = P.a ∧ P.Active y)) (h₂ : ¬(y = P.a ∧ P.Active x)) (z : V) :
    s(x,y) ≠ P.hole z := by
  have ha := P.miss P.a
  have hc := P.miss P.c
  rw [P.fa] at ha
  rw [P.fc] at hc
  have := P.miss z
  have := h.symm
  unfold hole
  split_ifs <;> rw [Ne, Sym2.eq_iff] <;> grind

lemma paint_good {x y : V} (h : G.Adj x y) :
    ¬(P.paint x y).IsDiag ∧ ∀ z, P.paint x y ≠ P.hole z := by
  unfold paint
  split
  · rename_i hy
    exact ⟨mt Sym2.mk_isDiag_iff.mp (P.active_partner hy.2).2.1.symm, P.special_free hy.2⟩
  · rename_i h₁
    split
    · rename_i hx
      exact ⟨mt Sym2.mk_isDiag_iff.mp (P.active_partner hx.2).2.1.symm, P.special_free hx.2⟩
    · rename_i h₂
      exact ⟨mt Sym2.mk_isDiag_iff.mp h.ne, P.regular_free h h₁ h₂⟩

lemma paint_ne {x y u v : V} (hxu : x = u ∨ G.Adj x u)
    (hxv : G.Adj x v) (hyu : G.Adj y u) (hyv : y ≠ v) :
    P.paint x y ≠ P.paint u v := by
  have hmiss := P.miss P.a
  rw [P.fa] at hmiss
  have := P.apart u
  have := P.apart x
  have := P.miss x
  have := P.miss y
  have := P.miss u
  have := P.miss v
  have := hxv.ne
  have := hxv.symm
  have := hyu.symm
  have : x = u ∨ G.Adj u x := hxu.imp_right (fun h => h.symm)
  unfold paint Active
  split_ifs <;> rw [Ne, Sym2.eq_iff] <;> grind

variable [Fintype V]

def palette : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset \ Finset.univ.image P.hole

lemma palette_card : P.palette.card = (Fintype.card V).choose 2 - Fintype.card V := by
  have sub : Finset.univ.image P.hole ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    rw [mem_edgeFinset, edgeSet_top]
    exact P.hole_distinct x
  rw [palette, Finset.card_sdiff_of_subset sub, card_edgeFinset_top_eq_card_choose_two,
    Finset.card_image_of_injective _ P.hole_injective, Finset.card_univ]

lemma ink_mem (e : Sym2 V) (he : e ∈ G.edgeSet) : P.ink e ∈ P.palette := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := P.paint_good (G.mem_edgeSet.mp he)
    apply Finset.mem_sdiff.mpr
    constructor
    · rw [mem_edgeFinset, edgeSet_top]
      exact h.1
    · intro hm
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hm
      exact h.2 z hz.symm

def color (e : G.edgeSet) : Fin (Fintype.card P.palette) :=
  Fintype.equivFin P.palette ⟨P.ink e.val, P.ink_mem e.val e.prop⟩

lemma color_ne {x y u v : V} (hxy : G.Adj x y) (huv : G.Adj u v)
    (hxu : x = u ∨ G.Adj x u) (hxv : G.Adj x v) (hyu : G.Adj y u) (hyv : y ≠ v) :
    P.color ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩ ≠ P.color ⟨s(u,v),G.mem_edgeSet.mpr huv⟩ := by
  intro h
  exact P.paint_ne hxu hxv hyu hyv
    (congrArg Subtype.val ((Fintype.equivFin P.palette).injective h))

theorem isDColoring : IsDColoring G P.color := by
  constructor
  · intro u v w huv huw hvw
    exact P.color_ne huv huw (.inl rfl) huw huv.symm hvw
  · intro a b x y hax hay hbx hby hab hxy
    exact ⟨P.color_ne hax hby (.inr hab) hay hbx.symm hxy,
      P.color_ne hay hbx (.inr hab) hax hby.symm hxy.symm⟩

end Partners
end
end Diamond

/-- For a connected graph whose order is two more than its maximum degree, the
conjectured bound can be reduced by one. -/
theorem d_chromatic_index_le_order_add_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : Fintype.card V = G.maxDegree + 2) :
    dChromaticIndex G ≤ (G.maxDegree + 1).choose 2 - 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmiss : ∀ v, ∃ w, v ≠ w ∧ ¬ G.Adj v w := by
    intro v
    have hv : ¬ G.IsUniversal v := (G.degree_lt_card_sub_one v).mp (by
      have := G.degree_le_maxDegree v
      omega)
    by_contra! h
    exact hv fun {w} hw => h w hw
  obtain ⟨P⟩ := Diamond.partners_exist hc.nonempty hc.preconnected.exists_adj_of_nontrivial hmiss
  have key : dChromaticIndex G ≤ Fintype.card P.palette :=
    Nat.sInf_le ⟨P.color, P.isDColoring⟩
  rw [Fintype.card_coe, P.palette_card, hn, Nat.choose_succ_succ (G.maxDegree + 1) 1,
    Nat.choose_one_right] at key
  change dChromaticIndex G ≤ G.maxDegree + 1 + (G.maxDegree + 1).choose 2 - (G.maxDegree + 2) at key
  omega


namespace Sharp
variable {G : SimpleGraph V} {k : ℕ} {C : G.edgeSet → Fin k}
variable {x y z w : V}

def hue (C : G.edgeSet → Fin k) (h : G.Adj x y) : Fin k :=
  C ⟨s(x,y),G.mem_edgeSet.mpr h⟩

lemma swap (h : G.Adj x y) : hue C h = hue C h.symm := by
  unfold hue
  exact congrArg C (Subtype.ext Sym2.eq_swap)

lemma shared (hC : IsDColoring G C) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hne : y ≠ z) : hue C hxy ≠ hue C hxz := hC.1 x y z hxy hxz hne

lemma rainbow (hC : IsDColoring G C) (hxy : G.Adj x y) (hzw : G.Adj z w)
    (hxz : G.Adj x z) (hxw : G.Adj x w) (hyz : G.Adj y z)
    (hyw : y ≠ w) : hue C hxy ≠ hue C hzw :=
  (hC.2 x z y w hxy hxw hyz.symm hzw hxz hyw).1

variable {W : Type*} {f : W ↪ V} {gap : Sym2 W}

lemma distinct (hC : IsDColoring G C)
    (hG : ∀ i j, i ≠ j → s(i,j) ≠ gap → G.Adj (f i) (f j))
    {i j p q : W} (hij : G.Adj (f i) (f j)) (hpq : G.Adj (f p) (f q))
    (eq : hue C hij = hue C hpq) : s(i,j) = s(p,q) := by
  have hn := f.injective.ne_iff.mp hij.ne
  have hm := f.injective.ne_iff.mp hpq.ne
  by_cases hip : i = p
  · subst p
    exact congrArg (fun t => s(i,t)) (Classical.byContradiction fun h => shared hC hij hpq (f.injective.ne h) eq)
  by_cases hiq : i = q
  · subst q
    rw [swap hpq] at eq
    have hjp : j = p := Classical.byContradiction fun h => shared hC hij hpq.symm (f.injective.ne h) eq
    rw [hjp, Sym2.eq_swap]
  by_cases hjp : j = p
  · subst p
    rw [swap hij] at eq
    exact (shared hC hij.symm hpq (f.injective.ne hiq) eq).elim
  by_cases hjq : j = q
  · subst q
    rw [swap hij, swap hpq] at eq
    exact (shared hC hij.symm hpq.symm (f.injective.ne hip) eq).elim
  exfalso
  by_cases h₁ : s(i,p) = gap
  · rw [swap hij, swap hpq] at eq
    exact rainbow hC hij.symm hpq.symm (hG _ _ hjq (by grind [Sym2.eq_iff]))
      (hG _ _ hjp (by grind [Sym2.eq_iff])) (hG _ _ hiq (by grind [Sym2.eq_iff]))
      (f.injective.ne hip) eq
  by_cases h₂ : s(i,q) = gap
  · rw [swap hij] at eq
    exact rainbow hC hij.symm hpq (hG _ _ hjp (by grind [Sym2.eq_iff]))
      (hG _ _ hjq (by grind [Sym2.eq_iff])) (hG _ _ hip h₁) (f.injective.ne hiq) eq
  by_cases h₃ : s(j,p) = gap
  · rw [swap hpq] at eq
    exact rainbow hC hij hpq.symm (hG _ _ hiq h₂) (hG _ _ hip h₁)
      (hG _ _ hjq (by grind [Sym2.eq_iff])) (f.injective.ne hjp) eq
  exact rainbow hC hij hpq (hG _ _ hip h₁) (hG _ _ hiq h₂) (hG _ _ hjp h₃)
    (f.injective.ne hjq) eq

theorem lower [Fintype W] (hC : IsDColoring G C)
    (hG : ∀ i j, i ≠ j → s(i,j) ≠ gap → G.Adj (f i) (f j)) :
    (Fintype.card W).choose 2 - 1 ≤ k := by
  classical
  let t := (⊤ : SimpleGraph W).edgeFinset.erase gap
  have he (e : Sym2 W) (het : e ∈ t) : Sym2.map f e ∈ G.edgeSet := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp het
      rw [mem_edgeFinset, mem_edgeSet, top_adj] at hm
      exact G.mem_edgeSet.mpr (hG x y hm hne)
  let tint (e : ↥t) := C ⟨Sym2.map f e.val, he e.val e.prop⟩
  have inj : Function.Injective tint := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    induction x using Sym2.inductionOn with
    | _ i j =>
      induction y using Sym2.inductionOn with
      | _ p q =>
        intro h
        apply Subtype.ext
        have hij : G.Adj (f i) (f j) := G.mem_edgeSet.mp (he _ hx)
        have hpq : G.Adj (f p) (f q) := G.mem_edgeSet.mp (he _ hy)
        exact distinct hC hG hij hpq h
  have h := Fintype.card_le_of_injective tint inj
  rw [Fintype.card_coe, Fintype.card_fin] at h
  have hle : (⊤ : SimpleGraph W).edgeFinset ⊆ insert gap t :=
    fun e he' => by
      by_cases hgap : e = gap
      · simp [hgap]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgap,he'⟩)
  have hcard := (Finset.card_le_card hle).trans (Finset.card_insert_le gap t)
  rw [card_edgeFinset_top_eq_card_choose_two] at hcard
  omega

end Sharp

/-- The bound is attained whenever the graph contains a clique of order Δ+1
with one edge removed, for example when one edge of a clique is subdivided. -/
theorem d_chromatic_index_eq_of_near_clique [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : Fintype.card V = G.maxDegree + 2)
    (f : Fin (G.maxDegree + 1) ↪ V) (gap : Sym2 (Fin (G.maxDegree + 1)))
    (hG : ∀ i j, i ≠ j → s(i,j) ≠ gap → G.Adj (f i) (f j)) :
    dChromaticIndex G = (G.maxDegree + 1).choose 2 - 1 := by
  refine le_antisymm (d_chromatic_index_le_order_add_two G hc hn) ?_
  classical
  let inject := Fintype.equivFin G.edgeSet
  have ht : IsDColoring G inject := by
    constructor
    · intro u v w huv huw hvw he
      have h : s(u,v) = s(u,w) := congrArg Subtype.val (inject.injective he)
      rw [Sym2.eq_iff] at h
      grind
    · intro a b x y hax hay hbx hby hab hxy
      have := hab.ne
      have := hay.ne
      have := hax.ne
      constructor <;> intro he
      · have h : s(a,x) = s(b,y) := congrArg Subtype.val (inject.injective he)
        rw [Sym2.eq_iff] at h
        grind
      · have h : s(a,y) = s(b,x) := congrArg Subtype.val (inject.injective he)
        rw [Sym2.eq_iff] at h
        grind
  have hs : {k | ∃ c : G.edgeSet → Fin k, IsDColoring G c}.Nonempty := ⟨_,inject,ht⟩
  obtain ⟨_, hc'⟩ := Nat.sInf_mem hs
  simpa only [Fintype.card_fin, dChromaticIndex] using Sharp.lower hc' hG


open scoped Classical in
/-- The order-two-above-maximum-degree bound is sharp for every degree at
least two. Replace one clique edge by a path of length two. -/
theorem exists_d_chromatic_index_order_add_two (d : ℕ) (hd : 2 ≤ d) :
    ∃ G : SimpleGraph (Fin (d + 2)), G.Connected ∧ G.maxDegree = d ∧
      dChromaticIndex G = (d + 1).choose 2 - 1 := by
  let a : Fin (d + 2) := ⟨0, by omega⟩
  let b : Fin (d + 2) := ⟨1, by omega⟩
  let t : Fin (d + 2) := ⟨d+1, by omega⟩
  let z : Fin (d + 2) := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hat : a ≠ t := by simp [a,t]
  have hbt : b ≠ t := by simp [b,t]; omega
  have hza : z ≠ a := by simp [z,a]
  have hzb : z ≠ b := by simp [z,b]
  have hzt : z ≠ t := by simp [z,t]; omega
  let G : SimpleGraph (Fin (d + 2)) := {
    Adj := fun x y => x ≠ y ∧ (x = t → y = a ∨ y = b) ∧ (y = t → x = a ∨ x = b) ∧
      (x ≠ a ∨ y ≠ b) ∧ (y ≠ a ∨ x ≠ b)
    symm := by constructor; intro x y h; grind
    loopless := by constructor; intro x h; exact h.1 rfl }
  let _ : DecidableRel G.Adj := fun x y => Classical.propDecidable (G.Adj x y)
  have ha (x) (xa : x ≠ a) (xb : x ≠ b) : G.Adj a x :=
    ⟨xa.symm, fun h => (hat h).elim, fun _ => .inl rfl, .inr xb, .inl xa⟩
  have hc : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨a, fun x => ?_⟩
    by_cases xa : x = a
    · subst x; exact SimpleGraph.Reachable.rfl
    by_cases xb : x = b
    · subst x
      have ht : G.Adj t b :=
        ⟨hbt.symm, fun _ => .inr rfl, fun h => (hbt h).elim, .inl hat.symm, .inr hbt.symm⟩
      exact (ha t hat.symm hbt.symm).reachable.trans ht.reachable
    exact (ha x xa xb).reachable
  have hm : G.maxDegree = d := by
    apply le_antisymm
    · apply G.maxDegree_le_of_forall_degree_le
      intro x
      have hu : ¬ G.IsUniversal x := by
        intro h
        by_cases xa : x = a
        · subst x
          exact (h hab).2.2.2.1.elim (fun h => h rfl) (fun h => h rfl)
        by_cases xb : x = b
        · subst x
          exact (h hab.symm).2.2.2.2.elim (fun h => h rfl) (fun h => h rfl)
        by_cases xt : x = t
        · subst x; exact ((h hzt.symm).2.1 rfl).elim hza hzb
        exact ((h xt).2.2.1 rfl).elim xa xb
      have hx := (G.degree_lt_card_sub_one x).mpr hu
      rw [Fintype.card_fin] at hx
      omega
    · have hn : G.neighborFinset a = (Finset.univ.erase a).erase b := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => ⟨h.2.2.2.1.resolve_left (not_not.mpr rfl), h.ne.symm⟩,
          fun h => ha x h.2 h.1⟩
      have h := G.degree_le_maxDegree a
      rw [← G.card_neighborFinset_eq_degree, hn, Finset.card_erase_of_mem (by simp [hab.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h
      omega
  refine ⟨G,hc,hm,?_⟩
  have key := d_chromatic_index_eq_of_near_clique G hc (by rw [Fintype.card_fin, hm])
  rw [hm] at key
  let j : Fin (d+1) ↪ Fin (d+2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  let u : Fin (d+1) := ⟨0, by omega⟩
  let v : Fin (d+1) := ⟨1, by omega⟩
  have hu : j u = a := rfl
  have hv : j v = b := rfl
  have skip (x) : j x ≠ t := by
    intro h
    have hx : x.val = d+1 := congrArg Fin.val h
    omega
  apply key j s(u,v)
  intro x y hxy hgap
  rw [Ne, Sym2.eq_iff] at hgap
  refine ⟨j.injective.ne hxy, fun e => (skip x e).elim, fun e => (skip y e).elim, ?_, ?_⟩
  · rw [← hu, ← hv, j.injective.ne_iff, j.injective.ne_iff]
    grind
  · rw [← hu, ← hv, j.injective.ne_iff, j.injective.ne_iff]
    grind

end Arxiv.«2606.06831»
