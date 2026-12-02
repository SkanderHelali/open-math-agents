import OMAReductions.R_opg_universal_steiner_triple_systems_R1

-- Step opg-universal-steiner-triple-systems.R1.H2: hypothesis H2 of reduction opg-universal-steiner-triple-systems.R1
-- Credit: @SkanderHelali
-- H2 := ∀ n ∈ {n : ℕ | HasUniversalSystem n}, 13 ≤ n

open OMA.S_opg_universal_steiner_triple_systems

namespace OMA.SteinerH2

/-! ### The graph: two copies of `K₃,₃` with one edge subdivided, joined by a bridge `0 — 7`. -/

/-- Edge list. First end: `0` is the subdivision vertex, `{1,2,3}` and `{4,5,6}` the two sides. -/
def E : List (Fin 14 × Fin 14) :=
  [(0,1),(0,4),(0,7),(1,5),(1,6),(4,2),(4,3),(2,5),(2,6),(3,5),(3,6),
   (7,8),(7,11),(8,12),(8,13),(11,9),(11,10),(9,12),(9,13),(10,12),(10,13)]

def G : SimpleGraph (Fin 14) := SimpleGraph.fromRel (fun i j => (i, j) ∈ E)

instance : DecidableRel G.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)))

lemma G_cubic : ∀ v, (G.neighborSet v).ncard = 3 := by
  intro v
  have h : G.neighborSet v = ↑(Finset.univ.filter (fun y => G.Adj v y)) := by
    ext y; simp
  rw [h, Set.ncard_coe_finset]
  clear h
  revert v; decide

/-- Colour of the edge `i — j`. -/
def col {n : ℕ} (color : G.edgeSet → Fin n) (i j : Fin 14) (h : G.Adj i j) : Fin n :=
  color ⟨s(i, j), G.mem_edgeSet.mpr h⟩

lemma col_symm {n : ℕ} (color : G.edgeSet → Fin n) (i j : Fin 14) (h : G.Adj i j) :
    col color i j h = col color j i h.symm :=
  congrArg color (Subtype.ext Sym2.eq_swap)

lemma vertex_block {n : ℕ} (color : G.edgeSet → Fin n)
    (b : Finset (Fin n)) (x y1 y2 y3 : Fin 14)
    (h1 : G.Adj x y1) (h2 : G.Adj x y2) (h3 : G.Adj x y3)
    (hall : ∀ y, G.Adj x y → y = y1 ∨ y = y2 ∨ y = y3)
    (himg : color '' {e : G.edgeSet | (e : Sym2 (Fin 14)) ∈ G.incidenceSet x} =
      (↑b : Set (Fin n))) :
    b = {col color x y1 h1, col color x y2 h2, col color x y3 h3} := by
  ext c
  rw [← Finset.mem_coe, ← himg]
  simp only [Set.mem_image, Set.mem_ofPred_eq,Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨e, he⟩, hinc, rfl⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hinc.2
    have hadj : G.Adj x y := G.mem_edgeSet.mp he
    rcases hall y hadj with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨s(x, y1), G.mem_edgeSet.mpr h1⟩, ⟨G.mem_edgeSet.mpr h1, Sym2.mem_mk_left _ _⟩, rfl⟩
    · exact ⟨⟨s(x, y2), G.mem_edgeSet.mpr h2⟩, ⟨G.mem_edgeSet.mpr h2, Sym2.mem_mk_left _ _⟩, rfl⟩
    · exact ⟨⟨s(x, y3), G.mem_edgeSet.mpr h3⟩, ⟨G.mem_edgeSet.mpr h3, Sym2.mem_mk_left _ _⟩, rfl⟩

/-- A colouring of `G` restricted to the first end and the bridge. -/
lemma endColouring {n : ℕ} (blocks : Finset (Finset (Fin n))) (hU : IsUniversal blocks) :
    ∃ p q e x1 x2 y1 y2 z11 z12 z21 z22 : Fin n,
      ({p, q, e} : Finset (Fin n)) ∈ blocks ∧ {p, x1, x2} ∈ blocks ∧ {q, y1, y2} ∈ blocks ∧
      {y1, z11, z12} ∈ blocks ∧ {y2, z21, z22} ∈ blocks ∧
      {x1, z11, z21} ∈ blocks ∧ {x2, z12, z22} ∈ blocks := by
  obtain ⟨color, hc⟩ := hU 14 G G_cubic
  have key : ∀ (x y1 y2 y3 : Fin 14) (h1 : G.Adj x y1) (h2 : G.Adj x y2) (h3 : G.Adj x y3),
      (∀ y, G.Adj x y → y = y1 ∨ y = y2 ∨ y = y3) →
      ({col color x y1 h1, col color x y2 h2, col color x y3 h3} : Finset (Fin n)) ∈ blocks := by
    intro x y1 y2 y3 h1 h2 h3 hall
    obtain ⟨b, hb, himg⟩ := hc x
    rw [← vertex_block color b x y1 y2 y3 h1 h2 h3 hall himg]
    exact hb
  have k0 := key 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
  have k1 := key 1 0 5 6 (by decide) (by decide) (by decide) (by decide)
  have k4 := key 4 0 2 3 (by decide) (by decide) (by decide) (by decide)
  have k2 := key 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have k3 := key 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have k5 := key 5 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have k6 := key 6 1 2 3 (by decide) (by decide) (by decide) (by decide)
  rw [col_symm color 1 0] at k1
  rw [col_symm color 4 0] at k4
  rw [col_symm color 2 4] at k2
  rw [col_symm color 3 4] at k3
  rw [col_symm color 5 1, col_symm color 5 2, col_symm color 5 3] at k5
  rw [col_symm color 6 1, col_symm color 6 2, col_symm color 6 3] at k6
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, k0, k1, k4, k2, k3, k5, k6⟩

/-! ### Basic facts about Steiner triple systems -/

section Design

variable {n : ℕ} {blocks : Finset (Finset (Fin n))}

lemma uniq (hS : IsSteinerTripleSystem blocks) {b1 b2 : Finset (Fin n)} (h1 : b1 ∈ blocks)
    (h2 : b2 ∈ blocks) {x y : Fin n} (hxy : x ≠ y) (hx1 : x ∈ b1) (hy1 : y ∈ b1)
    (hx2 : x ∈ b2) (hy2 : y ∈ b2) : b1 = b2 :=
  (hS.2 x y hxy).unique ⟨h1, hx1, hy1⟩ ⟨h2, hx2, hy2⟩

lemma exists_block (hS : IsSteinerTripleSystem blocks) {x y : Fin n} (hxy : x ≠ y) :
    ∃ b ∈ blocks, x ∈ b ∧ y ∈ b := by
  obtain ⟨b, ⟨hb, hx, hy⟩, _⟩ := hS.2 x y hxy
  exact ⟨b, hb, hx, hy⟩

lemma tri_ne (hS : IsSteinerTripleSystem blocks) {p q r : Fin n}
    (h : ({p, q, r} : Finset (Fin n)) ∈ blocks) : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have hc := hS.1 _ h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h2 := Finset.card_le_two (a := p) (b := r)
    have e : ({p, p, r} : Finset (Fin n)) = {p, r} := by simp
    rw [e] at hc; omega
  · rintro rfl
    have h2 := Finset.card_le_two (a := q) (b := p)
    have e : ({p, q, p} : Finset (Fin n)) = {q, p} := by simp
    rw [e] at hc; omega
  · rintro rfl
    have h2 := Finset.card_le_two (a := p) (b := q)
    have e : ({p, q, q} : Finset (Fin n)) = {p, q} := by simp
    rw [e] at hc; omega

lemma tri_sum {R : Type*} [AddCommMonoid R] (hS : IsSteinerTripleSystem blocks) {p q r : Fin n}
    (h : ({p, q, r} : Finset (Fin n)) ∈ blocks) (g : Fin n → R)
    (hg : ∀ b ∈ blocks, ∑ x ∈ b, g x = 0) : g p + g q + g r = 0 := by
  obtain ⟨h1, h2, h3⟩ := tri_ne hS h
  have := hg _ h
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
    Finset.sum_singleton] at this
  rw [add_assoc]; exact this

/-- The two obstructions coming from the graph `G`. -/
lemma core (hS : IsSteinerTripleSystem blocks) (hU : IsUniversal blocks) :
    ∃ p q e : Fin n, p ≠ q ∧ p ≠ e ∧ q ≠ e ∧ ({p, q, e} : Finset (Fin n)) ∈ blocks ∧
      (∀ g : Fin n → ZMod 2, (∀ b ∈ blocks, ∑ x ∈ b, g x = 0) → g e = 0) ∧
      (∀ f : Fin n → ZMod 3, (∀ b ∈ blocks, ∑ x ∈ b, f x = 0) → f p = f q) := by
  obtain ⟨p, q, e, x1, x2, y1, y2, z11, z12, z21, z22, h0, h1, h4, h2, h3, h5, h6⟩ :=
    endColouring blocks hU
  obtain ⟨a, b, c⟩ := tri_ne hS h0
  refine ⟨p, q, e, a, b, c, h0, ?_, ?_⟩
  · intro g hg
    have e0 := tri_sum hS h0 g hg
    have e1 := tri_sum hS h1 g hg
    have e2 := tri_sum hS h2 g hg
    have e3 := tri_sum hS h3 g hg
    have e4 := tri_sum hS h4 g hg
    have e5 := tri_sum hS h5 g hg
    have e6 := tri_sum hS h6 g hg
    have two : (2 : ZMod 2) = 0 := by decide
    linear_combination e0 + e1 + e2 + e3 + e4 + e5 + e6 -
      (g p + g q + g x1 + g x2 + g y1 + g y2 + g z11 + g z12 + g z21 + g z22) * two
  · intro f hf
    have e1 := tri_sum hS h1 f hf
    have e2 := tri_sum hS h2 f hf
    have e3 := tri_sum hS h3 f hf
    have e4 := tri_sum hS h4 f hf
    have e5 := tri_sum hS h5 f hf
    have e6 := tri_sum hS h6 f hf
    linear_combination e1 + e2 + e3 - e4 - e5 - e6

/-- Every point lies on `(n - 1) / 2` blocks. -/
lemma card_through (hS : IsSteinerTripleSystem blocks) (x : Fin n) :
    n - 1 = 2 * (blocks.filter (fun b => x ∈ b)).card := by
  have h : (Finset.univ.erase x) =
      (blocks.filter (fun b => x ∈ b)).biUnion (fun b => b.erase x) := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
      Finset.mem_filter]
    constructor
    · intro hy
      obtain ⟨b, hb, hxb, hyb⟩ := exists_block hS (Ne.symm hy)
      exact ⟨b, ⟨hb, hxb⟩, hy, hyb⟩
    · rintro ⟨b, _, hy, _⟩
      exact hy
  have hc := congrArg Finset.card h
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
    Finset.card_biUnion] at hc
  · rw [hc, Finset.sum_congr rfl (fun b hb => by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2,
        hS.1 b (Finset.mem_filter.mp hb).1]), Finset.sum_const, smul_eq_mul]
    omega
  · intro b1 hb1 b2 hb2 hne
    have hb1' : b1 ∈ blocks.filter (fun b => x ∈ b) := hb1
    have hb2' : b2 ∈ blocks.filter (fun b => x ∈ b) := hb2
    rw [Finset.mem_filter] at hb1' hb2'
    show Disjoint (b1.erase x) (b2.erase x)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_erase] at hy1 hy2
    exact hne (uniq hS hb1'.1 hb2'.1 (Ne.symm hy1.1) hb1'.2 hy1.2 hb2'.2 hy2.2)

/-- `n (n - 1) = 6 · #blocks`. -/
lemma block_count (hS : IsSteinerTripleSystem blocks) : n * n - n = 6 * blocks.card := by
  have h : (Finset.univ : Finset (Fin n)).offDiag = blocks.biUnion (fun b => b.offDiag) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hxy
      obtain ⟨b, hb, hx, hy⟩ := exists_block hS hxy
      exact ⟨b, hb, hx, hy, hxy⟩
    · rintro ⟨b, _, _, _, hxy⟩
      exact hxy
  have hc := congrArg Finset.card h
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hc
  · rw [hc, Finset.sum_congr rfl (fun b hb => by
      rw [Finset.offDiag_card, hS.1 b hb]), Finset.sum_const, smul_eq_mul]
    omega
  · intro b1 hb1 b2 hb2 hne
    have hb1' : b1 ∈ blocks := hb1
    have hb2' : b2 ∈ blocks := hb2
    show Disjoint b1.offDiag b2.offDiag
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rw [Finset.mem_offDiag] at h1 h2
    exact hne (uniq hS hb1' hb2' h1.2.2 h1.1 h1.2.1 h2.1 h2.2.1)

lemma inter_le_one (hS : IsSteinerTripleSystem blocks) {b l : Finset (Fin n)}
    (hb : b ∈ blocks) (hl : l ∈ blocks) (hne : b ≠ l) :
    (b.filter (fun x => x ∈ l)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x1 hx1 x2 hx2
  rw [Finset.mem_filter] at hx1 hx2
  by_contra h
  exact hne (uniq hS hb hl h hx1.1 hx2.1 hx1.2 hx2.2)

/-- Through a point `y` off the block `l`, exactly three blocks meet `l`. -/
lemma par_count (hS : IsSteinerTripleSystem blocks) {l : Finset (Fin n)} (hl : l ∈ blocks)
    {y : Fin n} (hy : y ∉ l) :
    (blocks.filter (fun b => y ∈ b ∧ Disjoint b l)).card + 3 =
      (blocks.filter (fun b => y ∈ b)).card := by
  obtain ⟨T, hT⟩ : ∃ T, T = blocks.filter (fun b => y ∈ b) := ⟨_, rfl⟩
  have hTmem : ∀ b, b ∈ T ↔ b ∈ blocks ∧ y ∈ b := by
    intro b; rw [hT, Finset.mem_filter]
  have hsplit := Finset.card_filter_add_card_filter_not (s := T)
    (fun b => Disjoint b l)
  have h0 : T.filter (fun b => Disjoint b l) =
      blocks.filter (fun b => y ∈ b ∧ Disjoint b l) := by
    rw [hT, Finset.filter_filter]
  have hle : (T.filter (fun b => ¬ Disjoint b l)).card ≤ 3 := by
    have hsub : T.filter (fun b => ¬ Disjoint b l) ⊆
        l.biUnion (fun x => blocks.filter (fun b => y ∈ b ∧ x ∈ b)) := by
      intro b hb
      rw [Finset.mem_filter, hTmem] at hb
      obtain ⟨⟨hb1, hyb⟩, hnd⟩ := hb
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hxb, hxl⟩ := hnd
      exact Finset.mem_biUnion.mpr ⟨x, hxl, Finset.mem_filter.mpr ⟨hb1, hyb, hxb⟩⟩
    have hone : ∀ x ∈ l, (blocks.filter (fun b => y ∈ b ∧ x ∈ b)).card ≤ 1 := by
      intro x hx
      rw [Finset.card_le_one]
      intro b1 hb1 b2 hb2
      rw [Finset.mem_filter] at hb1 hb2
      have hyx : y ≠ x := fun h => hy (by rw [h]; exact hx)
      exact uniq hS hb1.1 hb2.1 hyx hb1.2.1 hb1.2.2 hb2.2.1 hb2.2.2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le_card_mul l
      (fun x => blocks.filter (fun b => y ∈ b ∧ x ∈ b)) 1 hone
    rw [hS.1 l hl] at h2
    omega
  have hge : 3 ≤ (T.filter (fun b => ¬ Disjoint b l)).card := by
    have hsub : l ⊆ (T.filter (fun b => ¬ Disjoint b l)).biUnion (fun b => b.filter (fun x => x ∈ l)) := by
      intro x hx
      have hne : y ≠ x := fun h => hy (by rw [h]; exact hx)
      obtain ⟨b, hb, hyb, hxb⟩ := exists_block hS hne
      refine Finset.mem_biUnion.mpr ⟨b, ?_, Finset.mem_filter.mpr ⟨hxb, hx⟩⟩
      rw [Finset.mem_filter, hTmem]
      exact ⟨⟨hb, hyb⟩, Finset.not_disjoint_iff.mpr ⟨x, hxb, hx⟩⟩
    have hone : ∀ b ∈ T.filter (fun b => ¬ Disjoint b l),
        (b.filter (fun x => x ∈ l)).card ≤ 1 := by
      intro b hb
      rw [Finset.mem_filter, hTmem] at hb
      exact inter_le_one hS hb.1.1 hl (fun h => hy (by rw [← h]; exact hb.1.2))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le_card_mul (T.filter (fun b => ¬ Disjoint b l))
      (fun b => b.filter (fun x => x ∈ l)) 1 hone
    rw [hS.1 l hl] at h1
    omega
  rw [← h0, ← hT]
  omega

/-- A block through `p` missing `q` and `e`. -/
lemma exists_line (hS : IsSteinerTripleSystem blocks) {p q e : Fin n}
    (h0 : ({p, q, e} : Finset (Fin n)) ∈ blocks) (hn : 3 < n) :
    ∃ l ∈ blocks, p ∈ l ∧ q ∉ l ∧ e ∉ l := by
  obtain ⟨hpq, hpe, hqe⟩ := tri_ne hS h0
  have hex : ∃ t : Fin n, t ∉ ({p, q, e} : Finset (Fin n)) := by
    by_contra hcon
    push Not at hcon
    have hu : ({p, q, e} : Finset (Fin n)) = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
    have hc := hS.1 _ h0
    rw [hu, Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨t, ht⟩ := hex
  have hpt : p ≠ t := by
    rintro rfl
    exact ht (by simp)
  obtain ⟨l, hl, hpl, htl⟩ := exists_block hS hpt
  refine ⟨l, hl, hpl, ?_, ?_⟩
  · intro hq
    have := uniq hS hl h0 hpq hpl hq (by simp) (by simp)
    exact ht (by rw [← this]; exact htl)
  · intro he
    have := uniq hS hl h0 hpe hpl he (by simp) (by simp)
    exact ht (by rw [← this]; exact htl)

/-- If parallels are unique, a block meeting `l` (and different from it) meets every block
disjoint from `l`. -/
lemma meets_parallel
    (H : ∀ m ∈ blocks, ∀ y, y ∉ m → (blocks.filter (fun b => y ∈ b ∧ Disjoint b m)).card = 1)
    {b l l' : Finset (Fin n)} (hb : b ∈ blocks) (hl : l ∈ blocks) (hl' : l' ∈ blocks)
    (hd : Disjoint l l') (hne : b ≠ l) (hk : 1 ≤ (b.filter (fun x => x ∈ l)).card) :
    1 ≤ (b.filter (fun x => x ∈ l')).card := by
  by_contra hcon
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hk
  obtain ⟨hyb, hyl⟩ := Finset.mem_filter.mp hy
  have hbd : Disjoint b l' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hcon (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩)
  have hyl' : y ∉ l' := Finset.disjoint_left.mp hbd hyb
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (H l' hl' y hyl')
  have e1 : b ∈ blocks.filter (fun b => y ∈ b ∧ Disjoint b l') :=
    Finset.mem_filter.mpr ⟨hb, hyb, hbd⟩
  have e2 : l ∈ blocks.filter (fun b => y ∈ b ∧ Disjoint b l') :=
    Finset.mem_filter.mpr ⟨hl, hyl, hd⟩
  rw [hm, Finset.mem_singleton] at e1 e2
  exact hne (e1.trans e2.symm)

end Design

/-! ### The three admissible orders below 13 -/

lemma case3 {blocks : Finset (Finset (Fin 3))} (hS : IsSteinerTripleSystem blocks)
    (p e : Fin 3) (hpe : p ≠ e)
    (ha : ∀ g : Fin 3 → ZMod 2, (∀ b ∈ blocks, ∑ x ∈ b, g x = 0) → g e = 0) : False := by
  have key : ∀ p : Fin 3, ∑ x : Fin 3, (if x = p then (0 : ZMod 2) else 1) = 0 := by decide
  have h := ha (fun x => if x = p then 0 else 1) (by
    intro b hb
    have hu : b = Finset.univ := Finset.eq_univ_of_card b (by rw [hS.1 b hb]; rfl)
    rw [hu]
    exact key p)
  beta_reduce at h
  rw [if_neg (Ne.symm hpe)] at h
  exact absurd h (by decide)

lemma case7 {blocks : Finset (Finset (Fin 7))} (hS : IsSteinerTripleSystem blocks)
    (p q e : Fin 7) (h0 : ({p, q, e} : Finset (Fin 7)) ∈ blocks)
    (ha : ∀ g : Fin 7 → ZMod 2, (∀ b ∈ blocks, ∑ x ∈ b, g x = 0) → g e = 0) : False := by
  obtain ⟨l, hl, hpl, hql, hel⟩ := exists_line hS h0 (by norm_num)
  have h := ha (fun x => if x ∈ l then 0 else 1) ?_
  · beta_reduce at h
    rw [if_neg hel] at h
    exact absurd h (by decide)
  · intro b hb
    beta_reduce
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
    by_cases hbl : b = l
    · subst hbl
      rw [Finset.filter_false_of_mem (by simp)]
      simp
    · have hsplit := Finset.card_filter_add_card_filter_not (s := b) (fun x => x ∈ l)
      rw [hS.1 b hb] at hsplit
      have hle := inter_le_one hS hb hl hbl
      have hge : 1 ≤ (b.filter (fun x => x ∈ l)).card := by
        by_contra hcon
        obtain ⟨y, hyb⟩ : b.Nonempty := Finset.card_pos.mp (by rw [hS.1 b hb]; norm_num)
        have hdis : Disjoint b l := by
          rw [Finset.disjoint_left]
          intro x hx hx'
          exact hcon (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩)
        have hyl : y ∉ l := Finset.disjoint_left.mp hdis hyb
        have h1 := par_count hS hl hyl
        have h2 := card_through hS y
        have hmem : b ∈ blocks.filter (fun b => y ∈ b ∧ Disjoint b l) :=
          Finset.mem_filter.mpr ⟨hb, hyb, hdis⟩
        have h3 := Finset.card_pos.mpr ⟨b, hmem⟩
        omega
      have h2 : (b.filter (fun x => ¬ x ∈ l)).card = 2 := by omega
      rw [h2]
      decide

lemma case9 {blocks : Finset (Finset (Fin 9))} (hS : IsSteinerTripleSystem blocks)
    (p q e : Fin 9) (h0 : ({p, q, e} : Finset (Fin 9)) ∈ blocks)
    (hb' : ∀ f : Fin 9 → ZMod 3, (∀ b ∈ blocks, ∑ x ∈ b, f x = 0) → f p = f q) : False := by
  obtain ⟨l, hl, hpl, hql, -⟩ := exists_line hS h0 (by norm_num)
  have hpar : ∀ m ∈ blocks, ∀ y, y ∉ m →
      (blocks.filter (fun b => y ∈ b ∧ Disjoint b m)).card = 1 := by
    intro m hm y hy
    have h1 := par_count hS hm hy
    have h2 := card_through hS y
    omega
  obtain ⟨l', hl'eq⟩ := Finset.card_eq_one.mp (hpar l hl q hql)
  have hl'mem : l' ∈ blocks.filter (fun b => q ∈ b ∧ Disjoint b l) := by
    rw [hl'eq]; exact Finset.mem_singleton_self _
  obtain ⟨hl', hql', hdisj⟩ := Finset.mem_filter.mp hl'mem
  have hpl' : p ∉ l' := fun h => Finset.disjoint_left.mp hdisj h hpl
  have h := hb' (fun x => (if x ∈ l then 1 else 0) - (if x ∈ l' then 1 else 0)) ?_
  · beta_reduce at h
    rw [if_pos hpl, if_neg hpl', if_neg hql, if_pos hql'] at h
    exact absurd h (by decide)
  · intro b hb
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_eq_zero]
    by_cases h1 : b = l
    · subst h1
      rw [Finset.filter_true_of_mem (fun _ h => h), hS.1 b hb,
        Finset.filter_false_of_mem (fun x hx hx' => Finset.disjoint_left.mp hdisj hx' hx)]
      decide
    by_cases h2 : b = l'
    · subst h2
      rw [Finset.filter_true_of_mem (fun _ h => h), hS.1 b hb,
        Finset.filter_false_of_mem (fun x hx hx' => Finset.disjoint_left.mp hdisj hx hx')]
      decide
    · have le1 := inter_le_one hS hb hl h1
      have le2 := inter_le_one hS hb hl' h2
      have imp1 := meets_parallel hpar hb hl hl' hdisj.symm h1
      have imp2 := meets_parallel hpar hb hl' hl hdisj h2
      have heq : (b.filter (fun x => x ∈ l)).card = (b.filter (fun x => x ∈ l')).card := by
        by_cases hk : 1 ≤ (b.filter (fun x => x ∈ l)).card
        · have := imp1 hk; omega
        · by_cases hk' : 1 ≤ (b.filter (fun x => x ∈ l')).card
          · have := imp2 hk'; omega
          · omega
      rw [heq]

end OMA.SteinerH2

open OMA.SteinerH2 in
theorem OMA.solution : OMA.R_opg_universal_steiner_triple_systems_R1.H2 := by
  intro n hn
  obtain ⟨blocks, hS, hU⟩ := hn
  obtain ⟨p, q, e, hpq, hpe, hqe, h0, ha, hb⟩ := core hS hU
  by_contra hlt
  have hn13 : n < 13 := by omega
  have h3 : 3 ≤ n := by
    have := Finset.card_le_univ ({p, q, e} : Finset (Fin n))
    rw [hS.1 _ h0, Fintype.card_fin] at this
    exact this
  have ht := card_through hS p
  have hbc := block_count hS
  interval_cases n
  · exact case3 hS p e hpe ha
  · omega
  · omega
  · omega
  · exact case7 hS p q e h0 ha
  · omega
  · exact case9 hS p q e h0 hb
  · omega
  · omega
  · omega
