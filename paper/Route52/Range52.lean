import Article169

/-! Square conditions for the eight revised pairs of Table 2.
The larger parent mark comes first, including on the two diagonal rows.
The complementary list omits that mark. All prefixes exclude the mark being tested. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace Article169.Range52
open Finset

/-- The order here is the order of the revised rows in the ledger. -/
def pairs : List (ℕ × ℕ) :=
  [(0,5), (4,5), (5,5), (0,6), (5,6), (6,6), (5,7), (6,7)]

theorem ledger_pairs :
    ((Tables.rows.filter fun w => w.before != w.price).map fun w => (w.key, w.sign)) =
      pairs.map (fun p => ([p.1, p.2], (1 : ℤ))) := by decide +kernel

variable {i j k : ℕ}

theorem pair_of_revised {w : Tables.Row} (hw : w ∈ Tables.rows)
    (hd : w.before ≠ w.price) (hk : w.key = [i,j]) : (i,j) ∈ pairs := by
  have hm : (w.key, w.sign) ∈
      ((Tables.rows.filter fun t => t.before != t.price).map fun t => (t.key, t.sign)) :=
    List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hd⟩, rfl⟩
  rw [ledger_pairs, hk] at hm
  obtain ⟨⟨a,d⟩, ha, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq, List.cons.injEq] at he
  exact he.1.1 ▸ he.1.2.1 ▸ ha

theorem labels (h : (i,j) ∈ pairs) : i ≤ 6 ∧ 5 ≤ j ∧ j ≤ 7 := by
  simp [pairs] at h
  omega

def b : ℝ := 0.15175
def B : ℝ := 0.1953125
def L : ℝ := 0.575865
def indices : Finset ℕ := Icc 1 4
def I : Finset ℕ := {1}

def level (lo hi : ℝ) : ℝ :=
  min (min ((1 + lo) / 2) (121 / 128 - 3 * hi / 2))
    (min (105 / 128 - hi) ((32 - 34 * hi) / 39)) - 1 / 100000

theorem level_eq : level b B = L := by
  norm_num [level, b, B, L, min_def]

/-- Raising the lower endpoint on the last band also permits a redundant
square test at the selected index. -/
def rowFloor (j : ℕ) : ℝ := if j = 7 then 0.18375 else b
def rowLevel (j : ℕ) : ℝ := if j = 7 then 0.591865 else L

theorem row_level (j : ℕ) : level (rowFloor j) B = rowLevel j ∧ L ≤ rowLevel j := by
  by_cases h : j = 7 <;> norm_num [rowFloor, rowLevel, h, level, b, B, L, min_def]

def edge (i : ℕ) : ℝ := (Tables.edges.getD i 0 : ℚ)

/-- Closed bands cover the boundary points of every parent box. -/
def InBand (i : ℕ) (a : ℝ) := a ∈ Set.Icc (edge i) (edge (i+1))

private theorem edge_mono (h : i ≤ j) (hj : j ≤ 24) : edge i ≤ edge j := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hi' : i < Tables.edges.length := by rw [Tables.bands.1]; omega
  have hj' : j < Tables.edges.length := by rw [Tables.bands.1]; omega
  unfold edge
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
  exact_mod_cast (List.pairwise_iff_getElem.mp Tables.bands.2.1 _ _ hi' hj' hlt).le

private theorem edges :
    edge 0 = Sift.ordinary ∧ edge 5 = b ∧ edge 7 = 0.18375 ∧ edge 8 = B := by
  norm_num [edge, Tables.edges, List.getD, Sift.ordinary, b, B]

theorem band_of_level {N p : ℕ} (hi : i < 24) (hp : Tables.level N p = i)
    (hl : Sift.ordinary ≤ V04.size N p) : InBand i (V04.size N p) := by
  constructor
  · by_cases h : i = 0
    · rwa [h, edges.1]
    exact (V18.le_level_iff (by omega : 1 ≤ i) hi.le).mp hp.ge
  · apply le_of_lt
    exact lt_of_not_ge fun h => (show ¬ i+1 ≤ Tables.level N p by omega)
      ((V18.le_level_iff (by omega : 1 ≤ i+1) hi).mpr h)

variable {a d v r : ℝ} {t : ℕ → ℝ}

/-- Bounds used by both diagonal and off-diagonal parent boxes. -/
theorem parent_bounds (h : (i,j) ∈ pairs) (ha : InBand i a) (hd : InBand j d) :
    max a d ∈ Set.Icc b B ∧ min a d ∈ Set.Icc Sift.ordinary 0.18375 ∧
    rowFloor j ≤ max a d ∧ B + 2 * max a d < rowLevel j := by
  obtain ⟨hi,hlo,hhi⟩ := labels h
  obtain ⟨e0,e5,e7,e8⟩ := edges
  have ha₀ := (e0.ge.trans (edge_mono (Nat.zero_le i) (by omega))).trans ha.1
  have hd₀ := (e5.ge.trans (edge_mono hlo (by omega))).trans hd.1
  have ha₁ := (ha.2.trans (edge_mono (by omega : i+1 ≤ 7) (by decide))).trans e7.le
  have hd₁ := (hd.2.trans (edge_mono (by omega : j+1 ≤ 8) (by decide))).trans e8.le
  have hx := max_le (ha₁.trans (by norm_num [B] : (0.18375:ℝ) ≤ B)) hd₁
  have hb := hd₀.trans (le_max_right a d)
  refine ⟨⟨hb, hx⟩, ⟨le_min ha₀ ((by norm_num [Sift.ordinary,b] : Sift.ordinary ≤ b).trans hd₀),
    (min_le_left a d).trans ha₁⟩, ?_⟩
  by_cases hj : j = 7
  · rw [rowFloor, rowLevel, ite_eq_left hj, ite_eq_left hj]
    refine ⟨e7.ge.trans ((hj ▸ hd.1 : edge 7 ≤ d).trans (le_max_right a d)), ?_⟩
    unfold B at *
    linarith only [hx]
  · have hd₂ := (hd.2.trans (edge_mono (by omega : j+1 ≤ 7) (by decide))).trans e7.le
    rw [rowFloor, rowLevel, ite_eq_right hj, ite_eq_right hj]
    refine ⟨hb, ?_⟩
    unfold B L
    linarith only [max_le ha₁ hd₂]

/-- Four logarithmic sizes in their prefix order. -/
def marks (a d v r : ℝ) : ℕ → ℝ
  | 1 => max a d
  | 2 => min a d
  | 3 => v
  | 4 => r
  | _ => 0

structure Cell (t : ℕ → ℝ) : Prop where
  first : t 1 ∈ Set.Icc b B
  second : t 2 ≤ 0.18375
  third : t 3 ≤ 0.087033
  fourth : t 4 ≤ 0.03

theorem grid_cell (h : (i,j) ∈ pairs) (ha : InBand i a) (hd : InBand j d)
    (hv : v ≤ 0.087033) (hr : r ≤ 0.03) : Cell (marks a d v r) := by
  obtain ⟨hx,hy,_⟩ := parent_bounds h ha hd
  exact ⟨hx, hy.2, hv, hr⟩

/-- The actual Buchstab order uses the exact roughness threshold. -/
theorem ordered (h : (i,j) ∈ pairs) (ha : InBand i a) (hd : InBand j d)
    (hv : v ≤ Sift.ordinary) (hr : r ≤ v) :
    r ≤ v ∧ v ≤ min a d ∧ min a d ≤ max a d :=
  ⟨hr, hv.trans (parent_bounds h ha hd).2.1.1, min_le_max⟩

theorem selected (h : Cell t) : (∑ k ∈ I, t k) ∈ Set.Icc b B := by
  simpa only [I, sum_singleton] using h.first

theorem level_safe (h : Cell t) : L ≤ level (∑ k ∈ I, t k) (∑ k ∈ I, t k) := by
  obtain ⟨hl,hu⟩ := selected h
  rw [← level_eq]
  unfold level
  gcongr

/-- Ordinary prefixes test all four indices. The complementary tests start at two. -/
theorem prefix_bounds (h : Cell t) (hk : k ∈ indices) :
    (∑ i ∈ Ico 1 k, t i) + 2 * t k ≤ 0.5628125 ∧
    (k ∉ I → B + (∑ i ∈ Ico 1 k \ I, t i) + 2 * t k ≤ 0.5628125) := by
  have h1 := h.first.2
  have h2 := h.second
  have h3 := h.third
  have h4 := h.fourth
  unfold B at h1
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  interval_cases k
  · rw [show Ico 1 1 = (∅ : Finset ℕ) by decide]
    norm_num [I]
    linarith
  · rw [show Ico 1 2 \ I = ∅ by decide, show Ico 1 2 = ({1} : Finset ℕ) by decide]
    norm_num [I,B]
    constructor <;> linarith
  · rw [show Ico 1 3 \ I = {2} by decide, show Ico 1 3 = ({1,2} : Finset ℕ) by decide]
    norm_num [I,B]
    constructor <;> linarith
  · rw [show Ico 1 4 \ I = {2,3} by decide, show Ico 1 4 = ({1,2,3} : Finset ℕ) by decide]
    norm_num [I,B]
    constructor <;> linarith

theorem prefix_lt (h : Cell t) (hk : k ∈ indices) :
    (∑ i ∈ Ico 1 k, t i) + 2 * t k < L :=
  (prefix_bounds h hk).1.trans_lt (by norm_num [L])

theorem complement_lt (h : Cell t) (hk : k ∈ indices \ I) :
    B + (∑ i ∈ Ico 1 k \ I, t i) + 2 * t k < L := by
  obtain ⟨hk',hn⟩ := mem_sdiff.mp hk
  exact ((prefix_bounds h hk').2 hn).trans_lt (by norm_num [L])

/-- The fourth mark occurs once in the product and twice more in the last test. -/
theorem full_bounds (h : Cell t) :
    (∑ i ∈ indices, t i) + 2 * t 4 ≤ 0.5560955 ∧
    B + (∑ i ∈ indices \ I, t i) + 2 * t 4 ≤ 0.5560955 := by
  rw [show indices \ I = {2,3,4} by decide, show indices = {1,2,3,4} by decide]
  have h1 := h.first.2
  unfold B at h1
  norm_num [B]
  constructor <;> linarith only [h1,h.second,h.third,h.fourth]

theorem full_test (h : Cell t) :
    (∑ i ∈ indices, t i) + 2 * t 4 < L ∧
    B + (∑ i ∈ indices \ I, t i) + 2 * t 4 < L := by
  have hl : (0.5560955 : ℝ) < L := by norm_num [L]
  exact ⟨(full_bounds h).1.trans_lt hl, (full_bounds h).2.trans_lt hl⟩

/-- Square and level conditions with a fixed choice of the first mark. -/
structure Ranges (t : ℕ → ℝ) (lo cap : ℝ) : Prop where
  selected : (∑ i ∈ I, t i) ∈ Set.Icc lo B
  safe : cap ≤ level lo B
  ordinary : ∀ k ∈ indices, (∑ i ∈ Ico 1 k, t i) + 2 * t k < cap
  complementary : ∀ k ∈ indices \ I, B + (∑ i ∈ Ico 1 k \ I, t i) + 2 * t k < cap
  full : (∑ i ∈ indices, t i) + 2 * t 4 < cap
  residual : B + (∑ i ∈ indices \ I, t i) + 2 * t 4 < cap

theorem cell_ranges (h : Cell t) : Ranges t b L :=
  ⟨selected h, level_eq.ge, fun _ => prefix_lt h, fun _ => complement_lt h,
    (full_test h).1, (full_test h).2⟩

/-- Every closed subbox of all eight parent rows uses the same level. -/
theorem grid_ranges (h : (i,j) ∈ pairs) (ha : InBand i a) (hd : InBand j d)
    (hv : v ≤ 0.087033) (hr : r ≤ 0.03) : Ranges (marks a d v r) b L :=
  cell_ranges (grid_cell h ha hd hv hr)

/-- Exactly when the additional test on the selected mark is valid at a given cap. -/
theorem all_complements_iff (h : Cell t) {cap : ℝ} (hc : L ≤ cap) :
    (∀ k ∈ indices, B + (∑ i ∈ Ico 1 k \ I, t i) + 2 * t k < cap) ↔
      B + 2 * t 1 < cap := by
  constructor
  · intro hh
    simpa using hh 1 (by decide)
  · intro hx k hk
    by_cases h1 : k = 1
    · subst k
      simpa using hx
    exact (complement_lt h (mem_sdiff.mpr ⟨hk, by simpa [I] using h1⟩)).trans_le hc

/-- A per-row refinement satisfies even the extra test at the selected mark.
Only the two rows ending in band seven need the higher level. -/
theorem grid_all_indices (h : (i,j) ∈ pairs) (ha : InBand i a) (hd : InBand j d)
    (hv : v ≤ 0.087033) (hr : r ≤ 0.03) :
    Ranges (marks a d v r) (rowFloor j) (rowLevel j) ∧
    ∀ k ∈ indices, B + (∑ i ∈ Ico 1 k \ I, marks a d v r i) +
      2 * marks a d v r k < rowLevel j := by
  obtain ⟨hx,_,hlo,h1⟩ := parent_bounds h ha hd
  obtain ⟨he,hle⟩ := row_level j
  have hc := grid_cell h ha hd hv hr
  have hg := cell_ranges hc
  refine ⟨⟨?_, he.ge, fun k hk => (hg.ordinary k hk).trans_le hle,
    fun k hk => (hg.complementary k hk).trans_le hle,
    hg.full.trans_le hle, hg.residual.trans_le hle⟩, (all_complements_iff hc hle).mpr h1⟩
  rw [I, sum_singleton]
  exact ⟨hlo,hx.2⟩

/-- An interior point of row (6,7) rules out testing the selected index at the common cap. -/
theorem selected_obstruction :
    (6,7) ∈ pairs ∧ InBand 6 0.18 ∧ InBand 7 0.195 ∧
    L < B + 2 * marks 0.18 0.195 0.08 0.02 1 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;>
    norm_num [InBand, Set.mem_Icc, edge, Tables.edges, List.getD, L, B, marks, max_def]

/-- The rounded upper bound for the third mark slightly exceeds the exact
roughness cutoff. Sorting the last three sizes preserves the certificate. -/
theorem sorted_ranges (h : (i,j) ∈ pairs) (ha : InBand i a) (hd : InBand j d)
    (hv : v ≤ 0.087033) (hr : r ≤ 0.03) :
    let x := max a d
    let y := min a d
    let z := max v r
    let t := marks x (max y z) (min y z) (min v r)
    t 1 = x ∧ t 4 ≤ t 3 ∧ t 3 ≤ t 2 ∧ t 2 ≤ t 1 ∧ Ranges t b L := by
  obtain ⟨hx,hy,_⟩ := parent_bounds h ha hd
  have hz := max_le hv (hr.trans (by norm_num : (0.03 : ℝ) ≤ 0.087033))
  have hxy : max (min a d) (max v r) ≤ max a d :=
    max_le min_le_max (hz.trans ((by norm_num [b] : (0.087033 : ℝ) ≤ b).trans hx.1))
  have hsmall : min v r ≤ min a d := (min_le_right v r).trans
    (hr.trans ((by norm_num [Sift.ordinary] : (0.03 : ℝ) ≤ Sift.ordinary).trans hy.1))
  refine ⟨max_eq_left hxy, le_min hsmall min_le_max, ?_, min_le_max, cell_ranges ?_⟩
  · change min (min a d) (max v r) ≤ min (max a d) (max (min a d) (max v r))
    rw [min_eq_right hxy]
    exact min_le_max
  · constructor
    · simpa only [marks, max_eq_left hxy] using hx
    · simp only [marks, min_eq_right hxy]
      exact max_le hy.2 (hz.trans (by norm_num))
    · exact (min_le_right _ _).trans hz
    · exact (min_le_right _ _).trans hr

private theorem size_lt {N p q : ℕ} (hp : p ∈ primes N) (hq : q ∈ primes N)
    (hpq : p < q) : V04.size N p < V04.size N q := by
  have hN := (mem_filter.mp hq).2.one_lt.trans (mem_range.mp (mem_filter.mp hq).1)
  unfold V04.size
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (by exact_mod_cast (mem_filter.mp hp).2.pos) (by exact_mod_cast hpq))
    (Real.log_pos (by exact_mod_cast hN))

/-- In the original Buchstab bands the order is strict, even for equal
labels, since a diagonal pair uses two different primes. -/
theorem prime_ranges {N p q u l : ℕ} {lo cut : ℝ} (h : (i,j) ∈ pairs)
    (hp : p ∈ primes N) (hq : q ∈ primes N) (hne : p ≠ q)
    (hi : Tables.level N p = i) (hj : Tables.level N q = j)
    (ha : Sift.ordinary ≤ V04.size N p) (hd : Sift.ordinary ≤ V04.size N q)
    (hu : u ∈ V04.band N lo Sift.ordinary) (hl : l ∈ V04.band N cut (V04.size N u))
    (hr : V04.size N l ≤ 0.03) :
    let t := marks (V04.size N p) (V04.size N q) (V04.size N u) (V04.size N l)
    Ranges t b L ∧ t 4 < t 3 ∧ t 3 < t 2 ∧ t 2 < t 1 := by
  obtain ⟨hi',_,hj'⟩ := labels h
  have hv := (V04.mem_band.mp hu).2.2.2
  refine ⟨grid_ranges h (band_of_level (by omega) hi ha) (band_of_level (by omega) hj hd)
    (hv.le.trans (by norm_num [Sift.ordinary])) hr, (V04.mem_band.mp hl).2.2.2,
    hv.trans_le (le_min ha hd), ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (min_le_left _ _).trans_lt ((size_lt hp hq hlt).trans_le (le_max_right _ _))
  · exact (min_le_right _ _).trans_lt ((size_lt hq hp hlt).trans_le (le_max_left _ _))

end Article169.Range52
