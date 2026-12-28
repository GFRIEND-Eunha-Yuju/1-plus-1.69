import Gap101

/-! Disjoint word counts for the actual low third rank.  Use the
mandatory tariff at the left edge of level 15 before capping a row. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A102N17
open Real Finset Tables
open A99N02 (Triple triples label shift weight)
open A99N14 (basic dust)
open A101N17 (word tariff)
open Gap101 (low paying pairs)
open Rank101 (lower last available)
open private Article169.BE12.words Article169.BE12.mem_words from Route56.E12
variable {N : ℕ} {t : Triple}

def key (N : ℕ) (t : Triple) := word (label N t)
def base (s : List ℕ) := basic s + dust s
def minimum (s : List ℕ) : ℕ := if s = [15] ∨ s = [15,15] then 7924528 else 0
def ceiling (s : List ℕ) := base s - minimum s

/-- The three nested counts encode the increments of the actual tariff. -/
def band (N : ℕ) (t : Triple) (j : ℕ) :=
  (U18.band N (N - shift N t) 0 j).card
def fee (N : ℕ) (t : Triple) :=
  band N t 1 * 5660377 + band N t 5 * 2264151 + band N t 19 * 7924528
def unitsLeft (N : ℕ) (t : Triple) := base (key N t) - fee N t

lemma sub_rest (hn : threshold ≤ N) : low N ⊆ A101N17.rest N := by
  rw [← Gap101.region_eq hn]
  exact sdiff_subset

lemma charge_eq (ht : t ∈ triples N) :
    tariff (label N t) = (fee N t : ℝ) / 10^7 := by
  rw [← A101N17.tariff_eq ht,V19.pay_eq_three,fee,band,band,band]
  push_cast
  rfl

theorem exact_units (ht : t ∈ triples N) :
    weight (label N t) = (unitsLeft N t:ℝ) / 10^7 := by
  rw [A101N17.price ht,charge_eq ht]
  change max ((base (key N t):ℝ)/10^7 - (fee N t:ℝ)/10^7) 0 =
    (↑(base (key N t) - fee N t):ℝ) / 10^7
  by_cases h : fee N t ≤ base (key N t)
  · rw [Nat.cast_sub h,sub_div,max_eq_left]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div,max_eq_right]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge h)) (by norm_num))

lemma level_lt {q : ℕ} (h : log q / log N < U18.endpoint 0) : level N q < 15 := by
  have he : ∀ i ∈ range 24, 14 ≤ i → (1051/4000:ℚ) ≤ edges.getD (i+1) 0 := by
    decide +kernel
  have hs : ((range 24).filter fun i ↦ (edges.getD (i+1) 0:ℝ) ≤ log q / log N) ⊆ range 14 := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    apply mem_range.mpr
    by_contra! hh
    have hl := Rat.cast_le (K:=ℝ) |>.mpr (he i hi hh)
    push_cast at hl
    rw [show U18.endpoint 0 = 0.26275 by norm_num [U18.endpoint,Pricing.cuts,List.getD]] at h
    linarith only [h,hl,hu]
  exact lt_of_le_of_lt (card_le_card hs) (by simp)

lemma first_mem (ht : t ∈ low N) : level N t.1 ∈ key N t := by
  have hl : log t.1 / log N < 0.28 := (mem_filter.mp ht).2
  have hx := A101N17.below (lt_trans hl (by norm_num : (0.28:ℝ) < 0.2945))
  exact List.mem_filter.mpr ⟨(List.mem_insertionSort (· ≤ ·)).mpr
    (List.mem_cons_self),decide_eq_true hx⟩

lemma charged (ht : t ∈ low N) (hs : key N t = [15] ∨ key N t = [15,15]) :
    1 ≤ band N t 19 := by
  have hm := first_mem ht
  have hl : U18.endpoint 0 ≤ log t.1 / log N := by
    by_contra! h
    have hu := level_lt h
    rcases hs with hs|hs <;> rw [hs] at hm <;> simp at hm <;> omega
  have hu : log t.1 / log N < 0.28 := (mem_filter.mp ht).2
  have hh : (0.28:ℝ) < U18.endpoint 19 := by norm_num [U18.endpoint,Pricing.cuts,List.getD]
  apply card_pos.mpr
  refine ⟨t.1,mem_filter.mpr ⟨?_,hl,hu.trans hh⟩⟩
  obtain ⟨a,b,c⟩ := t
  obtain ⟨_,hf,he⟩ := A99N02.recover (mem_filter.mp ht).1
  rw [he]
  exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf])

theorem floor_fee (ht : t ∈ low N) : minimum (key N t) ≤ fee N t := by
  unfold minimum
  split
  · have h := charged ht (by assumption)
    unfold fee
    omega
  exact Nat.zero_le _

lemma units_le (ht : t ∈ low N) : unitsLeft N t ≤ ceiling (key N t) :=
  Nat.sub_le_sub_left (floor_fee ht) _

open private Article169.R66A17.pool_of_live from R66A17

lemma angle15 {q : ℕ} (hl : U18.endpoint 0 ≤ log q / log N)
    (hu : log q / log N < U18.endpoint 19) : level N q = 15 := by
  have he : ∀ i ∈ range 15, edges.getD (i+1) 0 ≤ (1051/4000:ℚ) := by decide +kernel
  have hs : range 15 ⊆ ((range 24).filter fun i ↦ (edges.getD (i+1) 0:ℝ) ≤ log q / log N) := by
    intro i hi
    refine mem_filter.mpr ⟨range_mono (by decide : 15 ≤ 24) hi,?_⟩
    have hh := Rat.cast_le (K:=ℝ) |>.mpr (he i hi)
    push_cast at hh
    rw [show U18.endpoint 0 = 0.26275 by norm_num [U18.endpoint,Pricing.cuts,List.getD]] at hl
    linarith only [hh,hl]
  have hh : 15 ≤ level N q := by simpa only [card_range,level] using card_le_card hs
  have h := A101N17.below (hu.trans (by norm_num [U18.endpoint,Pricing.cuts,List.getD] :
      U18.endpoint 19 < 0.2945))
  omega

lemma nested (N : ℕ) (t : Triple) :
    band N t 1 ≤ band N t 5 ∧ band N t 5 ≤ band N t 19 := by
  have hh {i j : ℕ} (h : U18.endpoint i ≤ U18.endpoint j) : band N t i ≤ band N t j := by
    refine card_le_card fun q hq ↦ ?_
    obtain ⟨hm,hl,hu⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hm,hl,lt_of_lt_of_le hu h⟩
  exact ⟨hh (by norm_num [U18.endpoint,Pricing.cuts,List.getD]),
    hh (by norm_num [U18.endpoint,Pricing.cuts,List.getD])⟩

theorem slots (hn : threshold ≤ N) (ht : t ∈ triples N) :
    band N t 19 ≤ (key N t).count 15 := by
  have hp := (mem_filter.mp (A101N17.rank_mem ht)).1
  have hv : shift N t ∈ V20.survivors N := by
    rw [R55.survivors_eq hn]
    exact R55.live_subset hn hp
  rw [key,← A101N17.low_eq ht,← BN01.band_card hv (by decide : 15 < 16)]
  refine card_le_card fun q hq ↦ ?_
  obtain ⟨hf,hl,hu⟩ := mem_filter.mp hq
  have hq := angle15 hl hu
  have hd := Nat.dvd_of_mem_primeFactors hf
  have hr := (mem_filter.mp hp).2.1
  have he := (F09.level_iff_late hn hr hf).mp (by omega)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨he,
    F11.not_dvd_of_hit (Article169.R66A17.pool_of_live hp) (Nat.prime_of_mem_primeFactors hf) hd⟩,
    hq⟩,hd⟩

def words := Article169.BE12.words 16 1 ++ Article169.BE12.words 16 2

theorem word_mem (hn : threshold ≤ N) (ht : t ∈ low N) : key N t ∈ words := by
  have hu := (mem_filter.mp ht).1
  have hh := A101N17.nonempty (sub_rest hn ht)
  rw [key,← A101N17.low_eq hu]
  rw [← A101N17.low_eq hu] at hh
  let s := V20.low N (N - shift N t)
  have hl : s.length ≤ 2 := A100N14.support hn (A101N17.rank_mem hu)
  have hp : 0 < s.length := List.length_pos_iff.mpr hh
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ h ↦ of_decide_eq_true (List.mem_filter.mp h).2
  have he : s.length = 1 ∨ s.length = 2 := by omega
  apply List.mem_append.mpr
  rcases he with h | h
  · exact Or.inl (Article169.BE12.mem_words (by decide) hs h hb)
  · exact Or.inr (Article169.BE12.mem_words (by decide) hs h hb)

def bounds (s : List ℕ) : Prop :=
  ceiling s ≤ 140377359 ∧ (s.length = 2 → ceiling s ≤ 108679246) ∧
  (s ≠ [15] → ceiling s ≤ 117735849) ∧
  (s.length = 2 → s ≠ [15,15] → ceiling s ≤ 86037736) ∧
  (s.length = 2 → 15 ∉ s → ceiling s ≤ 55471698)

instance boundsDec (s : List ℕ) : Decidable (bounds s) := by unfold bounds; infer_instance

theorem table : words.all (fun s ↦ decide (bounds s)) = true := by decide +kernel

/-- The non-negligible class needs only the two end-band counts. -/
def substantial (s : List ℕ) (a c : ℕ) : Bool :=
  A101N17.mainWord s && decide ((s = [1,15] → c = 0) ∧ (s = [2,15] → a = 0))

def penny (s : List ℕ) (a b c : ℕ) : Bool :=
  A101N17.roundWord s || decide ((s = [1,15] ∧ 0 < c ∧ b = 0) ∨ (s = [2,15] ∧ 0 < a))

def step (s : List ℕ) (a b c : ℕ) : Prop :=
  let u := base s - (a * 5660377 + b * 2264151 + c * 7924528)
  (u ≤ 1 ∨ 2830189 ≤ u) ∧ (u = 1 → 0 < A100N14.hits s + s.count 2) ∧
  (1 < u ↔ substantial s a c = true) ∧ (u = 1 ↔ penny s a b c = true)

instance stepDec (s : List ℕ) (a b c : ℕ) : Decidable (step s a b c) := by
  unfold step
  dsimp only
  infer_instance

theorem jumps : words.all (fun s ↦ (List.range (s.count 15 + 1)).all fun c ↦
    (List.range (c+1)).all fun b ↦ (List.range (b+1)).all fun a ↦ decide (step s a b c)) = true := by
  decide +kernel

theorem discrete (hn : threshold ≤ N) (ht : t ∈ low N) :
    (unitsLeft N t ≤ 1 ∨ 2830189 ≤ unitsLeft N t) ∧
    (unitsLeft N t = 1 → 0 < A100N14.hits (key N t) + (key N t).count 2) ∧
    (1 < unitsLeft N t ↔ substantial (key N t) (band N t 1) (band N t 19) = true) ∧
    (unitsLeft N t = 1 ↔ penny (key N t) (band N t 1) (band N t 5) (band N t 19) = true) := by
  obtain ⟨ha,hb⟩ := nested N t
  have h := List.all_eq_true.mp jumps _ (word_mem hn ht)
  have hc := List.all_eq_true.mp h _ (List.mem_range.mpr
    (Nat.lt_succ_of_le (slots hn (mem_filter.mp ht).1)))
  have hh := List.all_eq_true.mp hc _ (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  exact of_decide_eq_true (List.all_eq_true.mp hh _ (List.mem_range.mpr (Nat.lt_succ_of_le ha)))

def main (N : ℕ) := (low N).filter fun t ↦
  substantial (key N t) (band N t 1) (band N t 19)
def tiny (N : ℕ) := (low N).filter fun t ↦
  penny (key N t) (band N t 1) (band N t 5) (band N t 19)

theorem main_iff (hn : threshold ≤ N) :
    t ∈ main N ↔ t ∈ low N ∧ 1 < unitsLeft N t := by
  rw [main,mem_filter]
  exact and_congr_right fun ht ↦ (discrete hn ht).2.2.1.symm

theorem tiny_iff (hn : threshold ≤ N) :
    t ∈ tiny N ↔ t ∈ low N ∧ unitsLeft N t = 1 := by
  rw [tiny,mem_filter]
  exact and_congr_right fun ht ↦ (discrete hn ht).2.2.2.symm

theorem paying_iff :
    t ∈ paying N ↔ t ∈ low N ∧ 0 < unitsLeft N t := by
  rw [paying,mem_filter]
  refine and_congr_right fun ht ↦ ?_
  rw [exact_units (mem_filter.mp ht).1]
  simp [Nat.pos_iff_ne_zero]

theorem partition (hn : threshold ≤ N) :
    paying N = main N ∪ tiny N ∧ Disjoint (main N) (tiny N) := by
  constructor
  · ext t
    rw [paying_iff,mem_union,main_iff hn,tiny_iff hn]
    by_cases h : t ∈ low N <;> simp only [h,true_and,false_and,or_self]
    omega
  · exact disjoint_left.mpr fun t hm ht ↦
      ((main_iff hn).mp hm).2.ne ((tiny_iff hn).mp ht).2.symm

lemma scale {a b : ℕ} (h : a ≤ b) :
    (a:ℝ)/10^7 ≤ (b:ℝ)/10^7 :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

lemma word_bounds (hn : threshold ≤ N) (ht : t ∈ low N) :
    bounds (key N t) :=
  of_decide_eq_true (List.all_eq_true.mp table _ (word_mem hn ht))

theorem low_cap (hn : threshold ≤ N) (ht : t ∈ low N) :
    weight (label N t) ≤ 14.0377359 ∧
    ((key N t).length = 2 → weight (label N t) ≤ 10.8679246) ∧
    (key N t ≠ [15] → weight (label N t) ≤ 11.7735849) ∧
    ((key N t).length = 2 → key N t ≠ [15,15] → weight (label N t) ≤ 8.6037736) ∧
    ((key N t).length = 2 → 15 ∉ key N t → weight (label N t) ≤ 5.5471698) := by
  rw [exact_units (mem_filter.mp ht).1]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := word_bounds hn ht
  have hu := units_le ht
  exact ⟨(scale (hu.trans h₁)).trans (by norm_num),fun h ↦
    (scale (hu.trans (h₂ h))).trans (by norm_num),fun h ↦
    (scale (hu.trans (h₃ h))).trans (by norm_num),fun h g ↦
    (scale (hu.trans (h₄ h g))).trans (by norm_num),fun h g ↦
    (scale (hu.trans (h₅ h g))).trans (by norm_num)⟩

theorem main_floor (hn : threshold ≤ N) (ht : t ∈ main N) :
    0.2830189 ≤ weight (label N t) := by
  obtain ⟨hl,hu⟩ := (main_iff hn).mp ht
  rw [exact_units (mem_filter.mp hl).1]
  exact le_trans (by norm_num) (scale ((discrete hn hl).1.resolve_left hu.not_ge))

theorem tiny_price (hn : threshold ≤ N) (ht : t ∈ tiny N) :
    weight (label N t) = 1e-7 := by
  obtain ⟨hl,hu⟩ := (tiny_iff hn).mp ht
  rw [exact_units (mem_filter.mp hl).1,hu]
  norm_num

lemma lower_eq (hn : threshold ≤ N) :
    lower N = ∑ t ∈ paying N, weight (label N t) := by
  unfold lower A101N01.rest
  rw [Gap101.region_eq hn]
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht hx
  exact not_not.mp fun hh ↦ hx (mem_filter.mpr ⟨ht,hh⟩)

theorem split (hn : threshold ≤ N) :
    lower N = (∑ t ∈ main N, weight (label N t)) + (tiny N).card * (1e-7:ℝ) := by
  rw [lower_eq hn,(partition hn).1,sum_union (partition hn).2,
    sum_congr (s₁:=tiny N) rfl (fun t ht ↦ tiny_price hn ht),sum_const,nsmul_eq_mul]

/-- Fixed catalogue, independent of the value of N. -/
def book := (words.filter A101N17.mainWord).toFinset

theorem catalogue :
    book.card = 57 ∧ (book.filter fun s ↦ s.length = 2).card = 41 := by
  decide +kernel

def row (N : ℕ) (s : List ℕ) := (main N).filter fun t ↦ key N t = s
def rate (s : List ℕ) := (ceiling s:ℝ) / 10^7
def mainCost (N : ℕ) := ∑ s ∈ book, (row N s).card * rate s
def bill (N : ℕ) := mainCost N + (tiny N).card * (1e-7:ℝ)

lemma in_book (hn : threshold ≤ N) (ht : t ∈ main N) : key N t ∈ book := by
  obtain ⟨hl,hu⟩ := mem_filter.mp ht
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨word_mem hn hl,(Bool.and_eq_true _ _).mp hu |>.1⟩)

theorem row_disjoint (N : ℕ) {s u : List ℕ} (hne : s ≠ u) :
    Disjoint (row N s) (row N u) :=
  disjoint_left.mpr fun _ hs hu ↦ hne ((mem_filter.mp hs).2.symm.trans (mem_filter.mp hu).2)

theorem row_count (hn : threshold ≤ N) :
    (∑ s ∈ book, (row N s).card) + (tiny N).card = (paying N).card := by
  have hc : (∑ s ∈ book, (row N s).card) = (main N).card := by
    simpa [row] using sum_fiberwise_of_maps_to (s:=main N) (t:=book) (g:=key N)
      (fun _ ht ↦ in_book hn ht) (fun _ ↦ (1:ℕ))
  rw [hc,(partition hn).1,card_union_of_disjoint (partition hn).2]

theorem total (hn : threshold ≤ N) :
    mainCost N = ∑ t ∈ main N, rate (key N t) := by
  unfold mainCost
  rw [← sum_fiberwise_of_maps_to (s:=main N) (t:=book) (g:=key N)
      (fun _ ht ↦ in_book hn ht) (fun t ↦ rate (key N t))]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ ht ↦ congrArg rate (mem_filter.mp ht).2.symm

theorem low_price (hn : threshold ≤ N) : lower N ≤ bill N := by
  rw [split hn,bill,total hn]
  apply add_le_add_left
  refine sum_le_sum fun t ht ↦ ?_
  have hl := ((main_iff hn).mp ht).1
  rw [exact_units (mem_filter.mp hl).1]
  exact scale (units_le hl)

def old (s : List ℕ) := (14.8301887:ℝ) - (if s.length = 2 then 3.1698113 else 0)

theorem old_eq (N : ℕ) : Gap101.bill N = ∑ t ∈ paying N, old (key N t) := by
  unfold Gap101.bill pairs old key
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  ring

lemma row_saving (hn : threshold ≤ N) (ht : t ∈ low N) :
    rate (key N t) + 0.7924528 ≤ old (key N t) := by
  obtain ⟨h₁,h₂,_⟩ := word_bounds hn ht
  unfold rate old
  split
  · have hh := scale (h₂ (by assumption))
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh]
  have hh := scale h₁
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem saving (hn : threshold ≤ N) :
    bill N + 0.7924528 * (paying N).card + 10.8679245 * (tiny N).card ≤ Gap101.bill N := by
  have hm := sum_le_sum (s:=main N) fun t ht ↦ row_saving hn ((main_iff hn).mp ht).1
  have hh : (∑ _t ∈ tiny N, (11.6603774:ℝ)) ≤ ∑ t ∈ tiny N, old (key N t) := by
    refine sum_le_sum fun t _ ↦ ?_
    unfold old
    split <;> norm_num
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hm
  rw [sum_const,nsmul_eq_mul] at hh
  rw [bill,total hn,old_eq,(partition hn).1,card_union_of_disjoint (partition hn).2,
    Nat.cast_add,sum_union (partition hn).2]
  linarith only [hm,hh]

/-- Each omitted penny needs at least one of the four band incidences.
Do not let any of the 57 principal words use that incidence again. -/
def visits (s : List ℕ) := A100N14.hits s + s.count 2
def used (N : ℕ) := ∑ s ∈ book, (row N s).card * (visits s:ℝ)
def supply (N : ℕ) := A100N14.bands N + J12a.bandCount N 2

theorem used_eq (hn : threshold ≤ N) :
    used N = ∑ t ∈ main N, (visits (key N t):ℝ) := by
  unfold used
  rw [← sum_fiberwise_of_maps_to (s:=main N) (t:=book) (g:=key N)
      (fun _ ht ↦ in_book hn ht) (fun t ↦ (visits (key N t):ℝ))]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ ht ↦ congrArg (fun y ↦ (visits y:ℝ)) (mem_filter.mp ht).2.symm

lemma inventory (hn : threshold ≤ N) :
    (∑ t ∈ paying N, (visits (key N t):ℝ)) ≤ supply N := by
  have hu : paying N ⊆ triples N := fun _ ht ↦
    (mem_filter.mp (mem_filter.mp ht).1).1
  have hs : (paying N).image (shift N) ⊆ V20.survivors N := by
    rw [R55.survivors_eq hn]
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact R55.live_subset hn (mem_filter.mp (A101N17.rank_mem (hu ht))).1
  rw [supply,A100N14.count_eq,BL14.bandCount_eq,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [sum_image (A99N02.unique.mono hu)]
    refine le_of_eq (sum_congr rfl fun t ht ↦ ?_)
    have hv := hs (mem_image_of_mem (shift N) ht)
    simp only [BL14.hits,sum_boole,BN01.band_card hv (by decide : 2 < 16),
      A101N17.low_eq (hu ht),key,visits,Nat.cast_add]
  intro p hp _
  simp only [BL14.hits,sum_boole]
  positivity

theorem remaining (hn : threshold ≤ N) :
    ((tiny N).card:ℝ) + used N ≤ supply N := by
  refine le_trans ?_ (inventory hn)
  rw [used_eq hn,(partition hn).1,sum_union (partition hn).2,add_comm]
  apply add_le_add le_rfl
  rw [← mul_one ((tiny N).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht ↦ ?_
  obtain ⟨hl,he⟩ := (tiny_iff hn).mp ht
  exact_mod_cast (show 1 ≤ visits (key N t) from (discrete hn hl).2.1 he)

theorem supply_bound (hn : threshold ≤ N) (he : Even N) :
    supply N ≤ 5.179147361449 * H N + 12 * Charge55.totalErr N := by
  unfold supply
  linarith only [A100N14.bands_upper hn he,A101N17.band_two hn he]

/-- Paid words are the only actual low triples involved in this bound.
The penny class has been absorbed by independent band counts. -/
theorem no_tiny (hn : threshold ≤ N) :
    lower N ≤ mainCost N + (supply N - used N) * 1e-7 := by
  have h := low_price hn
  unfold bill at h
  linarith only [h,remaining hn]

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    lower N ≤ (∑ s ∈ book, (row N s).card * (rate s - (visits s:ℝ) * 1e-7)) +
      5.179147361449e-7 * H N + 1.2e-6 * Charge55.totalErr N := by
  have h := no_tiny hn
  unfold mainCost used at h
  simp_rw [mul_sub,← mul_assoc]
  rw [sum_sub_distrib,← sum_mul]
  linarith only [h,supply_bound hn he]

/-- One extra discount per principal triple, with priority to the larger
one. Test slot counts only, without looking at the actual residual. -/
def strong (N : ℕ) (t : Triple) : Prop :=
  0 < band N t 1 ∨ 2 ≤ band N t 19 ∨ (minimum (key N t) = 0 ∧ 0 < band N t 19)
def deep (N : ℕ) := (main N).filter (strong N)
def mild (N : ℕ) := (main N).filter fun t ↦ ¬ strong N t ∧ 0 < band N t 5
def credit (N : ℕ) := (deep N).card * (0.7924528:ℝ) + (mild N).card * (0.2264151:ℝ)

theorem separate (N : ℕ) : Disjoint (deep N) (mild N) :=
  disjoint_left.mpr fun _ hd hm ↦ (mem_filter.mp hm).2.1 (mem_filter.mp hd).2

def extra (N : ℕ) (t : Triple) : ℕ := by
  classical
  exact if strong N t then 7924528 else if 0 < band N t 5 then 2264151 else 0

lemma extra_le (ht : t ∈ low N) : minimum (key N t) + extra N t ≤ fee N t := by
  obtain ⟨ha,hb⟩ := nested N t
  have hm : minimum (key N t) ≤ 7924528 := by unfold minimum; split <;> simp
  rw [extra]
  split
  · rename_i h
    unfold fee
    rcases h with h|h|⟨h₁,h₂⟩ <;> omega
  split
  · unfold fee
    omega
  exact (Nat.add_zero _).trans_le (floor_fee ht)

lemma price_le (hn : threshold ≤ N) (ht : t ∈ main N) :
    weight (label N t) + (extra N t:ℝ)/10^7 ≤ rate (key N t) := by
  obtain ⟨hl,hu⟩ := (main_iff hn).mp ht
  have he := extra_le hl
  have hv : unitsLeft N t + extra N t ≤ ceiling (key N t) := by
    unfold unitsLeft at hu ⊢
    unfold ceiling
    omega
  rw [exact_units (mem_filter.mp hl).1,← add_div,← Nat.cast_add]
  exact scale hv

theorem credit_eq (N : ℕ) :
    credit N = ∑ t ∈ main N, (extra N t:ℝ) / 10^7 := by
  unfold credit deep mild
  rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases hs : strong N t
  · norm_num [extra,hs]
  by_cases hh : 0 < band N t 5 <;> norm_num [extra,hs,hh]

theorem discount (hn : threshold ≤ N) : lower N + credit N ≤ bill N := by
  have h := sum_le_sum (s:=main N) fun t ht ↦ price_le hn ht
  rw [sum_add_distrib] at h
  rw [split hn,bill,total hn,credit_eq]
  linarith only [h]

/-- Two interfaces, one using the exact count of pennies and the other
using only principal low rows and ordinary band counts. -/
def tally (N : ℕ) := bill N - credit N
def rowsOnly (N : ℕ) := mainCost N + (supply N - used N) * 1e-7 - credit N

theorem estimates (hn : threshold ≤ N) :
    lower N ≤ tally N ∧ tally N ≤ rowsOnly N ∧
    tally N + 0.7924528 * (paying N).card + 10.8679245 * (tiny N).card + credit N ≤
      Gap101.bill N := by
  unfold tally rowsOnly
  refine ⟨le_sub_iff_add_le.mpr (discount hn),?_,?_⟩
  · unfold bill
    linarith only [remaining hn]
  linarith only [saving hn]

theorem improved (hn : threshold ≤ N) (hp : (paying N).Nonempty) :
    tally N < Gap101.bill N := by
  have hh : (0:ℝ) < (paying N).card := Nat.cast_pos.mpr (card_pos.mpr hp)
  have hc : 0 ≤ credit N := by unfold credit; positivity
  linarith only [hh,hc,(estimates hn).2.2,Nat.cast_nonneg (α:=ℝ) (tiny N).card]

def adjusted (s : List ℕ) := rate s - (visits s:ℝ) * 1e-7

theorem nonnegative {s : List ℕ} (hs : s ∈ book) : 0 ≤ adjusted s := by
  have hc : (words.filter A101N17.mainWord).all (fun u ↦ decide (visits u ≤ ceiling u)) =
      true := by decide +kernel
  have hh := of_decide_eq_true (List.all_eq_true.mp hc s (List.mem_toFinset.mp hs))
  unfold adjusted rate
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr hh]

theorem adjusted_eq (N : ℕ) :
    rowsOnly N = (∑ s ∈ book, (row N s).card * adjusted s) + supply N * 1e-7 - credit N := by
  unfold rowsOnly mainCost used adjusted
  simp_rw [mul_sub,← mul_assoc]
  rw [sum_sub_distrib,← sum_mul]
  ring

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (available N - tally N - last N) / 18 <
      (D b170 N:ℝ) := by
  linarith only [Rank101.margin hn he,(estimates hn).1]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    available N + credit N < mainCost N + (tiny N).card * (1e-7:ℝ) + last N ∧
    available N + credit N < (∑ s ∈ book, (row N s).card * adjusted s) +
      supply N * 1e-7 + last N := by
  have hh : available N < tally N + last N := by linarith only [margin hn he,h]
  have hu := (estimates hn).2.1
  rw [adjusted_eq] at hu
  refine ⟨?_,by linarith only [hh,hu]⟩
  unfold tally bill at hh
  linarith only [hh]

theorem forced_zero (hn : threshold ≤ N) (he : Even N) (h : D b170 N = 0) :
    available N + 18 * (3439258/10^12) * H N + credit N <
      mainCost N + (tiny N).card * (1e-7:ℝ) + last N := by
  have hu := margin hn he
  rw [h,Nat.cast_zero] at hu
  unfold tally bill at hu
  linarith only [hu]

/-- Plug in independent upper estimates for the 57 disjoint low rows.
No penny count or weight hypothesis is required. -/
theorem of_rows (hn : threshold ≤ N) (he : Even N) (u : List ℕ → ℝ)
    (hc : ∀ s ∈ book, ((row N s).card:ℝ) ≤ u s)
    (hb : (∑ s ∈ book, u s * adjusted s) + supply N * 1e-7 + last N ≤
      available N + credit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hu := sum_le_sum (s:=book) fun s hs ↦
    mul_le_mul_of_nonneg_right (hc s hs) (nonnegative hs)
  by_contra! hh
  linarith only [hu,hb,(forced hn he hh).2]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    tally N + last N ≤ available N) : Statement312 := by
  intro N he hn
  linarith only [margin hn he,h N he hn]

#print axioms exact_units
#print axioms floor_fee
#print axioms slots
#print axioms table
#print axioms jumps
#print axioms discrete
#print axioms partition
#print axioms low_cap
#print axioms main_floor
#print axioms tiny_price
#print axioms split
#print axioms catalogue
#print axioms row_count
#print axioms row_disjoint
#print axioms low_price
#print axioms saving
#print axioms remaining
#print axioms no_tiny
#print axioms analytic
#print axioms separate
#print axioms discount
#print axioms estimates
#print axioms improved
#print axioms nonnegative
#print axioms adjusted_eq
#print axioms margin
#print axioms forced
#print axioms forced_zero
#print axioms of_rows
#print axioms article

end Article169.A102N17
