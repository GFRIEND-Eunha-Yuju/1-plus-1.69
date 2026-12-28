import A92N18
import R70A11

/-! Slot 18 of Credit65.Groups. Charge all incidences on its exact half-open
interval. Keep both the rejected incidences and the unused part of the BV sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A93N13
open Finset Real Sift V04 Charge55 GoldbachBelowTwo.Sieve
open R70A12 (wide)
open C89N02 (term splitBand)
variable {N : ℕ}

def lo : ℝ := 514048237 / 1838400000
def hi : ℝ := 514960256 / 1838400000

/-- Rejected incidences in slot 18, including their full multiplicity. -/
def rejected (N : ℕ) : ℝ :=
  ∑ q ∈ band N lo hi, (((V20.survivors N).filter fun p ↦
    q ∣ N-p ∧ (p ∉ Exceptions.clean N ∨ Two (N-p))).card : ℝ)

theorem rejected_nonneg (N : ℕ) : 0 ≤ rejected N :=
  sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Difference of two identities. No subtraction of upper estimates. -/
theorem slot_exact (N : ℕ) :
    Top.feeAP N 18 + 0.7924528 * rejected N =
      0.7924528 * ∑ q ∈ band N lo hi, S14.count N q := by
  have hl : U18.endpoint 18 = lo := by
    rw [U18.endpoint,show Pricing.cuts.getD 18 0 = 514048237 from rfl,Nat.cast_ofNat]
    rfl
  have hu : U18.endpoint 19 = hi := by
    rw [U18.endpoint,show Pricing.cuts.getD 19 0 = 514960256 from rfl,Nat.cast_ofNat]
    rfl
  have h₁ := R70A11.exact_prefix N 18
  have h₂ := R70A11.exact_prefix N 19
  have hs := splitBand (by norm_num [R66A17.lo,lo] : R66A17.lo ≤ lo)
    (by norm_num [lo,hi] : lo ≤ hi) N
  rw [V19.prefixAP_eq N _ (by decide : 18 ≤ 20),R70A11.excluded,hl] at h₁
  rw [V19.prefixAP_eq N _ (by decide : 19 ≤ 20),sum_range_succ _ 18,
    R70A11.excluded,hu,hs,hs] at h₂
  rw [Top.feeAP,show Tables.penalties.getD 18 0 = 7924528 from rfl,Nat.cast_ofNat]
  unfold rejected
  linarith only [h₁,h₂]

private def node (i : ℕ) : ℚ := (514048237 + 912019 * (i:ℚ) / 16) / 1838400000

private def value (i : ℕ) : ℚ :=
  let a := node i
  let b := node (i+1)
  (3.56214483598342 / 11.49) / ((0.499899999999-a)*(0.499899999999-b)) *
    (b-a+1/10^28 - (a+b-0.499899999999) * (2*((b-a)/(b+a)) - 2/10^12) +
      0.02 * (2*((b-a)/(b+a))^3 / (1-((b-a)/(b+a))^2) + 3/10^12))

private theorem partial_grid (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 16) :
    (∑ q ∈ band N lo (node n), term N q) ≤ ((∑ i ∈ range n, value i : ℚ) : ℝ) := by
  induction n with
  | zero =>
    have hz : ((node 0:ℚ):ℝ) = lo := by norm_num [node,lo]
    simp [hz,band]
  | succ n ih =>
    have hh : (n:ℝ) + 1 ≤ 16 := by exact_mod_cast h
    have h0 : lo ≤ (node n:ℝ) := by
      unfold node lo
      push_cast
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (node n:ℝ) ≤ (node (n+1):ℝ) := by unfold node; push_cast; linarith
    have h2 : (node (n+1):ℝ) ≤ 1/3 := by unfold node; push_cast; linarith only [hh]
    rw [splitBand h0 h1,sum_range_succ,Rat.cast_add]
    refine add_le_add (ih (by omega)) ?_
    have hc := A92N18.cell hn (le_trans (by norm_num [lo] : 0.24125 ≤ lo) h0) h1 h2
    unfold value
    dsimp only
    push_cast
    exact hc

private theorem numeric : (∑ i ∈ range 16, value i) ≤ 0.002497556490681502 := by
  decide +kernel

theorem grid (hn : threshold ≤ N) :
    (∑ q ∈ band N lo hi, term N q) ≤ 0.002497556490681502 := by
  have h := (partial_grid hn 16 le_rfl).trans ((Rat.cast_le (K:=ℝ)).mpr numeric)
  rw [show ((node 16:ℚ):ℝ) = hi by norm_num [node,hi]] at h
  push_cast at h
  exact h

/-- The complement of this slot in the full range of the distribution theorem. -/
def outside (N : ℕ) := ∑ q ∈ C89N02.marks N \ band N lo hi, excess N (wide N) q

theorem outside_nonneg (N : ℕ) : 0 ≤ outside N := sum_nonneg fun _ _ ↦ abs_nonneg _

theorem price : Angle.a 18 = 0.7924528 * 0.029004595636 := by
  norm_num [Angle.a,Tables.penalties,Angle.markerPrices,Angle.markerScale,List.getD]

open private Article169.R66A17.bounds from R66A17
open private Article169.R70A11.late from R70A11
open private Article169.R70A12.exact_factor Article169.R70A12.normalized_lower from R70A12

private theorem reciprocal (hn : threshold ≤ N) {a b : ℝ}
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    2 * ((b-a)/(b+a)) - 2/10^12 ≤ ∑ q ∈ band N a b, 1 / ((q:ℝ)-1) := by
  have ha' : 0.01 ≤ a := le_trans (by norm_num [lo]) ha
  have hb' : b ≤ 1 := hb.trans (by norm_num [hi])
  have h0 : 0 < a := by linarith only [ha']
  have h1 := h0.trans_le hab
  have ht := sum_range_le_log_div (div_nonneg (sub_nonneg.mpr hab) (by positivity : 0 ≤ b+a))
    ((div_lt_one (by positivity : 0 < b+a)).mpr (show b-a < b+a by linarith)) 1
  rw [show (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a by
    rw [div_eq_iff (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)) |>.ne')]
    field_simp
    ring] at ht
  norm_num only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at ht
  refine le_trans ?_ ((BD11.interval_lower hn ha' hab hb').trans ?_)
  · linarith only [ht]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ ↦
    div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (mem_filter.mp (mem_band.mp hq).1).2.one_le))
  intro q hq
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  obtain ⟨hp,hl,hu⟩ := Article169.R66A17.bounds hn hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hlt : (q:ℝ) < N := by
    apply (log_lt_log_iff (by exact_mod_cast hp.pos) (zero_lt_one.trans hN)).mp
    exact (div_lt_one (log_pos hN)).mp (hu.trans_le hb')
  exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hlt),hp⟩,hd,hl,hu⟩

private theorem lower_cell (hn : threshold ≤ N) {a b : ℝ}
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    3.5621447 / ((0.499899999999-a)*11.49) * (2*((b-a)/(b+a))-2/10^12) ≤
      ∑ q ∈ band N a b, term N q := by
  have hs : 0 < (0.499899999999-a)*11.49 := by
    unfold hi at hb
    linarith only [hab,hb]
  refine (mul_le_mul_of_nonneg_left (reciprocal hn ha hab hb)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 3.5621447) hs.le)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
  have hq' : q ∈ G19.late N :=
    Article169.R70A11.late hn (by norm_num [hi] : hi ≤ 0.281)
      (mem_band.mpr ⟨hp,hd,le_trans (by norm_num [lo,R66A17.lo]) (ha.trans hl),hu.trans_le hb⟩)
  rw [mul_one_div,term]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr
    (by exact_mod_cast (mem_filter.mp hp).2.one_le))
  unfold R70A12.mult wide
  rw [Article169.R70A12.exact_factor hn hq' (by norm_num)]
  have heps : 0 ≤ Mertens52.eps := by unfold Mertens52.eps; positivity
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) heps))
  unfold size at hu hl
  unfold hi at hb
  have h1 : 1 ≤ (0.499899999999 - log q / log N)*11.49 := by linarith only [hu,hb]
  have hx := Article169.R70A12.normalized_lower h1
  have hf := nonneg_of_mul_nonneg_right (le_trans (by norm_num) hx) (zero_lt_one.trans_le h1)
  rw [div_le_iff₀ hs,mul_comm]
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith only [hl]) hf)

private def lowerNode (i : ℕ) : ℚ :=
  (514048237 + 912019 * (i:ℚ) / 1024) / 1838400000

private def floorValue (i : ℕ) : ℚ :=
  let a := lowerNode i
  let b := lowerNode (i+1)
  3.5621447 / ((0.499899999999-a)*11.49) * (2*((b-a)/(b+a))-2/10^12)

private theorem lower_grid (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 1024) :
    ((∑ i ∈ range n, floorValue i : ℚ) : ℝ) ≤ ∑ q ∈ band N lo (lowerNode n), term N q := by
  induction n with
  | zero =>
    have hz : ((lowerNode 0:ℚ):ℝ) = lo := by norm_num [lowerNode,lo]
    simp [hz,band]
  | succ n ih =>
    have hh : (n:ℝ) + 1 ≤ 1024 := by exact_mod_cast h
    have h0 : lo ≤ (lowerNode n:ℝ) := by
      unfold lowerNode lo
      push_cast
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (lowerNode n:ℝ) ≤ (lowerNode (n+1):ℝ) := by unfold lowerNode; push_cast; linarith
    have h2 : (lowerNode (n+1):ℝ) ≤ hi := by unfold lowerNode hi; push_cast; linarith only [hh]
    rw [splitBand h0 h1,sum_range_succ,Rat.cast_add]
    refine add_le_add (ih (by omega)) ?_
    unfold floorValue
    dsimp only
    push_cast
    exact lower_cell hn h0 h1 h2

set_option maxHeartbeats 120000000 in
theorem grid_floor (hn : threshold ≤ N) :
    0.00249755073219022 ≤ ∑ q ∈ band N lo hi, term N q := by
  have hq : 0.00249755073219022 ≤ ∑ i ∈ range 1024, floorValue i := by decide +kernel
  have h := ((Rat.cast_le (K:=ℝ)).mpr hq).trans (lower_grid hn 1024 le_rfl)
  rw [show ((lowerNode 1024:ℚ):ℝ) = hi by norm_num [lowerNode,hi]] at h
  push_cast at h
  exact h

/-- The actual upper test and its excess over the exact survivor count.
This excess is different from the signed AP discrepancy. -/
def upperTest (N q : ℕ) :=
  Kernel53.test true N q ordinary (wide N q) (Kernel53.realAP N)

def overcount (N : ℕ) := ∑ q ∈ band N lo hi, (upperTest N q - S14.count N q)

theorem overcount_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ overcount N := by
  refine sum_nonneg fun q _ ↦ sub_nonneg.mpr ?_
  rw [Prime55.count_eq]
  exact (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (wide N q)).2

theorem fee_exact (N : ℕ) :
    Top.feeAP N 18 + 0.7924528 * (rejected N + overcount N) =
      0.7924528 * ∑ q ∈ band N lo hi, upperTest N q := by
  rw [overcount,sum_sub_distrib]
  linarith only [slot_exact N]

private theorem local_error (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ band N lo hi, excess N (wide N) q) + outside N ≤ 5.04e-13 * H N := by
  have hs : band N lo hi ⊆ C89N02.marks N := by
    intro q hq
    obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
    exact mem_band.mpr ⟨hp,hd,le_trans (by norm_num [ordinary,lo]) hl,
      hu.trans_le (by norm_num [hi])⟩
  rw [outside,add_comm,sum_sdiff hs]
  exact C89N02.fullBV hn he

theorem test_bounds (hn : threshold ≤ N) (he : Even N) :
    0.032224246046995 * H N + outside N < ∑ q ∈ band N lo hi, upperTest N q ∧
    (∑ q ∈ band N lo hi, upperTest N q) + outside N < 0.032224321611415 * H N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have habs : |(∑ q ∈ band N lo hi, upperTest N q) -
      (∑ q ∈ band N lo hi, term N q) * BE11.base N| ≤
      ∑ q ∈ band N lo hi, excess N (wide N) q := by
    rw [sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun q hq ↦ ?_))
    have hq' := (mem_filter.mp (mem_band.mp hq).1).2
    have hprice : Ideal53.price true N q ordinary (wide N q) (T09.X N) =
        term N q * BE11.base N := by
      rw [Ideal53.price,Nat.totient_prime hq',Nat.cast_sub hq'.one_le,Nat.cast_one]
      unfold term R70A12.mult BE11.base
      ring
    rw [excess,hprice,upperTest]
  obtain ⟨hl,hu⟩ := abs_le.mp habs
  have h1 := mul_le_mul_of_nonneg_right (grid_floor hn) hbase
  have h2 := mul_le_mul_of_nonneg_right (grid hn) hbase
  unfold BE11.base at hl hu h1 h2
  have hp := P13.hpos (above hn)
  constructor
  · linarith only [hl,h1,local_error hn he,D89N01.Density.base_tight hn he,
      div_nonneg hp.le (log_natCast_nonneg N),hp]
  · linarith only [hu,h2,local_error hn he,Triples74.scale hn he,hp]

/-- A single slot bound retaining all three nonnegative corrections. -/
theorem fee_with_credits (hn : threshold ≤ N) (he : Even N) :
    Top.feeAP N 18 + 0.7924528 * (rejected N + overcount N + outside N) <
      0.025536253889067 * H N := by
  linarith only [fee_exact N,(test_bounds hn he).2,P13.hpos (above hn)]

/-- Slot 18 in the normalization used by Credit65.Groups. -/
theorem slot18 (hn : threshold ≤ N) (he : Even N) :
    Top.feeAP N 18 ≤ (Angle.a 18 + 3/4 * 0.003401974485935) * H N := by
  rw [price]
  linarith only [fee_with_credits hn he,rejected_nonneg N,overcount_nonneg hn he,
    outside_nonneg N,P13.hpos (above hn)]

/-- Tight enclosure for the excess over the standard budget, before refunds. -/
theorem standard_gap (hn : threshold ≤ N) (he : Even N) :
    let gap := Top.feeAP N 18 - (Angle.a 18 + 3/4 * (1/10^5)) * H N
    let credit := rejected N + overcount N
    0.7924528 * (0.00321018612492 * H N + outside N - credit) < gap ∧
    gap < 0.7924528 * (0.00321026168935 * H N - outside N - credit) := by
  dsimp only
  rw [price]
  obtain ⟨hl,hu⟩ := test_bounds hn he
  constructor <;> linarith only [hl,hu,fee_exact N,P13.hpos (above hn)]

#print axioms slot_exact
#print axioms grid
#print axioms grid_floor
#print axioms fee_exact
#print axioms overcount_nonneg
#print axioms test_bounds
#print axioms fee_with_credits
#print axioms slot18
#print axioms standard_gap
end Article169.A93N13
