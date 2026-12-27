import Close78

/-! Exact cancellation on anchored rows. Prices on the free set are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
open scoped Classical
namespace Article169.A79N04
open Finset Sift Base57 BQ16 Anchor57 Charge55 Filter
open Unified77 (free)
open Exact78 (term raw side_eq)
open Window78 (credit shortCredit)
open private Article169.Clip76.paid from Union76
open private Article169.Exact78.row Article169.Exact78.upper Article169.Exact78.high
  Article169.Exact78.good Article169.Exact78.rest from Exact78
open private Article169.A78N16.raw from A78N16
open private Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tail_nn from A77N04

variable {N p i : ℕ}

def latePay (N p : ℕ) : ℝ :=
  ∑ i ∈ Ico 8 16, ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q

def refundAt (N p : ℕ) : ℝ :=
  if countAt N p 0 = 0 then 0 else latePay N p + 0.178 * ((countAt N p 0 - 1).choose 3:ℝ)

def refund (N : ℕ) := ∑ p ∈ V20.survivors N, refundAt N p

theorem late_nonneg (N p : ℕ) : 0 ≤ latePay N p :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _

theorem refundAt_nonneg (N p : ℕ) : 0 ≤ refundAt N p := by
  unfold refundAt
  split
  · exact le_rfl
  exact add_nonneg (late_nonneg N p) (by positivity)

theorem refund_nonneg (N : ℕ) : 0 ≤ refund N :=
  sum_nonneg fun _ _ ↦ refundAt_nonneg _ _

theorem payment_exact (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.1895 * countAt N p 0 + Exact78.side N p + A77N04.outside N p +
    B76N04.extra N p + latePay N p = Base57.cost N p := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
  have hrows : (∑ i ∈ range 16, row i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hp]
    simp only [row,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq ↦ ?_
    have hlev : Tables.level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hlev]
  rw [← hrows]
  change _ + (∑ i ∈ Ico 8 16, row i) = ∑ i ∈ range 16, row i
  rw [← sum_range_add_sum_Ico row (by decide : 8 ≤ 16)]
  apply congrArg (· + ∑ i ∈ Ico 8 16, row i)
  have hs : A77N04.outside N p = ∑ i ∈ Ico 3 8, row i := rfl
  rw [hs, ← sum_range_add_sum_Ico row (by decide : 3 ≤ 8)]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  have h0 : 0.1895 * countAt N p 0 + B76N04.extra N p = row 0 := B76N04.row_exact N p
  have h1 : Exact78.side N p = row 1 + row 2 := side_eq N p
  linarith only [h0,h1]

private theorem choose_exact {k : ℕ} (hk : k ≤ 11) (hp : k ≠ 0) :
    (1:ℝ) + k.choose 2 + (k-1).choose 3 = (k:ℝ) + k.choose 3 := by
  interval_cases k <;> norm_num [Nat.choose] at *

theorem cancel (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hz : countAt N p 0 ≠ 0) : term N p + refundAt N p = 0 := by
  have hk := Clip76.cap hp
  have h := choose_exact (show countAt N p 0 ≤ 11 by omega) hz
  have ht := payment_exact hn hp
  unfold Exact78.side at ht
  unfold term Unified77.term score A77N04.bonus refundAt
  rw [ite_eq_right hz,ite_eq_right hz]
  linarith only [h,ht]

theorem identity (hn : threshold ≤ N) : Exact78.total N + refund N =
    ∑ p ∈ V20.survivors N with countAt N p 0 = 0, raw N p := by
  rw [Exact78.total,refund,← sum_add_distrib,sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hz : countAt N p 0 = 0
  · rw [Exact78.zero hz,refundAt,ite_eq_left hz,ite_eq_left hz,add_zero]
  rw [ite_eq_right hz,cancel hn hp hz]

section
local notation "good" => Article169.Exact78.good
local notation "high" => Article169.Exact78.high
local notation "rest" => Article169.Exact78.rest
private theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    term N p + refundAt N p + 0.178 * (if p ∈ Band59.short N then (1:ℝ) else 0) ≤
      0.178 * (if p ∈ good N then (1:ℝ) else 0) +
      0.178 * (if p ∈ high N then (1:ℝ) else 0) +
      0.178 * (if p ∈ rest N then (1:ℝ) else 0) +
      (if p ∈ free N then raw N p else 0) := by
  have h1 : 0 ≤ (if p ∈ good N then (1:ℝ) else 0) := by split <;> norm_num
  have h2 : 0 ≤ (if p ∈ high N then (1:ℝ) else 0) := by split <;> norm_num
  have h3 : 0 ≤ (if p ∈ rest N then (1:ℝ) else 0) := by split <;> norm_num

  by_cases hz : countAt N p 0 = 0
  · rw [refundAt,ite_eq_left hz,add_zero]
    exact Article169.Exact78.row hn hp
  have hv : p ∉ free N := fun h ↦ hz (mem_filter.mp h).2
  rw [cancel hn hp hz,ite_eq_right hv]
  by_cases hs : p ∈ Band59.short N
  · have hg : p ∈ good N := Article169.Clip76.paid hn hs
    rw [ite_eq_left hs,ite_eq_left hg]
    linarith only [h2,h3]
  rw [ite_eq_right hs]
  linarith only [h1,h2,h3]

theorem book (hn : threshold ≤ N) :
    Exact78.total N + refund N + 0.178 * (Band59.short N).card ≤
      0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + 2 * (H N / 10^150)) + Exact78.signed N := by
  have hs : Band59.short N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (fun _ hp ↦ row hn hp)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  have hh := (Article169.Exact78.upper (N:=N) (high N)).trans (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ V20.survivors N, if p ∈ good N then (1:ℝ) else 0) ≤ (D b170 N:ℝ) := Article169.Exact78.upper _
  have hr := (Article169.Exact78.upper (N:=N) (rest N)).trans (BN09.exceptional_card hn)
  have hu : (∑ p ∈ V20.survivors N, if p ∈ free N then raw N p else 0) = Exact78.signed N := by
    have ht : free N ⊆ V20.survivors N := fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
    rfl
  unfold Exact78.total refund
  linarith only [h,hh,hg,hr,hu]

end

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.42828114731383161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + credit N + (500/89) * refund N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Window78.cost credit shortCredit A78N16.saved
  linarith only [Net78.lower hn he,book hn,Balance78.separate hn,Cover78.upper hn he,
    Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,A78N15.lower_error hn he,
    A78N03.pair_price hn he,ht,Article169.A77N04.tail_nn N,hp,R70A12.marked_le N,
    Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.17484273862846230 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + credit N + (500/89) * refund N + A78N09.credit N - A78N09.net N <
      (D b170 N:ℝ) := by
  linarith only [combined hn he,A78N09.optimized hn he,P13.hpos (above hn)]

/-! Two-term inclusion-exclusion on the anchored late prices. We adapt
the endpoint interpolation of R66A14 to four further bands. Each band has its own anchor interval, chosen to
keep the triple sieve in range and limit the collision cost. -/
namespace Estimate
open Real Base60 GoldbachBelowTwo.Sieve
open private Article169.R66A14.ps Article169.R66A14.level Article169.R66A14.valid
  Article169.R66A14.chord Article169.R66A14.reciprocal Article169.R66A14.endpt
  from R66A14
open private Article169.BQ11.poly Article169.BQ11.poly_le Article169.BQ11.product_eq
  Article169.BQ11.orientation from Route60.Q11
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.twice from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
attribute [local irreducible] Mertens52.eps

variable {q r j : ℕ}

def ids := Ico 8 12
def bottomA : ℚ := 100/1149
def topA (i : ℕ) : ℚ :=
  if i ∈ ids then ([0.10072,0.09973,0.09604,0.09155] : List ℚ).getD (i-8) 0 else 0.105
def zone (N i : ℕ) :=
  (primes (Cut.z N (topA i)) \ primes (Cut.z N bottomA)).filter fun p ↦ ¬ p ∣ N
private def spanA (i : ℕ) := topA i - bottomA
private def gapA (N i p : ℕ) := (topA i:ℝ) - V04.size N p
private def wtA (N i : ℕ) := ∑ p ∈ zone N i, Z13.a p
private def edge (i : ℕ) := Tables.edges.getD i 0
private def width (i : ℕ) := edge (i+1) - edge i
private def lo (i : ℕ) := BL09.width i - 2/10^9
private def gap (N i q : ℕ) := (edge (i+1) : ℝ) - V04.size N q
private def wt (N i : ℕ) := ∑ q ∈ J12a.band N i, Z13.a q
private def X (N : ℕ) := T09.X N * Q11.density (small N ordinary)

private def upperA (i : ℕ) := (([146066203, 136188348, 98486585, 50607085] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def avgA (i : ℕ) := (([7010449, 6492961, 4577814, 2277949] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def avg (i : ℕ) := (([1472383, 1629380, 9256838, 5037074] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def A (i : ℕ) := (([415073196, 388519527, 183922719, 88164824] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def B (i : ℕ) := (([10042755217, 10605443634, 14861732046, 17566382229] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def E1 (i : ℕ) := (([11146349706, 11632773681, 13552471826, 16570302026] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def F1 (i : ℕ) := (([193125445184, 204891280694, 255130554137, 341648998212] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def C (i : ℕ) := (([3094132066, 3133848939, 3520647219, 3561900538] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def Dc (i : ℕ) := (([27166102099, 28071827321, 36266618474, 38899476580] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def G (i : ℕ) := (([29997450670, 30667184517, 33113998428, 36702083665] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def I (i : ℕ) := (([425852382101, 451552957682, 683730150902, 809692253074] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def J (i : ℕ) := (([489270305951, 511277299195, 601600131572, 744353092443] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def K (i : ℕ) := (([10759810294249, 11553961844267, 15176229884214, 21665713222531] : List ℕ).getD (i-8) 0 : ℚ) / 10^9
private def lowerA (i : ℕ) := upperA i - 2/10^9
private def L (i : ℕ) := (0.499899 - topA i - edge (i+1)) * 11.49
private def U (i : ℕ) := (0.499899 - 2 * topA i - edge (i+1)) * 11.49
private def T (i : ℕ) := 2 * spanA i + width i
private def floorPay (i : ℕ) := 0.2945 - edge (i+1)
private def intercept (i : ℕ) :=
  A i + B i * avgA i - upperA i / 2 * (C i - Dc i * (2 * avgA i) + I i * avgA i * avgA i)
private def slope (i : ℕ) := E1 i - F1 i * avgA i +
  upperA i / 2 * (G i - J i * (2 * avgA i) + K i * avgA i * avgA i)
private def mean (i : ℕ) := (floorPay i + avg i) * (intercept i + slope i * avg i)
private def coeff (i : ℕ) := 12.9023389317 * lowerA i * lo i * mean i

private theorem idx (hi : i ∈ ids) : 8 ≤ i ∧ i < 12 := mem_Ico.mp hi
private theorem small (hi : i ∈ ids) : i < 16 := (idx hi).2.trans (by decide)
private theorem ap {j : ℕ} (hq : q ∈ J12a.band N j) : 0 ≤ Z13.a q :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by
    exact_mod_cast (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1.one_le))
private theorem x0 (he : Even N) : 0 ≤ X N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

private theorem endpoints (i : ℕ) :
    0.01 ≤ (bottomA:ℝ) ∧ (bottomA:ℝ) ≤ topA i ∧ (topA i:ℝ) ≤ 1 ∧
    Range52.edge 0 ≤ bottomA ∧ (topA i:ℝ) ≤ Range52.edge 1 := by
  have h : ∀ i ∈ ids, bottomA ≤ topA i ∧ topA i ≤ 0.105 := by decide +kernel
  have g : bottomA ≤ topA i ∧ topA i ≤ 0.105 := by
    by_cases hi : i ∈ ids
    · exact h i hi
    norm_num [topA,hi,bottomA]
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr g.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr g.2
  norm_num [bottomA,Range52.edge,Tables.edges,List.getD] at h₁ h₂ ⊢
  exact ⟨h₁,by linarith only [h₂],by linarith only [h₂]⟩

private theorem subset (hn : threshold ≤ N) (i : ℕ) : zone N i ⊆ J12a.band N 0 := by
  rw [BD11.band_eq hn (by omega)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  obtain ⟨_,_,_,hl,hu⟩ := endpoints i
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hu) h,fun h' => g (hpr (hz hl) h')⟩,hd⟩

private theorem rangeA (hn : threshold ≤ N) (_hi : i ∈ ids) (hp : p ∈ zone N i) :
    0 ≤ gapA N i p ∧ gapA N i p ≤ (spanA i:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hpr := (Prime55.facts hn (mem_filter.mp (subset hn i hp)).1).1
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp0 : Cut.z N bottomA ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold gapA spanA V04.size
  rw [Rat.cast_sub,sub_le_sub_iff_left,sub_nonneg,div_le_iff₀ (log_pos hN),
    le_div_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
  exact ⟨log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le,
    log_le_log (by positivity) (Nat.ceil_le.mp hp0)⟩

private theorem moment (hn : threshold ≤ N) (_hi : i ∈ ids) :
    (∑ q ∈ zone N i, (log q / log N) / ((q:ℝ)-1)) ≤
      (topA i : ℝ) - bottomA + 1/10^12 := by
  let a : ℝ := bottomA
  let b : ℝ := topA i
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab,_⟩ := endpoints i
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : zone N i ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ zone N i, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private def minor (x : ℚ) : ℚ := ∑ j ∈ range 10, x^j / (j.factorial : ℚ)

private theorem width_certified : ∀ j ∈ ids, 0 ≤ upperA j - 1/10^12 ∧
    topA j / bottomA ≤ minor (upperA j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i ∈ ids) :
    (∑ q ∈ zone N i, 1 / ((q : ℝ) - 1)) ≤ (upperA i : ℝ) := by
  obtain ⟨ha, hb,_⟩ := endpoints i
  have ha0 : 0 < (bottomA:ℝ) := by linarith only [ha]
  obtain ⟨hx, hy⟩ := width_certified i hi
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  unfold minor at hy'
  push_cast at hx' hy'
  refine le_trans ?_ ((BL09.interval_sharp hn ha hb).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => ?_
    have hp : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  rw [← le_sub_iff_add_le, log_le_iff_le_exp (div_pos (ha0.trans_le hb) ha0)]
  exact hy'.trans (Real.sum_le_exp_of_nonneg hx' 10)

private def major (x : ℚ) : ℚ :=
  (∑ j ∈ range 10, x^j / (j.factorial : ℚ)) +
    x^10 * ((10:ℕ)+1:ℚ) / (((10:ℕ).factorial:ℚ) * 10)

private theorem certificate : ∀ j ∈ ids,
    let x := upperA j - 2/10^9 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ major x ≤ topA j / bottomA := by
  decide +kernel

/-- The upper and lower numerical estimates use the same table, with
a gap of two billionths in every band. -/
private theorem tile_lower (hn : threshold ≤ N) (hi : i ∈ ids) :
    (upperA i:ℝ) - 2/10^9 ≤ ∑ p ∈ zone N i, 1/((p:ℝ)-1) := by
  obtain ⟨l,u,h⟩ := certificate i hi
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  unfold major at h'
  push_cast at l' u' h'
  obtain ⟨ha,hb,hc,_⟩ := endpoints i
  have ha0 : 0 < (bottomA:ℝ) := by linarith
  refine le_trans ?_ (BD11.interval_lower hn ha hb hc)
  rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans_le hb) ha0)]
  exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

private theorem massA (hn : threshold ≤ N) (hi : i ∈ ids) :
    0 ≤ (lowerA i:ℝ) ∧ (lowerA i:ℝ) ≤ wtA N i ∧ wtA N i ≤ (upperA i:ℝ) ∧
    (avgA i:ℝ) * wtA N i ≤ ∑ r ∈ zone N i, gapA N i r * Z13.a r := by
  have ht : ∀ j ∈ ids, 0 ≤ lowerA j ∧ 0 ≤ avgA j ∧ 0 ≤ topA j ∧
      avgA j * upperA j ≤ topA j * lowerA j - (spanA j + 1/10^12) := by decide +kernel
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ht i hi
  have hc := (Rat.cast_le (K := ℝ)).mpr h₃
  unfold spanA at hc
  push_cast at hc
  have hl : (lowerA i : ℝ) ≤ wtA N i := by
    unfold lowerA
    push_cast
    exact tile_lower hn hi
  have hu : wtA N i ≤ (upperA i : ℝ) := tile_upper hn hi
  refine ⟨Rat.cast_nonneg.mpr h₀,hl,hu,?_⟩
  refine (mul_le_mul_of_nonneg_left hu (Rat.cast_nonneg.mpr h₁)).trans (hc.trans ?_)
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr h₂))
    (moment hn hi)) ?_
  simp only [gapA,wtA,sub_mul,sum_sub_distrib,← mul_sum]
  simp only [Z13.a,V04.size,mul_one_div,le_refl]

private theorem posA (hi : i ∈ ids) : 0 < (spanA i:ℝ) := by
  have h : ∀ i ∈ ids, 0 < spanA i := by decide +kernel
  exact Rat.cast_pos.mpr (h i hi)

private theorem mass (hn : threshold ≤ N) (hi : i ∈ ids) :
    0 ≤ (lo i : ℝ) ∧ (lo i : ℝ) ≤ wt N i ∧ wt N i ≤ (BL09.width i : ℝ) ∧
    (avg i : ℝ) * wt N i ≤ ∑ q ∈ J12a.band N i, gap N i q * Z13.a q := by
  have ht : ∀ j ∈ ids, 0 ≤ lo j ∧ 0 ≤ avg j ∧ 0 ≤ edge (j+1) ∧
      avg j * BL09.width j ≤ edge (j+1) * lo j - (width j + 1/10^12) := by decide +kernel
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ht i hi
  have hc := (Rat.cast_le (K := ℝ)).mpr h₃
  unfold width at hc
  push_cast at hc
  have hi' := small hi
  have hl : (lo i : ℝ) ≤ wt N i := by
    unfold lo
    push_cast
    exact BD11.band_numeric hn hi'
  have hu : wt N i ≤ (BL09.width i : ℝ) := BL09.band_numeric hn hi'
  refine ⟨Rat.cast_nonneg.mpr h₀,hl,hu,?_⟩
  refine (mul_le_mul_of_nonneg_left hu (Rat.cast_nonneg.mpr h₁)).trans (hc.trans ?_)
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr h₂))
    (BE15.moment hn hi')) ?_
  simp only [gap,wt,sub_mul,sum_sub_distrib,← mul_sum]
  simp only [Z13.a,V04.size,mul_one_div,le_refl]

private theorem range_gap (hi : i ∈ ids) (hq : q ∈ J12a.band N i) :
    0 ≤ gap N i q ∧ gap N i q ≤ (width i : ℝ) := by
  have hi := small hi
  have hl : Tables.level N q = i := (mem_filter.mp hq).2
  have ha : (edge i : ℝ) ≤ V04.size N q := by
    by_cases h : i = 0
    · rw [h] at hq ⊢
      rw [show (edge 0 : ℝ) = ordinary by norm_num [edge,Tables.edges,List.getD,ordinary]]
      exact (BM19.band_size hq).1
    exact (V18.le_level_iff (by omega : 1 ≤ i) (by omega)).mp hl.ge
  have hb : V04.size N q < (edge (i+1) : ℝ) :=
    lt_of_not_ge fun h ↦ (show Tables.level N q < i+1 by omega).not_ge
      ((V18.le_level_iff (by omega : 1 ≤ i+1) (by omega)).mpr h)
  unfold gap width
  push_cast
  exact ⟨sub_nonneg.mpr hb.le, sub_le_sub_left ha _⟩

private def certified (s v : ℚ) : Prop :=
  2 ≤ s ∧ s ≤ 4 ∧ v + 1/10^10 ≤ 3.5621447 * Article169.BQ11.poly s / s
private instance (s v : ℚ) : Decidable (certified s v) := by unfold certified; infer_instance

private theorem vertex {s v : ℚ} (h : certified s v) :
    (v : ℝ) ≤ buchstabf cBuchstab (s : ℝ) - 1/10^10 := by
  obtain ⟨hl,hu,hv⟩ := h
  have hl' : 2 ≤ (s:ℝ) := by exact_mod_cast hl
  have hu' : (s:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at h'
  rw [buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl')
    (by norm_num : (0:ℝ) ≤ 3.5621447)).trans
    (mul_le_mul_of_nonneg_right Article169.BP08.c_lower (log_nonneg (by linarith only [hl'])))

/-- Bilinear pair minorant and trilinear collision majorant in the endpoint gaps. -/
private def pf (i : ℕ) (x y : ℝ) :=
  (A i : ℝ) + B i * x + E1 i * y - F1 i * x * y
private def tf (i : ℕ) (x y z : ℝ) :=
  (C i : ℝ) - Dc i * (x+y) - G i * z + I i * x * y + J i * (x+y) * z - K i * x * y * z

private theorem posw (hi : i ∈ ids) : 0 < (width i : ℝ) := by
  have h : ∀ j ∈ ids, 0 < width j := by decide +kernel
  exact Rat.cast_pos.mpr (h i hi)

private theorem lower_line (hi : i ∈ ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (width i : ℝ)) :
    pf i x y ≤ buchstabf cBuchstab ((L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have ht : ∀ i ∈ ids, 2 ≤ L i ∧ ∀ a ∈ ({0,spanA i} : Finset ℚ),
      ∀ b ∈ ({0,width i} : Finset ℚ), certified (L i + (a+b)*11.49)
        (A i + B i * a + E1 i * b - F1 i * a * b) := by decide +kernel
  obtain ⟨hl,hh⟩ := ht i hi
  have hl' : 2 ≤ (L i : ℝ) := by exact_mod_cast hl
  rw [show (L i : ℝ) + (x+y)*11.49 = (L i : ℝ) + x*11.49 + y*11.49 by ring]
  refine Article169.R66A14.chord (by linarith only [hl',hx.1]) (posw hi) hy.1 hy.2
    (pf i x) (by unfold pf; ring) ?_
  intro b hb
  obtain ⟨b,hb1,rfl⟩ := Article169.R66A14.endpt hb
  rw [add_right_comm]
  refine Article169.R66A14.chord (by linarith only [hl',show (0:ℝ) ≤ b from
    (by rcases mem_insert.mp hb1 with h|h
        · rw [h]; simp
        · rw [mem_singleton.mp h]; exact (posw hi).le)])
    (posA hi) hx.1 hx.2 (fun a ↦ pf i a b) (by unfold pf; ring) ?_
  intro a ha
  obtain ⟨a,ha1,rfl⟩ := Article169.R66A14.endpt ha
  have h := vertex (hh a ha1 b hb1)
  push_cast at h
  rw [show (L i : ℝ) + (b:ℝ)*11.49 + (a:ℝ)*11.49 =
    (L i : ℝ) + ((a:ℝ)+b)*11.49 by ring]
  exact h

private theorem upper_line (hi : i ∈ ids) {x y z : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (spanA i : ℝ))
    (hz : 0 ≤ z ∧ z ≤ (width i : ℝ)) :
    1 ≤ (U i : ℝ) + (x+y+z)*11.49 ∧
    buchstabF cBuchstab ((U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ tf i x y z ∧
    0 ≤ tf i x y z := by
  have ht : ∀ i ∈ ids, 1 ≤ U i ∧ U i + T i * 11.49 ≤ 3 ∧
      ∀ a ∈ ({0,spanA i} : Finset ℚ), ∀ b ∈ ({0,spanA i} : Finset ℚ),
      ∀ c ∈ ({0,width i} : Finset ℚ), 3.562588 / (U i + (a+b+c)*11.49) + 1/10^10 ≤
        C i - Dc i * (a+b) - G i * c + I i * a * b + J i * (a+b)*c - K i * a*b*c := by
    decide +kernel
  obtain ⟨hl,hu,hc⟩ := ht i hi
  have hl' : 1 ≤ (U i : ℝ) := by exact_mod_cast hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  unfold T at hu'
  push_cast at hu'
  have hs : 1 ≤ (U i : ℝ) + (x+y+z)*11.49 := by linarith only [hl',hx.1,hy.1,hz.1]
  have hp := zero_lt_one.trans_le hs
  have h : 3.562588 / ((U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ tf i x y z := by
    have hw := posA hi
    rw [show (U i : ℝ) + (x+y+z)*11.49 = (U i : ℝ) + x*11.49 + y*11.49 + z*11.49 by ring]
    refine Article169.R66A14.reciprocal (by linarith only [hl',hx.1,hy.1]) (posw hi) hz.1 hz.2
      (tf i x y) (by unfold tf; ring) ?_
    intro c hc'
    have hc0 : 0 ≤ c := by rcases hc' with rfl|rfl; exact le_rfl; exact (posw hi).le
    rw [add_right_comm _ (y*11.49)]
    refine Article169.R66A14.reciprocal (by linarith only [hl',hx.1,hc0]) hw hy.1 hy.2
      (fun b ↦ tf i x b c) (by unfold tf; ring) ?_
    intro b hb
    have hb0 : 0 ≤ b := by rcases hb with rfl|rfl; exact le_rfl; exact hw.le
    rw [show (U i : ℝ) + x*11.49 + c*11.49 + b*11.49 =
      (U i : ℝ) + c*11.49 + b*11.49 + x*11.49 by ring]
    refine Article169.R66A14.reciprocal (by linarith only [hl',hb0,hc0]) hw hx.1 hx.2
      (fun a ↦ tf i a b c) (by unfold tf; ring) ?_
    intro a ha
    rw [show (U i : ℝ) + c*11.49 + b*11.49 + a*11.49 = (U i : ℝ) + (a+b+c)*11.49 by ring]
    obtain ⟨a,ha1,rfl⟩ := Article169.R66A14.endpt ha
    obtain ⟨b,hb1,rfl⟩ := Article169.R66A14.endpt hb
    obtain ⟨c,hc1,rfl⟩ := Article169.R66A14.endpt hc'
    have hv := (Rat.cast_le (K := ℝ)).mpr (hc a ha1 b hb1 c hc1)
    push_cast at hv
    exact hv
  refine ⟨hs,?_,le_trans (by positivity) h⟩
  rw [buchstabF_on_zero_three _ hp (by linarith only [hu',hx.2,hy.2,hz.2])]
  exact le_trans (add_le_add (div_le_div_of_nonneg_right BD07.constant_upper hp.le) le_rfl) h

private theorem params (hi : i ∈ ids) :
    0 ≤ (B i : ℝ) ∧ 0 ≤ (Dc i : ℝ) ∧ 0 ≤ (C i : ℝ) - (Dc i : ℝ) * (T i : ℝ) ∧
    0 ≤ (avgA i : ℝ) ∧ (avgA i : ℝ) ≤ (spanA i : ℝ) ∧ 0 ≤ (avg i : ℝ) ∧
    0 ≤ (floorPay i : ℝ) ∧ 0 ≤ (slope i : ℝ) ∧ 0 ≤ (mean i : ℝ) ∧
    0 ≤ (intercept i : ℝ) + (slope i : ℝ) * (floorPay i + 2 * (avg i : ℝ)) := by
  have ht : ∀ i ∈ ids, 0 ≤ B i ∧ 0 ≤ Dc i ∧ 0 ≤ C i - Dc i * T i ∧
      0 ≤ avgA i ∧ avgA i ≤ spanA i ∧ 0 ≤ avg i ∧ 0 ≤ floorPay i ∧
      0 ≤ slope i ∧ 0 ≤ mean i ∧ 0 ≤ intercept i + slope i * (floorPay i + 2 * avg i) := by
    decide +kernel
  exact_mod_cast ht i hi

private theorem numeric : 0.003915347199 ≤ ∑ i ∈ ids, coeff i := by decide +kernel

private theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ zone N i) :
    X N * Z13.a q * (pf i (gapA N i p) (gap N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne : p ≠ q := by
    have h := idx hi
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ i))
      (subset hn i hp) (h' ▸ hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn (subset hn i hp),Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := rangeA hn hi hp
  obtain ⟨hq₁,hq₂⟩ := range_gap hi hq
  have hf := lower_line hi ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩
  have ht : ∀ i ∈ ids, 1 ≤ L i := by decide +kernel
  have hl : 1 ≤ (L i : ℝ) := by exact_mod_cast ht i hi
  have hd := (Article169.R66A14.level hn hm (s := (L i : ℝ) + (gapA N i p + gap N i q) * 11.49)
    (by unfold L gap gapA; push_cast; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp (subset hn i hp)).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (x0 he))
    (mul_nonneg (ap (subset hn i hp)) (ap hq))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring

private theorem triple_level (hn : threshold ≤ N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ zone N i) (hr : r ∈ zone N i)
    (hpr : p ≠ r) :
    (modulus {q,p,r}:ℝ) * Kernel53.level N ordinary (BE07.radius N {q,p,r}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N {q,p,r}) ≤
      tf i (gapA N i p) (gapA N i r) (gap N i q) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have h := idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq
  have hm : (N:ℝ)^(V04.size N q + (V04.size N p + V04.size N r)) = modulus {q,p,r} := by
    rw [rpow_add hN,rpow_add hN,Article169.R66A14.ps hn (subset hn i hp),Article169.R66A14.ps hn hq,Article169.R66A14.ps hn (subset hn i hr),modulus,
      prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ subset hn i hp),
        show q ≠ r from fun e ↦ hne (e ▸ subset hn i hr)] : q ∉ ({p,r} : Finset ℕ)),
      prod_pair hpr,Nat.cast_mul,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := rangeA hn hi hp
  obtain ⟨hr₁,hr₂⟩ := rangeA hn hi hr
  obtain ⟨hq₁,hq₂⟩ := range_gap hi hq
  obtain ⟨hl,hf,_⟩ := upper_line hi ⟨hp₁,hp₂⟩ ⟨hr₁,hr₂⟩ ⟨hq₁,hq₂⟩
  obtain ⟨hs,hd⟩ := Article169.R66A14.level hn hm (by
    unfold U gap gapA; push_cast; ring) hl
  refine ⟨hs,?_⟩
  simp only [Kernel53.factor,ite_true,hd]
  exact (add_le_add le_rfl Article169.BP08.eps_le).trans hf

private def pairsAt (N i q : ℕ) := ∑ p ∈ zone N i, actual N (p,q)
private def lossAt (N i q : ℕ) :=
  ∑ p ∈ zone N i, BG08.loss N (BE07.radius N) {p,q}
private def triplesAt (N i q : ℕ) :=
  ∑ t ∈ (zone N i).powersetCard 2,
    V04.restricted N ordinary (fun _ ↦ 1) (modulus (insert q t))
private def errAt (N i q : ℕ) :=
  ∑ t ∈ (zone N i).powersetCard 2, BG17.err N (insert q t)

private theorem pair_integral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) :
    X N * Z13.a q * (wtA N i * pf i (avgA i) (gap N i q)) ≤
    pairsAt N i q + lossAt N i q := by
  have hm := (massA hn hi).2.2.2
  refine le_trans (b := X N * Z13.a q * ∑ p ∈ zone N i,
    pf i (gapA N i p) (gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (x0 he) (ap hq))
    have tab : ∀ i ∈ ids, 0 ≤ F1 i ∧ F1 i * width i ≤ B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (B i : ℝ) - F1 i * gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (range_gap hi hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : pf i y (gap N i q) = pf i 0 (gap N i q) +
        ((B i : ℝ) - F1 i * gap N i q) * y := by unfold pf; ring
    simp_rw [show ∀ p, pf i (gapA N i p) (gap N i q) = pf i 0 (gap N i q) +
        ((B i : ℝ) - F1 i * gap N i q) * gapA N i p from fun p ↦ eq _]
    rw [eq (avgA i)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold wtA at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,pairsAt,lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (pair_bound hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private theorem triple_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ zone N i) (hr : r ∈ zone N i)
    (hpr : p ≠ r) :
    BG17.main N {q,p,r} ≤ X N * Z13.a q *
      ((tf i (gapA N i p) (gapA N i r) (gap N i q)) * Z13.a p * Z13.a r) := by
  have h := idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq
  have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
    have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp (subset hn i hp)).1).1,
        (Prime55.facts hn (mem_filter.mp (subset hn i hr)).1).1]
    rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ subset hn i hp),
        show q ≠ r from fun e ↦ hne (e ▸ subset hn i hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (triple_level hn hi hq hp hr hpr).2 (x0 he))
    (mul_nonneg (ap hq) (mul_nonneg (ap (subset hn i hp)) (ap (subset hn i hr))))
  refine le_trans ?_ (ha.trans_eq (by ring))
  rw [← hv]
  unfold X BG17.main Ideal53.price
  exact le_of_eq (by ring)

private theorem t_axis (hn : threshold ≤ N) (hi : i ∈ ids) {x z : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (spanA i : ℝ)) (hz : 0 ≤ z ∧ z ≤ (width i : ℝ)) :
    (∑ r ∈ zone N i, tf i (gapA N i r) x z * Z13.a r) ≤
    wtA N i * tf i (avgA i) x z := by
  have tab : ∀ i ∈ ids, 0 ≤ I i ∧ 0 ≤ J i ∧ 0 ≤ K i ∧
      I i * spanA i + J i * width i ≤ Dc i := by decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tab i hi
  have hh := (Rat.cast_le (K := ℝ)).mpr h₄
  push_cast at hh
  let d := (Dc i : ℝ) - I i * x - J i * z + K i * x * z
  have hd : 0 ≤ d := by
    unfold d
    linarith only [hh,mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left hz.2 (Rat.cast_nonneg.mpr h₂),
      mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr h₃ : (0:ℝ) ≤ K i) hx.1) hz.1]
  have eq (y : ℝ) : tf i y x z = tf i 0 x z - d * y := by unfold tf d; ring
  simp_rw [show ∀ r, tf i (gapA N i r) x z = tf i 0 x z - d * gapA N i r from fun r ↦ eq _]
  rw [eq (avgA i)]
  have hm := mul_le_mul_of_nonneg_left (massA hn hi).2.2.2 hd
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  unfold wtA at *
  linarith only [hm]
private theorem triple_integral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) :
    2 * triplesAt N i q ≤ X N * Z13.a q * (wtA N i * ((upperA i : ℝ) *
      tf i (avgA i) (avgA i) (gap N i q))) + 2 * errAt N i q := by
  let f (p r : ℕ) := X N * Z13.a q *
      ((tf i (gapA N i p) (gapA N i r) (gap N i q)) * Z13.a p * Z13.a r)
  have hx := mul_nonneg (x0 he) (ap hq)
  have hw := sum_nonneg (s := zone N i) (fun _ hp ↦ ap (subset hn i hp))
  have hq' := range_gap hi hq
  have h0 : 0 ≤ (avgA i : ℝ) ∧ (avgA i : ℝ) ≤ (spanA i : ℝ) :=
    ⟨(params hi).2.2.2.1,(params hi).2.2.2.2.1⟩
  have hf (p : ℕ) (hp : p ∈ zone N i) (r : ℕ) (hr : r ∈ zone N i) :
      0 ≤ f p r := by
    exact mul_nonneg hx (mul_nonneg (mul_nonneg
      (upper_line hi (rangeA hn hi hp) (rangeA hn hi hr) hq').2.2
      (ap (subset hn i hp))) (ap (subset hn i hr)))
  have hs : triplesAt N i q ≤
      (∑ t ∈ (zone N i).powersetCard 2, BG17.main N (insert q t)) + errAt N i q := by
    rw [triplesAt,errAt,← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (insert q t)) (BE07.radius N (insert q t))).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  refine add_le_add (le_trans (Article169.BQ14.twice _ (fun t ↦ BG17.main N (insert q t)) f hf
    (fun _ hp _ hr hpr ↦ triple_bound hn he hi hq hp hr hpr)) ?_) le_rfl
  simp only [f,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hx
  calc
    _ ≤ ∑ p ∈ zone N i, wtA N i *
        (tf i (gapA N i p) (avgA i) (gap N i q) * Z13.a p) := by
      refine sum_le_sum fun p hp ↦ ?_
      have ht := mul_le_mul_of_nonneg_right (t_axis hn hi (rangeA hn hi hp) hq') (ap (subset hn i hp))
      rw [sum_mul] at ht
      refine le_trans ?_ (ht.trans_eq (by unfold tf; ring))
      exact le_of_eq (sum_congr rfl fun r _ ↦ by unfold tf; ring)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((t_axis hn hi h0 hq').trans ?_) hw
      exact mul_le_mul_of_nonneg_right (massA hn hi).2.2.1
        (upper_line hi h0 h0 hq').2.2

/-- Subtract the actual collision cost before pricing the distinguished prime. -/
private theorem comparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) :
    X N * wtA N i * Z13.a q * ((intercept i : ℝ) + (slope i : ℝ) * gap N i q) ≤
      (pairsAt N i q - triplesAt N i q) + (lossAt N i q + errAt N i q) := by
  unfold intercept slope
  push_cast
  have h₁ := pair_integral hn he hi hq
  have h₂ := triple_integral hn he hi hq
  unfold pf at h₁
  unfold tf at h₂
  linarith only [h₁,h₂]

private theorem payment (hi : i ∈ ids) (hq : q ∈ J12a.band N i) :
    Base57.pay N q = (floorPay i : ℝ) + gap N i q ∧ Base57.pay N q ≤ 1 := by
  have hg := (range_gap hi hq).1
  have hv := (params hi).2.2.2.2.2.2.1
  have hq' := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hs : 0 ≤ V04.size N q := div_nonneg
    (log_nonneg (by exact_mod_cast hq'.one_le)) (by
      rcases Nat.eq_zero_or_pos N with h|h
      · simp [h]
      · exact log_nonneg (by exact_mod_cast h))
  unfold Base57.pay Base57.y
  unfold gap at hg ⊢
  unfold floorPay at hv ⊢
  push_cast at hv ⊢
  rw [max_eq_right (by linarith only [hv,hg] : (0:ℝ) ≤ 0.2945 - V04.size N q)]
  exact ⟨by ring,by linarith only [hs]⟩

/-- Tangent at the certified mean gap. The remainder is slope times a square. -/
private theorem tangent (hn : threshold ≤ N) (hi : i ∈ ids) :
    (lo i : ℝ) * (mean i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      Base57.pay N q * ((intercept i : ℝ) + (slope i : ℝ) * gap N i q) * Z13.a q := by
  obtain ⟨_,hl,_,hm⟩ := mass hn hi
  obtain ⟨_,_,_,_,_,_,_,hs,hv,ht⟩ := params hi
  let m := (intercept i : ℝ) + (slope i : ℝ) * (floorPay i + 2 * (avg i : ℝ))
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ m from ht)
  have hd : wt N i * (mean i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      ((mean i : ℝ) + m * (gap N i q - avg i)) * Z13.a q := by
    simp only [add_mul,mul_assoc,sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
    unfold wt at *
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right hl hv).trans (hd.trans (sum_le_sum fun q hq ↦ ?_))
  apply mul_le_mul_of_nonneg_right _ (ap hq)
  rw [(payment hi hq).1]
  unfold m mean
  push_cast
  linarith only [mul_nonneg hs (sq_nonneg (gap N i q - (avg i : ℝ)))]

private def netRow (N i : ℕ) := ∑ q ∈ J12a.band N i,
  pay N q * (pairsAt N i q - triplesAt N i q)
private def rowErr (N i : ℕ) := ∑ q ∈ J12a.band N i, (lossAt N i q + errAt N i q)
def newFee (N : ℕ) := ∑ i ∈ ids, rowErr N i

private theorem rowLower (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids) :
    (coeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - 0.0991875 * rowErr N i ≤
      netRow N i := by
  have hm := massA hn hi
  have ha := mass hn hi
  have hv := (params hi).2.2.2.2.2.2.2.2.1
  have h₀ : 0 ≤ wtA N i := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (x0 he))
    (tangent hn hi) (mul_nonneg ha.1 hv) (mul_nonneg (x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (0.0991875 * rowErr N i))) ?_
  · unfold coeff
    push_cast
    ring
  rw [sub_le_iff_le_add,netRow,rowErr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (comparison hn he hi hq) (BG01.pay_nonneg N q)
  have h₁ : 0 ≤ lossAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ errAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.0991875 := by
    rw [(payment hi hq).1]
    have c : ∀ i ∈ ids, floorPay i + width i ≤ 0.0991875 := by decide +kernel
    have e := (Rat.cast_le (K := ℝ)).mpr (c i hi)
    push_cast at e
    exact (add_le_add le_rfl (range_gap hi hq).2).trans e
  unfold X at h
  linarith only [h,mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)]

def selected (N i p : ℕ) := (zone N i).filter fun r ↦ r ∣ N-p
def hitsA (N i p : ℕ) := (selected N i p).card

def mult (k : ℕ) : ℝ := (k:ℝ) - k.choose 2
def rowPay (N p i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
def signedAt (N p : ℕ) := ∑ i ∈ ids, rowPay N p i * mult (hitsA N i p)
def signedPick (N : ℕ) := ∑ p ∈ V20.survivors N, signedAt N p

private theorem transpose_row (hn : threshold ≤ N) (hi : i ∈ ids) (hq : q ∈ J12a.band N i) :
    pairsAt N i q - triplesAt N i q =
      ∑ p ∈ V20.survivors N, if q ∣ N-p then mult (hitsA N i p) else 0 := by
  have hp (r : ℕ) (hr : r ∈ zone N i) : (r,q) ∈ pairs N i := by
    rw [Article169.BQ11.product_eq N (by have := idx hi; omega)]
    exact mem_product.mpr ⟨subset hn i hr,hq⟩
  have pair : pairsAt N i q = ∑ p ∈ V20.survivors N, if q ∣ N-p then (hitsA N i p : ℝ) else 0 := by
    rw [pairsAt,sum_congr rfl (fun r hr ↦ BM13.actual_of_pair (hp r hr)),sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hd : q ∣ N-p <;> simp [hd,hitsA,selected]
  have triple (p : ℕ) :
      ((zone N i).powersetCard 2).filter (fun t ↦ modulus (insert q t) ∣ N-p) =
        if q ∣ N-p then (selected N i p).powersetCard 2 else ∅ := by
    ext t
    rw [mem_filter]
    have hf (ht : t ∈ (zone N i).powersetCard 2) :
        modulus (insert q t) ∣ N-p ↔ q ∣ N-p ∧ ∀ r ∈ t, r ∣ N-p := by
      have hall : ∀ r ∈ insert q t, r.Prime := by
        intro r hr
        rcases mem_insert.mp hr with rfl|hr
        · exact (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        exact (F18.mem_late.mp (mem_filter.mp
          (mem_filter.mp (subset hn i ((mem_powersetCard.mp ht).1 hr))).1).1).1
      exact (Q10.forall_dvd_iff_prod_dvd _ _ hall).symm.trans (by simp)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd]
      conv_rhs => rw [mem_powersetCard]
      constructor
      · rintro ⟨ht,h⟩
        exact ⟨fun r hr ↦ mem_filter.mpr ⟨(mem_powersetCard.mp ht).1 hr,
          ((hf ht).mp h).2 r hr⟩,(mem_powersetCard.mp ht).2⟩
      · rintro ⟨hs,hc⟩
        have ht : t ∈ (zone N i).powersetCard 2 :=
          mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hc⟩
        exact ⟨ht,(hf ht).mpr ⟨hd,fun _ hr ↦ (mem_filter.mp (hs hr)).2⟩⟩
    · rw [ite_eq_right hd,iff_false_intro (notMem_empty _),iff_false]
      exact fun h ↦ hd ((hf h.1).mp h.2).1
  have tr : triplesAt N i q = ∑ p ∈ V20.survivors N,
      if q ∣ N-p then ((hitsA N i p).choose 2 : ℝ) else 0 := by
    simp only [triplesAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_boole,triple]
    split <;> simp [hitsA]
  rw [pair,tr,← sum_sub_distrib]

  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hd : q ∣ N-p <;> simp [hd,mult]

private theorem collect (hn : threshold ≤ N) : ∑ i ∈ ids, netRow N i = signedPick N := by
  unfold signedPick signedAt
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  unfold netRow
  rw [sum_congr rfl (fun q hq ↦ congrArg (pay N q * ·) (transpose_row hn hi hq))]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [rowPay,sum_mul,sum_filter,ite_mul,zero_mul]

/-- Unused coefficient in a selected band, including collisions of order ≥3. -/
def unused (k : ℕ) : ℝ := if k = 0 then 1 else ((k-1).choose 2 : ℝ)

theorem mult_unused (k : ℕ) : mult k + unused k = 1 := by
  cases k with
  | zero => norm_num [mult,unused]
  | succ k =>
    rw [mult,unused,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,
      Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    ring

def reserveAt (N p : ℕ) : ℝ := if countAt N p 0 = 0 then 0 else
  (∑ i ∈ ids, rowPay N p i * unused (hitsA N i p)) +
  (∑ i ∈ Ico 12 16, rowPay N p i) + 0.178 * ((countAt N p 0 - 1).choose 3 : ℝ)

theorem reserveAt_nonneg (N p : ℕ) : 0 ≤ reserveAt N p := by
  have h (i : ℕ) : 0 ≤ rowPay N p i := sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _
  unfold reserveAt
  split
  · exact le_rfl
  refine add_nonneg (add_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (h i) ?_)
    (sum_nonneg fun i _ ↦ h i)) (by positivity)
  unfold unused
  split <;> positivity

theorem row_exact (hn : threshold ≤ N) (p : ℕ) :
    signedAt N p + reserveAt N p = refundAt N p := by
  unfold reserveAt refundAt signedAt
  by_cases h : countAt N p 0 = 0
  · rw [ite_eq_left h,ite_eq_left h,add_zero]
    exact sum_eq_zero fun i _ ↦ by
      have he : hitsA N i p = 0 := Nat.eq_zero_of_le_zero (le_trans (card_le_card
        (filter_subset_filter (fun r ↦ r ∣ N-p) (subset hn i))) h.le)
      simp [he,mult]
  rw [ite_eq_right h,ite_eq_right h,← add_assoc,← add_assoc,← sum_add_distrib]
  simp only [← mul_add,mult_unused,mul_one]
  unfold latePay
  rw [← sum_Ico_consecutive _ (by decide : 8 ≤ (12:ℕ)) (by decide : 12 ≤ (16:ℕ))]
  rfl

theorem fee_nonneg (N : ℕ) : 0 ≤ newFee N :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ add_nonneg
    (sum_nonneg fun _ _ ↦ abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)

private theorem signed_rows (hn : threshold ≤ N) (he : Even N) :
    0.003915347199 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0991875 * newFee N ≤ signedPick N := by
  have h := sum_le_sum (s := ids) fun i hi ↦ rowLower hn he hi
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at ht
  have hc : (0.003915347199 : ℝ) ≤ ∑ i ∈ ids, (coeff i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans_eq (collect hn))

/-! Pay all additional progression errors inside the original marked budget.
The support of every new modulus contains a late label in 8..11, unlike
any nonsingleton in the old budget. -/
open A78N17 (singleCost plus00)
open private Article169.A77N04.coreFee Article169.A77N04.tailFee Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs Article169.A77N04.innerRows Article169.A77N04.cell
  Article169.A77N04.cell_key Article169.A77N04.cell_sum Article169.A77N04.support
  Article169.A77N04.up Article169.A77N04.levy Article169.A77N04.mixed
  Article169.A77N04.two Article169.A77N04.three from A77N04
open private Article169.R66A14.ids Article169.R66A14.idx from R66A14
open private Article169.BE15.level_lt from Route56.E15
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17
open private Article169.A77N17.root_lower from A77N17
section Joint
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "labels" => Article169.R66A14.ids

variable {t : Finset ℕ}
private def mixed (N i : ℕ) :=
  (Article169.BQ14.rows (J12a.band N i) (zone N i)).image Article169.BQ14.pack
private def cell (N i : ℕ) := bag N i ∪ mixed N i
private theorem two (h : t ∈ bag N i) : t.card = 2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact card_eq_two.mpr ⟨_,_,(mem_filter.mp hx).2,rfl⟩

private theorem three (hn : threshold ≤ N) (hi : i ∈ ids) (h : t ∈ mixed N i) : t.card = 3 := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  have h := idx hi
  have hn : q ∉ u := fun he ↦ disjoint_left.mp
    (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq (subset hn i ((mem_powersetCard.mp hu).1 he))
  change (insert q u).card = 3
  rw [card_insert_of_notMem hn,(mem_powersetCard.mp hu).2]

private theorem cell_key (hn : threshold ≤ N) (h : t ∈ cell N i) :
    (∃ q ∈ t, Tables.level N q = i) ∧ ∀ p ∈ t, Tables.level N p = 0 ∨ Tables.level N p = i := by
  rcases mem_union.mp h with h|h
  · obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    refine ⟨⟨q,mem_insert_of_mem (mem_singleton_self _),(mem_filter.mp hq).2⟩,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Or.inl (mem_filter.mp hp).2
    · exact Or.inr ((mem_singleton.mp hr).symm ▸ (mem_filter.mp hq).2)
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine ⟨⟨q,mem_insert_self _ _,(mem_filter.mp hq).2⟩,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Or.inr (mem_filter.mp hq).2
    exact Or.inl (mem_filter.mp (subset hn i ((mem_powersetCard.mp hu).1 hr))).2

private theorem cell_sum (hn : threshold ≤ N) (hi : i ∈ ids) :
    rowErr N i ≤ ∑ t ∈ cell N i, Article169.A77N04.levy N t := by
  have hl := idx hi
  have hd : Disjoint (bag N i) (mixed N i) := disjoint_left.mpr fun _ ha hb ↦ by
    have := two ha
    have := three hn hi hb
    omega
  have hd' : Disjoint (J12a.band N i) (zone N i) :=
    Disjoint.mono_right (subset hn i) (Article169.BQ13.bands_disjoint (by omega))
  rw [cell,sum_union hd,rowErr,sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_trans (b := ∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t) ?_ (le_of_eq ?_)
    · rw [bag,sum_image (fun _ hx _ hy h ↦
        Article169.BQ11.orientation (by omega : 1 ≤ i) hx hy h),
        Article169.BQ11.product_eq N (by omega : 1 ≤ i),sum_product,sum_comm]
      exact sum_le_sum fun q _ ↦ sum_le_sum_of_subset_of_nonneg (subset hn i)
        fun _ _ _ ↦ abs_nonneg _
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = false by
        simp [Article169.A77N04.up,two ht]]
      rfl
  · refine le_of_eq (Eq.trans (b := ∑ t ∈ mixed N i, BG17.err N t) ?_ ?_)
    · rw [mixed,sum_image (Article169.BQ14.unique hd'),Article169.BQ14.rows,sum_product]
      rfl
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = true by
        simp [Article169.A77N04.up,three hn hi ht]]
      rfl

private theorem support (hn : threshold ≤ N) (hi : i ∈ ids) (ht : t ∈ cell N i) :
    0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
    (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hi' := small hi
  rcases mem_union.mp ht with h|h
  · exact ⟨by rw [two h]; decide,⟨[0,i],BM06.eligible hn hi' h⟩, BM15.support hn hi' h⟩
  refine ⟨by rw [three hn hi h]; decide,?_,?_⟩
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine Article169.R66A14.valid hn fun a ha ↦ ?_
    change a ∈ insert q u at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨(mem_filter.mp hq).1,((mem_filter.mp hq).2.trans_lt hi')⟩
    have h := mem_filter.mp (subset hn i ((mem_powersetCard.mp hu).1 ha))
    exact ⟨h.1,h.2.trans_lt (by decide)⟩
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hu',hc⟩ := mem_powersetCard.mp hu
    change u.card = 2 at hc
    obtain ⟨p,r,hpr,rfl⟩ := card_eq_two.mp hc
    exact (triple_level hn hi hq (hu' (mem_insert_self _ _))
      (hu' (mem_insert_of_mem (mem_singleton_self _))) hpr).1

private theorem joint (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (Article169.A77N04.coreFee N + Next75A17.tripleErr N + Article169.A77N04.tailFee N + newFee N) ≤ 1.00000000000001 * R70A12.markedErr N := by
  let old := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  let U := old ∪ ids.biUnion (cell N)
  have dp : (↑ids : Set ℕ).PairwiseDisjoint (cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (cell_key hn ha).1
    have h := (cell_key hn hb).2 q hq
    have hi' := idx hi
    omega
  have dd : Disjoint old (ids.biUnion (cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (cell_key hn ht).1
    have hi' := idx hi
    rcases mem_union.mp ha with h|h
    · have hsub : t ⊆ early N := by
        rcases mem_union.mp h with h|h <;> exact (mem_powersetCard.mp h).1
      have ht' := (mem_filter.mp (hsub hq)).2
      omega
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp h
    have h := (Article169.A77N04.cell_key ha).2 q hq
    have hj' := Article169.R66A14.idx hj
    omega
  have hd : Disjoint (Article169.A77N04.innerRows N) ((labels).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      exact support hn hi hit
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else Article169.A77N04.up t
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
      rcases mem_union.mp hit with h|h
      · rw [two h]; decide
      · rw [three hn hi h]; decide
    rcases mem_union.mp ha with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (flag t) N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := Article169.Next75A17.mixed_abs_sum (s := A ∪ U) (D := BE07.radius N) hn (fun t ht ↦ (jointInfo t ht).1)
    (fun t ht ↦ (jointInfo t ht).2.1) (fun t ht ↦ (jointInfo t ht).2.2) flag (by norm_num) hb
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A77N04.levy N t) ≤
      1.00000000000001 * R70A12.markedErr N := by
    refine le_trans ?_ (h.trans_eq ?_)
    · refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
      · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
        exact le_rfl
      · rw [show flag t = Article169.A77N04.up t by simp [flag,nd t ht]]
        exact le_rfl
    · unfold R70A12.markedErr
      ring
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U old at h
  rw [sum_union dd,sum_biUnion dp,sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (add_le_add (le_of_eq ?_)
    (sum_le_sum fun _ hi ↦ cell_sum hn hi))) h
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = false by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
      rfl
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = true by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
      rfl
    · exact sum_congr rfl fun _ hi ↦ (Article169.A77N04.cell_sum N hi).symm

end Joint

theorem signed_lower (hn : threshold ≤ N) (he : Even N) :
    0.003915347199 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.099187500000000991875 * R70A12.markedErr N ≤ signedPick N := by
  have hs : 0 ≤ singleCost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ Article169.A77N04.coreFee N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [signed_rows hn he,joint hn he,hp,hs,ht,Article169.A77N04.tail_nn N]

theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.9892769601484378766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N +
      0.0788125 * newFee N -
      0.17800000000000356 * totalErr N - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := A78N17.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint hn he,signed_rows hn he,A77N04.gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]
end Estimate

/-- Exact remaining credit, in particular retaining the selected-anchor
collision correction and the entire payment on labels 12 through 15. -/
def reserve (N : ℕ) := ∑ p ∈ V20.survivors N, Estimate.reserveAt N p

theorem reserve_nonneg (N : ℕ) : 0 ≤ reserve N :=
  sum_nonneg fun p _ ↦ Estimate.reserveAt_nonneg N p

theorem reserve_identity (hn : threshold ≤ N) :
    Estimate.signedPick N + reserve N = refund N := by
  rw [Estimate.signedPick,reserve,refund,← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ Estimate.row_exact hn p

theorem refund_lower (hn : threshold ≤ N) (he : Even N) :
    0.003915347199 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.099187500000000991875 * R70A12.markedErr N + reserve N ≤ refund N := by
  linarith only [Estimate.signed_lower hn he,reserve_identity hn]

theorem combined_tight (hn : threshold ≤ N) (he : Even N) :
    5.45027747989248329 * H N + 6.18768587804092732 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + credit N + (500/89) * (reserve N + 0.0788125 * Estimate.newFee N) -
      (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Window78.cost credit shortCredit A78N16.saved
  linarith only [Estimate.net_lower hn he,reserve_identity hn,book hn,Balance78.separate hn,Cover78.upper hn he,
    Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,A78N15.lower_error hn he,
    A78N03.pair_price hn he,ht,Article169.A77N04.tail_nn N,hp,R70A12.marked_le N,
    Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem combined_more (hn : threshold ≤ N) (he : Even N) :
    5.45027747989248329 * H N + 6.18768587804092732 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + credit N + (500/89) * reserve N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  linarith only [combined_tight hn he,Estimate.fee_nonneg N]

theorem effective_more (hn : threshold ≤ N) (he : Even N) :
    0.19683907120711398 * H N + 6.18768587804092732 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + credit N + (500/89) * reserve N + A78N09.credit N - A78N09.net N <
      (D b170 N:ℝ) := by
  linarith only [combined_more hn he,A78N09.optimized hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.19683907120711398 * H N + 6.18768587804092732 * (H N / Real.log N) -
      Window78.cost N + credit N + (500/89) * reserve N + A78N19.improvement N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A78N19.sharp]
    with N hn hb ho he
  linarith only [combined_more hn he,ho he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : Window78.cost N + A78N09.net N + 29.983 * totalErr N ≤
      0.19683563194911398 * H N + 6.18768587804092732 * (H N / Real.log N) +
      credit N + (500/89) * reserve N + A78N09.credit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [effective_more hn he,h]
#print axioms late_nonneg
#print axioms refundAt_nonneg
#print axioms refund_nonneg
#print axioms payment_exact
#print axioms cancel
#print axioms identity
#print axioms book
#print axioms combined
#print axioms effective
#print axioms Estimate.mult_unused
#print axioms Estimate.reserveAt_nonneg
#print axioms Estimate.row_exact
#print axioms Estimate.fee_nonneg
#print axioms Estimate.signed_lower
#print axioms Estimate.net_lower
#print axioms reserve_nonneg
#print axioms reserve_identity
#print axioms refund_lower
#print axioms combined_tight
#print axioms combined_more
#print axioms effective_more
#print axioms eventual
#print axioms point
end Article169.A79N04
