import Overlap93
import A93N13

/-! Joint transfer of the late singleton tests and the nineteen AP tariffs.
The tests in slot 18 coincide, including their radius and progression.
Keep their two coefficients on the same local excess, and account for
the excluded survivor refund exactly once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A94N13
open Finset Real Sift V04 Charge55
open C89N02 (term)
open R70A12 (wide)
open R66A17 (lo)
open A93N17 (depth scale)
open A93N13 (upperTest)
open BD15 (rate)
open private Article169.A79N17.delta from A79N17
open private Article169.R70A11.late Article169.R70A11.tag from R70A11
open private Article169.BE15.by_level Article169.BE15.rate_upper from Route56.E15
variable {N k q : ℕ}

/-- Integrate both fractions of the kernel with the same log evaluation. -/
private def ratio (b : ℝ) := b/lo * ((depth-lo)/(depth-b))

private theorem integrated (hn : threshold ≤ N) {b c u : ℝ}
    (hl : lo ≤ b) (hb : b ≤ 0.2945) (hlog : log (ratio b) ≤ c)
    (h : scale * (c + 1/lo*(2/10^28) + 1/(depth-b)*(1/10^28)) ≤ u) :
    (∑ q ∈ band N lo b, term N q) ≤ u := by
  have hl' : 0 < lo := by norm_num [lo]
  have hb' : b < depth := hb.trans_lt (by norm_num [depth])
  unfold ratio at hlog
  rw [log_mul (div_pos (hl'.trans_le hl) hl').ne'
    (div_pos (sub_pos.mpr (hl.trans_lt hb')) (sub_pos.mpr hb')).ne'] at hlog
  refine (A93N17.late hn (by norm_num [lo]) hl (hb.trans (by norm_num))).trans ?_
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (by norm_num [scale,depth])
  linarith only [hlog]

def zone (N k : ℕ) := band N lo (U18.endpoint k)

private theorem log1 : log (ratio (498543918 / 1838400000)) ≤ 0.067803063045362250 := by
  let y := ratio (498543918 / 1838400000)
  have h := Real.sum_range_sub_log_div_le (x := (y-1)/(y+1))
    (by norm_num [y,ratio,lo,depth]) 7
  norm_num [sum_range_succ,y,ratio,lo,depth] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem mass1 (hn : threshold ≤ N) :
    (∑ q ∈ zone N 1, term N q) ≤ 0.042049198506607944 := by
  rw [zone,U18.endpoint,show Pricing.cuts.getD 1 0 = 498543918 from rfl,Nat.cast_ofNat]
  exact integrated hn (by norm_num [lo]) (by norm_num) log1 (by norm_num [lo,scale,depth])

private theorem log5 : log (ratio (502191993 / 1838400000)) ≤ 0.083807874312098126 := by
  let y := ratio (502191993 / 1838400000)
  have h := Real.sum_range_sub_log_div_le (x := (y-1)/(y+1))
    (by norm_num [y,ratio,lo,depth]) 7
  norm_num [sum_range_succ,y,ratio,lo,depth] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem mass5 (hn : threshold ≤ N) :
    (∑ q ∈ zone N 5, term N q) ≤ 0.051974848702757967 := by
  rw [zone,U18.endpoint,show Pricing.cuts.getD 5 0 = 502191993 from rfl,Nat.cast_ofNat]
  exact integrated hn (by norm_num [lo]) (by norm_num) log5 (by norm_num [lo,scale,depth])

private theorem log19 : log (ratio (514960256 / 1838400000)) ≤ 0.140026322811425177 := by
  let y := ratio (514960256 / 1838400000)
  have h := Real.sum_range_sub_log_div_le (x := (y-1)/(y+1))
    (by norm_num [y,ratio,lo,depth]) 9
  norm_num [sum_range_succ,y,ratio,lo,depth] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem mass19 (hn : threshold ≤ N) :
    (∑ q ∈ zone N 19, term N q) ≤ 0.086839655608312846 := by
  rw [zone,U18.endpoint,show Pricing.cuts.getD 19 0 = 514960256 from rfl,Nat.cast_ofNat]
  exact integrated hn (by norm_num [lo]) (by norm_num) log19 (by norm_num [lo,scale,depth])

private theorem log15 : log (ratio (0.2945)) ≤ 0.257809548164365559 := by
  let y := ratio (0.2945)
  have h := Real.sum_range_sub_log_div_le (x := (y-1)/(y+1))
    (by norm_num [y,ratio,lo,depth]) 12
  norm_num [sum_range_succ,y,ratio,lo,depth] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem mass15 (hn : threshold ≤ N) :
    (∑ q ∈ band N lo 0.2945, term N q) ≤ 0.159884883967698788 := by
  exact integrated hn (by norm_num [lo]) (by norm_num) log15 (by norm_num [lo,scale,depth])

#print axioms mass19
#print axioms mass15

/-- The local difference is computed before taking absolute values. -/
def drift (N q : ℕ) := upperTest N q -
  Ideal53.price true N q ordinary (wide N q) (T09.X N)

def slack (N q : ℕ) := upperTest N q - S14.count N q

theorem slack_nn (hn : threshold ≤ N) (he : Even N) (q : ℕ) : 0 ≤ slack N q := by
  rw [slack,sub_nonneg,Prime55.count_eq]
  exact (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (wide N q)).2

def prices (N : ℕ) (f : ℕ → ℝ) :=
  0.5660377 * (∑ q ∈ zone N 1, f q) + 0.2264151 * (∑ q ∈ zone N 5, f q) +
    0.7924528 * (∑ q ∈ zone N 19, f q)

/-- Every rejected incidence occurs with the very same multiplicity as in R70. -/
theorem fees_exact (N : ℕ) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N = prices N (S14.count N) := by
  simp only [Top.feeAP,← U20.charge_ap]
  rw [V19.payment_eq_three,prices,zone,zone,zone,
    ← R70A11.exact_prefix,← R70A11.exact_prefix,← R70A11.exact_prefix,R70A11.refund]
  ring

private theorem transfer (N k : ℕ) :
    (∑ q ∈ zone N k, S14.count N q) + (∑ q ∈ zone N k, slack N q) -
      (∑ q ∈ zone N k, drift N q) = (∑ q ∈ zone N k, term N q) * BE11.base N := by
  rw [← sum_add_distrib,← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  have hp := (mem_filter.mp (mem_band.mp hq).1).2
  have hid : Ideal53.price true N q ordinary (wide N q) (T09.X N) =
      term N q * BE11.base N := by
    rw [Ideal53.price,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
    unfold term R70A12.mult BE11.base
    ring
  rw [slack,drift,hid]
  ring

theorem all_fees (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N +
      prices N (slack N) - prices N (drift N) ≤
      0.104385650413886829 * BE11.base N := by
  have h0 : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [fees_exact]
  unfold prices
  linarith only [transfer N 1,transfer N 5,transfer N 19,h0,
    mul_le_mul_of_nonneg_right (mass1 hn) h0,mul_le_mul_of_nonneg_right (mass5 hn) h0,
    mul_le_mul_of_nonneg_right (mass19 hn) h0]

private theorem late (hn : threshold ≤ N) : zone N 19 ⊆ G19.late N := by
  apply Article169.R70A11.late hn
  rw [U18.endpoint,show Pricing.cuts.getD 19 0 = 514960256 from rfl,Nat.cast_ofNat]
  norm_num

private theorem nested (hk : U18.endpoint k ≤ U18.endpoint 19) : zone N k ⊆ zone N 19 := by
  intro q hq
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
  exact mem_band.mpr ⟨hp,hd,hl,hu.trans_le hk⟩

private theorem last : band N A93N13.lo A93N13.hi ⊆ zone N 19 := by
  intro q hq
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
  refine mem_band.mpr ⟨hp,hd,le_trans (by norm_num [lo,A93N13.lo]) hl,?_⟩
  rw [U18.endpoint,show Pricing.cuts.getD 19 0 = 514960256 from rfl,Nat.cast_ofNat]
  exact hu

private theorem rate15 (hq : q ∈ zone N 19) : rate (Tables.level N q) = 3.1698113 := by
  rw [Article169.R70A11.tag hq]
  norm_num [rate,Duo55.fee,V20.debits,List.getD]

def singles (N : ℕ) :=
  ∑ q ∈ G19.late N, rate (Tables.level N q) * slack N q

/-- The same survivor shortfall was discarded in each of two upper bounds. -/
theorem slot18 (hn : threshold ≤ N) (he : Even N) :
    3.9622641 * A93N13.overcount N ≤ singles N + prices N (slack N) := by
  have h1 : 0 ≤ ∑ q ∈ zone N 1, slack N q := sum_nonneg fun q _ ↦ slack_nn hn he q
  have h5 : 0 ≤ ∑ q ∈ zone N 5, slack N q := sum_nonneg fun q _ ↦ slack_nn hn he q
  have h19 : A93N13.overcount N ≤ ∑ q ∈ zone N 19, slack N q :=
    sum_le_sum_of_subset_of_nonneg last fun q _ _ ↦ slack_nn hn he q
  have hs : 3.1698113 * (∑ q ∈ zone N 19, slack N q) ≤ singles N := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (late hn)
      (fun q _ _ ↦ mul_nonneg (BD19.rate_nonneg _) (slack_nn hn he q)))
    exact sum_le_sum fun q hq ↦ by rw [rate15 hq]
  unfold prices
  linarith only [h1,h5,h19,hs]

#print axioms fees_exact
#print axioms all_fees
#print axioms slot18

/-- Absolute error on the whole tariff interval and on the final subinterval. -/
def variation (N : ℕ) := ∑ q ∈ zone N 19, |drift N q|
def lastErr (N : ℕ) := ∑ q ∈ band N A93N13.lo A93N13.hi, |drift N q|
def negative (N : ℕ) := ∑ q ∈ zone N 19, (|drift N q| - drift N q)

private theorem early5 : zone N 5 ⊆ zone N 19 := by
  apply nested
  norm_num [U18.endpoint,Pricing.cuts,List.getD]

private theorem early1 : zone N 1 ⊆ zone N 5 := by
  intro q hq
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
  exact mem_band.mpr ⟨hp,hd,hl,hu.trans_le (by norm_num [U18.endpoint,Pricing.cuts,List.getD])⟩

private theorem apart : Disjoint (zone N 5) (band N A93N13.lo A93N13.hi) := by
  refine disjoint_left.mpr fun q hq hq' ↦ ?_
  have h : U18.endpoint 5 ≤ A93N13.lo := by
    norm_num [U18.endpoint,Pricing.cuts,List.getD,A93N13.lo]
  exact (mem_band.mp hq).2.2.2.not_ge (h.trans (mem_band.mp hq').2.2.1)

/-- The previous two prefixes do not spend any of the final slot's error. -/
theorem disjoint_error (N : ℕ) :
    prices N (drift N) + 0.7924528 * (lastErr N + negative N) ≤
      1.5849056 * variation N := by
  have h1 : (∑ q ∈ zone N 1, drift N q) ≤ ∑ q ∈ zone N 5, |drift N q| :=
    (sum_le_sum fun q _ ↦ le_abs_self (drift N q)).trans
      (sum_le_sum_of_subset_of_nonneg early1 (fun _ _ _ ↦ abs_nonneg _))
  have h5 : (∑ q ∈ zone N 5, drift N q) ≤ ∑ q ∈ zone N 5, |drift N q| :=
    sum_le_sum fun q _ ↦ le_abs_self _
  have h : (∑ q ∈ zone N 5, |drift N q|) + lastErr N ≤ variation N := by
    rw [lastErr,← sum_union apart]
    exact sum_le_sum_of_subset_of_nonneg (union_subset early5 last) fun _ _ _ ↦ abs_nonneg _
  unfold variation at h ⊢
  rw [negative,sum_sub_distrib,prices]
  linarith only [h1,h5,h]

theorem variation_le (hn : threshold ≤ N) (he : Even N) :
    variation N ≤ 5.04e-13 * H N := by
  have hs : zone N 19 ⊆ C89N02.marks N := by
    intro q hq
    obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
    refine mem_band.mpr ⟨hp,hd,le_trans (by norm_num [ordinary,lo]) hl,hu.trans_le ?_⟩
    norm_num [U18.endpoint,Pricing.cuts,List.getD]
  exact (sum_le_sum_of_subset_of_nonneg hs
    (f := fun q ↦ |drift N q|) (fun _ _ _ ↦ abs_nonneg _)).trans (C89N02.fullBV hn he)

/-- All AP tariffs with their existing refund and all local upper-test overcounts. -/
theorem fees_with_refund (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N + prices N (slack N) +
      0.7924528 * (lastErr N + negative N) < 1.346819094204063 * H N := by
  have h := all_fees hn he
  unfold BE11.base at h
  linarith only [h,disjoint_error N,variation_le hn he,Triples74.scale hn he,P13.hpos (above hn)]

/-- Absorb the signed AP discrepancies into the singleton reserve on the
same primes. The two tariff differences away from slot 18 are kept separate. -/
theorem absorb (hn : threshold ≤ N) :
    prices N (drift N) + 10.0754718 * variation N + 0.7924528 * lastErr N +
      3.9622641 * negative N ≤ A79N17.singleCredit N := by
  have hs : 11.6603774 * variation N + 3.1698113 * negative N ≤
      A79N17.singleCredit N := by
    unfold A79N17.singleCredit
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (late hn) (fun q _ _ ↦ ?_))
    · unfold variation negative
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun q hq ↦ ?_
      rw [rate15 hq]
      change 11.6603774 * |drift N q| + 3.1698113 * (|drift N q| - drift N q) ≤
        14.8301887 * |drift N q| - 3.1698113 * drift N q
      exact le_of_eq (by ring)
    · exact sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_left (le_abs_self _) (BD19.rate_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (Article169.BE15.rate_upper _) (abs_nonneg _)))
  linarith only [hs,disjoint_error N]

#print axioms fees_with_refund
#print axioms absorb

open private Article169.R66A17.bounds from R66A17
open private Article169.C89N02.old_eq from C89N02
open private Article169.R70A12.exact_factor Article169.R70A12.normalized_lower from R70A12
/-- Reprice the entire parent singleton interval containing the charged primes. -/
private theorem parent (hn : threshold ≤ N) : J12a.band N 15 ⊆ band N lo 0.2945 := by
  have h0 : Range52.edge 15 = lo := by
    unfold Range52.edge
    rw [show Tables.edges.getD 15 0 = 1051/4000 by decide +kernel]
    norm_num [lo]
  have h1 : Range52.edge (15+1) = 0.2945 := by
    unfold Range52.edge
    rw [show Tables.edges.getD (15+1) 0 = 589/2000 by decide +kernel]
    norm_num
  intro q hq
  have hb := BL09.band_subset hn (by decide : 15 < 16) hq
  rw [h0,h1] at hb
  obtain ⟨pr,hl,hu⟩ := Article169.R66A17.bounds hn hb
  have hp := (mem_filter.mp hq).1
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hlt : (q:ℝ) < N := (Prime55.facts hn hp).2.2.2.trans_le
    ((rpow_le_rpow_of_exponent_le hN (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (rpow_one _))
  exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hlt),pr⟩,
    (mem_filter.mp hp).2,hl,hu⟩

private theorem term_nn (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ band N lo 0.2945) :
    0 ≤ term N q := by
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
  have hn' : q ∈ G19.late N := by
    rw [← Article169.C89N02.old_eq hn]
    exact mem_band.mpr ⟨hp,hd,le_trans (by norm_num [lo,ordinary]) hl,hu⟩
  unfold term R70A12.mult wide
  rw [Article169.R70A12.exact_factor hn hn' (by norm_num)]
  have h1 : 1 ≤ (0.499899999999 - log q / log N)*11.49 := by
    unfold size at hu
    linarith only [hu]
  have hx := Article169.R70A12.normalized_lower h1
  have hf := nonneg_of_mul_nonneg_right (le_trans (by norm_num) hx) (zero_lt_one.trans_le h1)
  have heps : 0 ≤ Mertens52.eps := by unfold Mertens52.eps; positivity
  exact div_nonneg (add_nonneg hf (mul_nonneg (by norm_num) heps))
    (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hp).2.one_le))

theorem singleton_integral (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, rate (Tables.level N q) * term N q) ≤ 13.674554258254246079 := by
  rw [← Article169.BE15.by_level hn (term N)]
  have h := B90N11.tariff
  rw [sum_range_succ _ 15] at h ⊢
  have ha : (∑ i ∈ range 15, rate i * ∑ q ∈ J12a.band N i, term N q) ≤
      ∑ i ∈ range 15, rate i * (A90N06.budget i:ℝ) :=
    sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (A90N06.band_mass hn ((mem_range.mp hi).trans (by decide))) (BD19.rate_nonneg i)
  have hb : (∑ q ∈ J12a.band N 15, term N q) ≤ 0.159884883967698788 :=
    (sum_le_sum_of_subset_of_nonneg (parent hn) (fun _ hq _ ↦ term_nn hn hq)).trans (mass15 hn)
  have hr : rate 15 = 3.1698113 := by
    norm_num [rate,Duo55.fee,V20.debits,List.getD]
  have hb' : (A90N06.budget 15:ℝ) = 0.15988491152638 := by
    norm_num [A90N06.budget,List.getD]
  rw [hr,hb'] at h
  rw [hr]
  linarith only [h,ha,hb]

/-- Unlike a majorization by the real AP test, keep its entire pointwise
excess. This term can be combined with the same excess in the AP fee. -/
theorem singleton_price (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N + A79N17.singleCredit N + singles N ≤
      13.674554258254246079 * (T09.X N * Q11.density (small N ordinary)) +
      14.8301887 * B76N17.singleErr N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (singleton_integral hn) hbase) le_rfl)
  simp only [Duo55.singles,Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) + _ + _ ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  unfold A79N17.singleCredit B76N17.singleErr singles
  rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hq' := (Prime55.facts hn hq).1
  have hp : Ideal53.price true N q ordinary (wide N q) (T09.X N) =
      term N q * BE11.base N := by
    rw [Ideal53.price,Nat.totient_prime hq',Nat.cast_sub hq'.one_le,Nat.cast_one]
    unfold term R70A12.mult BE11.base
    ring
  unfold slack upperTest Article169.A79N17.delta excess
  rw [hp]
  unfold BE11.base
  exact le_of_eq (by ring)

#print axioms singleton_integral
#print axioms singleton_price

/-- Transfer left after paying the signed AP discrepancies from singleton credits. -/
def recovered (N : ℕ) :=
  singles N + prices N (slack N) + A79N17.singleCredit N - prices N (drift N) +
    6.6025115 * B76N17.singleErr N

theorem recovered_ge (hn : threshold ≤ N) (he : Even N) :
    3.9622641 * A93N13.overcount N + 10.0754718 * variation N +
      0.7924528 * lastErr N + 3.9622641 * negative N + 6.6025115 * B76N17.singleErr N ≤
      recovered N := by
  unfold recovered
  linarith only [absorb hn,slot18 hn he]

theorem recovered_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ recovered N := by
  have h1 : 0 ≤ variation N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ lastErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ negative N := sum_nonneg fun _ _ ↦ sub_nonneg.mpr (le_abs_self _)
  have h4 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [recovered_ge hn he,A93N13.overcount_nonneg hn he,h1,h2,h3,h4]

def fees (N : ℕ) := ∑ i ∈ range 19, Top.feeAP N i

section Ledger
open A85N12 (Account)
open B90N11 (root joint_error)
open A86N17 (rest pairCredit splitSaving saved)
open A78N17 (plus00)
open Next75A17 (tripleErr pureErr)
open B76N17 (singleErr)
open A79N17 (singleCredit)
open A80N17 (wideErr)
open private Article169.A86N17.reserve_price Article169.A86N17.local_loss from A86N17
open private Article169.Next75A17.fee Article169.Next75A17.base
  Article169.Next75A17.base_id Article169.Next75A17.full from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

/- Replay A93N09.biasedCore with the stronger singleton bound. Its slack
cannot be added after the original singleton majorization has been used. -/
set_option maxHeartbeats 70000000 in
private theorem core (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3 + 0.000000087355819118287) *
        (T09.X N * Q11.density (small N ordinary)) +
      singles N + rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N +
      11.6595771 * A93N09.excess N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N -
      18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
    change _ ≤ BQ16.diag N 0
    unfold A93N09.excess A93N09.benchmark
    exact le_of_eq (by ring)
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn,R64A01.price hn]
  linarith only [Article169.A86N17.reserve_price hn he,h00,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he,Article169.Side75A17.tri01_local hn he,
    Article169.Side75A17.tri10_local hn he,Article169.Side75A17.cube1_local hn he,
    Article169.Side75A17.tri12_local hn he,Article169.Side75A17.tri20_local hn he,
    Article169.Side75A17.tri21_local hn he,root a hn he,singleton_price hn he,
    Article169.Next75A17.full hn he,Article169.A86N17.local_loss N]

/-- Subtract the AP price before replacing the common density by its lower bound. -/
private theorem net (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    65.49471865138655468779 * (H N + H N / log N) +
      recovered N + fees N + R70A11.refund N + rest N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N +
      A86N17.splitSaving N + A93N09.gain N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  have h := all_fees hn he
  have hb := A93N16.base_two hn he
  unfold BE11.base at h hb
  unfold recovered fees A93N09.gain A86N17.splitSaving
  have hp := P13.hpos (above hn)
  linarith only [core a hn he,Article169.Next75A17.base_id N,h,hb,
    joint_error a hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    65.494731854878779467934 * H N + 65.49473185509567021479 * (H N / log N) +
      23.3191542 * plus00 N + A93N09.gain N + recovered N +
      fees N + R70A11.refund N + rest N + pairCredit N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := net a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  unfold A85N12.full at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N),
    A93N03.slack hn he,A93N03.pure_slack hn he]
end Ledger

#print axioms recovered_ge
#print axioms recovered_nn
#print axioms signed

/-- Amount that can be spent in addition to Rows93.limit, in the same units
as the five angular rank sums. The old refund is already part of that limit. -/
def boost (N : ℕ) :=
  0.00000123526758028893 * H N + recovered N + A86N17.rest N + A86N17.pairCredit N

theorem boost_ge (hn : threshold ≤ N) (he : Even N) :
    0.00000123526758028893 * H N + 3.9622641 * A93N13.overcount N +
      10.0754718 * variation N + 0.7924528 * lastErr N + 3.9622641 * negative N +
      6.6025115 * B76N17.singleErr N ≤ boost N := by
  unfold boost
  linarith only [recovered_ge hn he,A86N17.rest_nn hn,A86N17.pairCredit_nonneg N]

theorem boost_floor (hn : threshold ≤ N) (he : Even N) :
    0.00000123526758028893 * H N ≤ boost N := by
  unfold boost
  linarith only [recovered_nn hn he,A86N17.rest_nn hn,A86N17.pairCredit_nonneg N]

open Article169.Angle Article169.Tables

theorem lower (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Pooled92.fee N) * H N + Rows93.gain N + boost N +
      fees N + R70A11.refund N - 1.346819149488740 * H N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hlog : 0 < log N := by linarith only [K15.huge hn]
  have hl : H N / log N ≤ 1e-23 * H N := by
    rw [div_le_iff₀ hlog]
    linarith only [mul_le_mul_of_nonneg_left
      (show (1e23:ℝ) ≤ log N by linarith only [K15.huge hn]) hp.le]
  have h : (R - 18 * Pooled92.fee N) * H N =
      (R - 18 * 1.528047395792079529) * H N + Pooled92.saved N := by
    unfold Pooled92.fee
    field_simp [hp.ne']
    ring
  rw [h]
  unfold R Pooled92.saved Rows93.gain A93N03.gain boost
  linarith only [signed hn he,hp,hl]

theorem total_eq (N : ℕ) : Top.total N = Rows93.ranks N + fees N := by
  unfold Top.total Rows93.ranks fees
  congr 1
  symm
  refine sum_subset (fun i hi ↦ mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
    (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho ↦ ?_)
  simp only [mem_Ico] at hi ho
  exact Five.vanish N (by omega) (by omega)

open Budget64 (edgeFee)
open A93N10 (defect hits)

/-- Same five ranks and edge correction as Rows93.ranked. -/
theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.limit N + boost N - Rows93.ranks N) / 18 <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (le_refl (edgeFee N)))
  have heq : edgeFee N * H N = Pooled92.estimate N * H N + defect N - (hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  unfold Rows93.limit Rows93.cap Pooled92.cap Pooled92.room
  linarith only [ht,lower hn he,hu,heq,Ledger65.balance hn false,hp,total_eq N]

#print axioms boost_ge
#print axioms boost_floor
#print axioms lower
#print axioms total_eq
#print axioms ranked

/- Local positive parts. A loss at one prime does not erase a surplus paid on another. -/
def ideal (N q : ℕ) := Ideal53.price true N q ordinary (wide N q) (T09.X N)

def shortfall (N q : ℕ) := max 0 (ideal N q - S14.count N q)

def liveShortfall (N q : ℕ) := max 0 (ideal N q - ((U20.fiber N q).card:ℝ))

private theorem local_bound (hn : threshold ≤ N) (he : Even N) (q : ℕ) :
    shortfall N q ≤ slack N q + (|drift N q| - drift N q) / 2 := by
  apply max_le
  · exact add_nonneg (slack_nn hn he q)
      (div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num))
  · have h := neg_le_abs (drift N q)
    unfold drift at h ⊢
    unfold ideal slack
    linarith only [h]

private theorem zone_bound (hn : threshold ≤ N) (he : Even N) (hk : zone N k ⊆ zone N 19) :
    (∑ q ∈ zone N k, shortfall N q) ≤ (∑ q ∈ zone N k, slack N q) + negative N / 2 := by
  have hs : (∑ q ∈ zone N k, (|drift N q| - drift N q)) ≤ negative N :=
    sum_le_sum_of_subset_of_nonneg hk fun _ _ _ ↦ sub_nonneg.mpr (le_abs_self _)
  refine (sum_le_sum fun q _ ↦ local_bound hn he q).trans ?_
  rw [sum_add_distrib,← sum_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hs (by norm_num))

/-- Combined charges on the same eligible primes. The AP coefficients stack
on the two shorter prefixes, and the parent label contributes 3.1698113. -/
def localCharge (N : ℕ) :=
  prices N (shortfall N) + 3.1698113 * ∑ q ∈ zone N 19, shortfall N q

def errorCredit (N : ℕ) :=
  10.0754718 * variation N + 0.7924528 * lastErr N +
    1.58490565 * negative N + 6.6025115 * B76N17.singleErr N

theorem local_absorption (hn : threshold ≤ N) (he : Even N) :
    localCharge N + errorCredit N ≤ recovered N := by
  have hs : 3.1698113 * (∑ q ∈ zone N 19, slack N q) ≤ singles N := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (late hn)
      (fun q _ _ ↦ mul_nonneg (BD19.rate_nonneg _) (slack_nn hn he q)))
    exact sum_le_sum fun q hq ↦ by rw [rate15 hq]
  have ha := absorb hn
  unfold localCharge errorCredit recovered
  unfold prices at ha ⊢
  linarith only [ha,hs,zone_bound hn he (early1.trans early5),
    zone_bound hn he early5,zone_bound hn he (k:=19) (Subset.refl _)]

theorem errorCredit_nn (N : ℕ) : 0 ≤ errorCredit N := by
  have h1 : 0 ≤ variation N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ lastErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ negative N := sum_nonneg fun _ _ ↦ sub_nonneg.mpr (le_abs_self _)
  have h4 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold errorCredit
  positivity

theorem local18 (N : ℕ) :
    3.9622641 * (∑ q ∈ band N A93N13.lo A93N13.hi, shortfall N q) ≤ localCharge N := by
  have ht : (∑ q ∈ band N A93N13.lo A93N13.hi, shortfall N q) ≤
      ∑ q ∈ zone N 19, shortfall N q :=
    sum_le_sum_of_subset_of_nonneg last fun _ _ _ ↦ le_max_left _ _
  have h (i : ℕ) : 0 ≤ ∑ q ∈ zone N i, shortfall N q := sum_nonneg fun _ _ ↦ le_max_left _ _
  unfold localCharge prices
  linarith only [ht,h 1,h 5]

open private Article169.R70A11.fibers from R70A11
open private Article169.R66A17.pool_of_live from R66A17

private theorem live_le (N q : ℕ) : ((U20.fiber N q).card:ℝ) ≤ S14.count N q := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hl,hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr
    ⟨mem_filter.mpr ⟨Article169.R66A17.pool_of_live hl,(mem_filter.mp hl).2.1⟩,hd⟩

private theorem live_zone (N k : ℕ) :
    (∑ q ∈ zone N k, liveShortfall N q) ≤
      (∑ q ∈ zone N k, shortfall N q) + R70A11.excluded N k := by
  have h := R70A11.exact_prefix N k
  rw [Article169.R70A11.fibers] at h
  unfold zone
  rw [eq_sub_of_add_eq' h,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ max_le ?_ ?_
  · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr (live_le N q))
  · unfold shortfall
    linarith only [le_max_right (0:ℝ) (ideal N q - S14.count N q)]

/-- A joint positive-part charge on survivors and actual live fibers. Only the
live part uses the refund. Its parent term still uses the survivor counts. -/
def combined (N : ℕ) :=
  prices N (liveShortfall N) + 3.1698113 * ∑ q ∈ zone N 19, shortfall N q

theorem one_refund (N : ℕ) : combined N ≤ localCharge N + R70A11.refund N := by
  unfold combined localCharge prices R70A11.refund
  linarith only [live_zone N 1,live_zone N 5,live_zone N 19]

theorem combined_absorption (hn : threshold ≤ N) (he : Even N) :
    combined N + errorCredit N ≤ recovered N + R70A11.refund N := by
  linarith only [one_refund N,local_absorption hn he]

/-- Direct substitution for Rows93.ranked with survivor positive parts removed
from the five-rank sum and no change to Rows93.limit. -/
theorem ranked_local (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rows93.limit N + 0.00000123526758028893 * H N + errorCredit N -
        (Rows93.ranks N - localCharge N)) / 18 < (D b170 N:ℝ) := by
  have h := ranked hn he
  unfold boost at h
  linarith only [h,local_absorption hn he,A86N17.rest_nn hn,A86N17.pairCredit_nonneg N]

#print axioms local_absorption
#print axioms local18
#print axioms one_refund
#print axioms combined_absorption
#print axioms ranked_local

/-- Joint live and survivor version. Use cap here, since limit already
includes the refund that converts the AP part to live shortfalls. -/
theorem ranked_combined (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rows93.cap N - 1.34681791422115971107 * H N + errorCredit N -
        (Rows93.ranks N - combined N)) / 18 < (D b170 N:ℝ) := by
  have h := ranked_local hn he
  unfold Rows93.limit at h
  linarith only [h,one_refund N]

/-- The last-slot residual alone, with all earlier credits left unused. -/
theorem ranked18 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rows93.limit N + 0.00000123526758028893 * H N -
        (Rows93.ranks N - 3.9622641 *
          ∑ q ∈ band N A93N13.lo A93N13.hi, shortfall N q)) / 18 < (D b170 N:ℝ) := by
  linarith only [ranked_local hn he,local18 N,errorCredit_nn N]

#print axioms errorCredit_nn
#print axioms ranked_combined
#print axioms ranked18
end Article169.A94N13
