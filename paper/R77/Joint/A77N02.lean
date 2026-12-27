import Sieve76
import B76N02

/-! The double-low part of Sieve76.marked.
We charge each low prime at its share of the two-label table, subtracting
all nineteen Angular deductions on band 15.  The logarithmic budget of
the two high primes also gives a separate rank-four settlement. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
open scoped Classical
namespace Article169.A77N02
open Finset Real Sift Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve
open A76N10 (smallRanks emptyRows)
open private Article169.BQ12.incl Article169.BQ12.single Article169.BQ12.labels from Route60.Q12
open private Article169.R66A03.budget from R66A03
open private Article169.A76N10.shared_error from A76N10
open private Article169.B76N10.rows from B76N10
open private Article169.BE15.level_lt from Route56.E15
open private Article169.U18.union_prefix from Article169.U18
open private Article169.R66A17.bounds Article169.R66A17.subset_block Article169.R66A17.moment
  Article169.R66A17.reciprocal_lower Article169.R66A17.kernel Article169.R66A17.cost
  Article169.R66A17.split_cost from R66A17
attribute [local irreducible] Mertens52.eps
variable {N p q i k : ℕ} {a b : ℝ}

/-- All the nonempty rows of ranks 3,4 with exactly two low entries. -/
def rows (N : ℕ) := (smallRanks N).filter fun p => (V20.low N (N-p)).length = 2
def bill (N : ℕ) := ∑ p ∈ rows N, U20.residual N (N-p)
def four (N : ℕ) := (rows N).filter fun p => (N-p).primeFactorsList.length = 4

private def full (i : ℕ) : ℕ :=
  [0,1,1,1,1,1,1,1,1,1,1,2830189,11886792,19811321,27735849,58301887].getD i 0
private def fee (i : ℕ) : ℕ := full i - if i = 15 then 15849056 else 0

-- At rank four the two high entries use at least 2 * 0.2945.
open private Article169.B76N06.unitsDue from B76N06
private def roundFee (i j : ℕ) := Article169.B76N06.unitsDue ([i,j].map BG12.bin) / 10000000

private def floorAt (t : Fin 3) (i : ℕ) : ℕ :=
  if i = 15 then [4830396,4985439,5149602].getD t.val 0 else Z18.lowerPrice i
private def applied (t : Fin 3) : ℕ := [13584905,7924528,0].getD t.val 0

private def pairTest (i j : ℕ) : Prop :=
  units [i,j] ≤ (full i : ℤ) + full j ∧
  (∀ t : Fin 3, floorAt t i + floorAt t j < 7555824 →
    (units [i,j] - (roundFee i j : ℤ) - applied t) * 18384000 ≤
      130000000 * max 0 ((floorAt t i:ℤ) + floorAt t j - 4803740))

set_option maxHeartbeats 600000000 in
private theorem checked : ∀ i j : Fin 16, i.val ≤ j.val → pairTest i.val j.val := by
  unfold pairTest
  decide +kernel

private theorem test (hp : p ∈ rows N) :
    ∃ i j : ℕ, i < 16 ∧ j < 16 ∧ V20.low N (N-p) = [i,j] ∧ pairTest i j := by
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ V20.low N (N-p), i < 16 := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hl := (mem_filter.mp hp).2
  generalize V20.low N (N-p) = l at hs hb hl ⊢
  match l with
  | [i,j] =>
    have hi := hb i (by simp)
    have hj := hb j (by simp)
    exact ⟨i,j,hi,hj,rfl,checked ⟨i,hi⟩ ⟨j,hj⟩ (by simpa using hs)⟩
  | [] | [_] | _::_::_::_ => simp at hl

private theorem late_error (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, excess N (BL18.radius N) q) ≤ 1.000001 * totalErr N := by
  refine Article169.A76N10.shared_error hn he _ _ ?_ (BD19.admissible hn)
  intro q h
  obtain ⟨hp,hc,hs,_⟩ := Prime55.facts hn h
  exact ⟨hp.pos,hc,hs⟩

private def price (N p : ℕ) := Article169.BQ12.single fee (V20.low N (N-p))

private theorem num :
    (∑ i ∈ range 16, (fee i:ℚ) / 10^7 * Article169.R66A03.budget i) ≤
       1.000237000143 := by decide +kernel

private theorem general_price (hn : threshold ≤ N) (he : Even N)
    (f : ℕ → ℕ) (hf : ∀ i : Fin 16, f i.val ≤ 42452831) (c : ℚ)
    (hc : 0 ≤ (c:ℝ))
    (hnumQ : (∑ i ∈ range 16, (f i:ℚ) / 10^7 * Article169.R66A03.budget i) ≤ c) :
    (∑ p ∈ V20.survivors N, Article169.BQ12.single f (V20.low N (N-p))) ≤
      (c:ℝ) * (12.902353 * H N) + 4.24528735 * totalErr N := by
  let w (i : ℕ) := (f i:ℝ) / 10^7
  have hw : ∀ i, 0 ≤ w i := fun i => by unfold w; positivity
  have hv : ∀ i, i < 16 → w i ≤ 4.2452831 := by
    intro i hi
    have hu : (f i:ℝ) ≤ 42452831 := by exact_mod_cast hf ⟨i,hi⟩
    unfold w
    linarith
  have trans :
      (∑ p ∈ V20.survivors N, Article169.BQ12.single f (V20.low N (N-p))) =
        ∑ i ∈ range 16, w i * J12a.bandCount N i := by
    rw [BD13.by_level hn]
    simp only [S14.count,← sum_boole,mul_sum]
    rw [sum_comm (s := Thin.latePrimes N)]
    refine sum_congr rfl fun p hp => ?_
    have hr := (mem_filter.mp hp).2
    have h := ((F09.low_perm hn hr).map f).sum_eq
    have ht : ((N-p).primeFactors.filter fun q ↦ q ∈ Thin.latePrimes N) =
        (Thin.latePrimes N).filter fun q ↦ q ∣ N-p := by
      ext q
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨h.2,Nat.dvd_of_mem_primeFactors h.1⟩,fun h ↦
        ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1,h.2,(zero_lt_one.trans hr.1).ne'⟩,h.1⟩⟩
    rw [Article169.BQ12.single,h,ht,List.map_map,sum_map_toList,Nat.cast_sum,sum_div,sum_filter]
    simp only [Function.comp_apply,mul_ite,mul_one,mul_zero,w]
  have byLevel (f : ℕ → ℝ) :
      (∑ i ∈ range 16, w i * ∑ q ∈ J12a.band N i, f q) =
        ∑ q ∈ G19.late N, w (level N q) * f q := by
    simp only [J12a.band,sum_filter,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun q hq => by simp [Article169.BE15.level_lt hn hq]
  have hnum := (Rat.cast_le (K := ℝ)).mpr hnumQ
  push_cast at hnum
  have hm : (∑ q ∈ G19.late N, w (level N q) * (BD19.multiplier N q / ((q:ℝ)-1))) ≤
      (c:ℝ) := by
    rw [← byLevel]
    refine le_trans (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (R66A03.band_mass hn (mem_range.mp hi)) (hw i)) ?_
    exact hnum
  have hmain := (mul_le_mul_of_nonneg_right hm
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans
      (mul_le_mul_of_nonneg_left (Integrated56.product hn he) hc)
  have herr := mul_le_mul_of_nonneg_left (late_error hn he) (by norm_num : (0:ℝ) ≤ 4.2452831)
  rw [trans]
  simp only [Band55.count_band]
  rw [byLevel]
  refine le_trans ?_ ((add_le_add hmain herr).trans ?_)
  · rw [sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N))
      (hw (level N q))).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (hv _ (Article169.BE15.level_lt hn hq)) (abs_nonneg _))
    unfold Charge55.scalar BD19.multiplier
    ring
  · linarith only [P13.hpos (above hn),Band55.total_nonneg N]

private theorem price_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, price N p) ≤
      12.905411 * H N + 4.24528735 * totalErr N := by
  have h := general_price hn he fee (by decide +kernel) _ (by norm_num) num
  push_cast at h
  unfold price
  linarith only [h,P13.hpos (above hn)]

-- Secant estimates adapted from R70A11, extended through the end of label 15.
private theorem late (hn : threshold ≤ N) (ha : 0.262 ≤ a) (hb : b ≤ 0.2945) :
    V04.band N a b ⊆ G19.late N := by
  intro q hq
  obtain ⟨hp, hd, hl, hu⟩ := V04.mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨F18.mem_late.mpr ⟨pr, ?_, (F18.low_iff (above hn) pr).mp ?_⟩, hd⟩
  · by_contra! h
    have hm : q ∈ small N ordinary := by
      rw [R55.small_eq hn]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h, pr⟩, hd⟩
    exact (mem_filter.mp hm).2.1.not_ge (le_trans ((by norm_num [ordinary] : ordinary ≤ 0.262).trans ha) hl)
  · by_contra! h
    have ht := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp h
    change (((589 : ℚ) / 2000 : ℚ) : ℝ) ≤ V04.size N q at ht
    push_cast at ht
    linarith only [ht, hu, hb]

private theorem panel (hn : threshold ≤ N) (ha : 0.262 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.2945)
    (u : ℝ) (hu : 4.000506 / ((0.499899-a)*(0.499899-b)) *
      (b-a+1/10^12 - (a+b-0.499899) * (2*((b-a)/(b+a)) - 2/10^12)) ≤ u) :
    Article169.R66A17.cost N a b ≤ u := by
  let c := a+b-0.499899
  let m := 4.000506 / ((0.499899-a)*(0.499899-b))
  have hc : 0 ≤ c := by unfold c; linarith
  have ha' : 0 < 0.499899-a := by linarith
  have hb' : 0 < 0.499899-b := by linarith
  have hm : 0 ≤ m := by unfold m; positivity
  have h1 := Article169.R66A17.moment hn (by linarith : 0.01 ≤ a) hab
  have h2 := Article169.R66A17.reciprocal_lower hn (by linarith : 0.01 ≤ a) hab (by linarith)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sub_le_sub h1
    (mul_le_mul_of_nonneg_left h2 hc)) hm).trans hu)
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hp, hl, hr⟩ := Article169.R66A17.bounds hn hq
  have hx : 0 < 0.499899 - V04.size N q := by linarith
  rw [mul_one_div, ← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  unfold Article169.R66A17.kernel m c
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hx (mul_pos ha' hb')]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)]

private theorem scalar_tail (hn : threshold ≤ N) (he : Even N) (ha : 0.262 ≤ a) (hb : b ≤ 0.2945)
    (hq : q ∈ V04.band N a b) :
    Charge55.scalar N (BL18.radius N q) ≤ Article169.R66A17.kernel (V04.size N q) *
      (0.999998799 * H N) := by
  obtain ⟨hp, _, hq₀, hq₁⟩ := V04.mem_band.mp hq
  have hq₀ := ha.trans hq₀
  have hq₁ := hq₁.trans_le hb
  let x := V04.size N q
  let t := (0.499899 - x) * 1149 / 100
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hq' : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hp).2.pos
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hx : 0 < 0.499899 - x := by unfold x; linarith only [hq₁]
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 3 := by unfold t x; linarith only [hq₀]
  have hd : (N:ℝ)^(0.499899 - x) ≤ BL18.radius N q := by
    rw [BL18.radius, rpow_sub h0, show (N:ℝ)^x = q by
      unfold x
      rw [rpow_def_of_pos h0, V04.size, mul_div_cancel₀ _ hl.ne', exp_log hq']]
  have hF : buchstabF cBuchstab t ≤ 3.562588 / t := by
    rw [buchstabF_on_zero_three _ ht hu]
    exact div_le_div_of_nonneg_right BD07.constant_upper ht.le
  have hf : Kernel53.factor true N ordinary (BL18.radius N q) ≤ 3.562591 / t := by
    refine (BL07.ordinary_le hn hd ht (by unfold t ordinary; exact le_of_eq (by ring)) hF).trans ?_
    rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ ht]
    linarith only [hu]
  have hdens := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num [ordinary] : 0.01 ≤ ordinary) (by norm_num [ordinary]))
  have hden0 := (positive_density he ordinary).le
  unfold Charge55.scalar
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hden0)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (R66A03.mass_le hn) (mul_le_mul_of_nonneg_right hdens
    (by positivity : 0 ≤ 3.562591 / t)) (by positivity) (by positivity)).trans ?_
  calc
    _ = (1.000000000001 * 1.12291902 * 3.562591) / (0.499899-x) * H N := by
      unfold t ordinary H
      field_simp
    _ ≤ (4.000506 * 0.999998799) / (0.499899-x) * H N :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hx.le)
        (P13.hpos (above hn)).le
    _ = _ := by unfold Article169.R66A17.kernel x; ring

def tailCount (N k : ℕ) := ∑ q ∈ V04.band N (U18.endpoint k) 0.2945, S14.count N q

private theorem tail_bound (hn : threshold ≤ N) (he : Even N) {u : ℝ}
    (ha : 0.262 ≤ U18.endpoint k)
    (hc : Article169.R66A17.cost N (U18.endpoint k) 0.2945 ≤ u) :
    tailCount N k ≤ u * (0.999998799 * H N) + 1.000001 * totalErr N := by
  have sub := late hn ha (le_refl 0.2945)
  have herr : (∑ q ∈ V04.band N (U18.endpoint k) 0.2945,
      Charge55.excess N (BL18.radius N) q) ≤ 1.000001 * totalErr N :=
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦ abs_nonneg _).trans (late_error hn he)
  have hH := P13.hpos (above hn)
  have hm : (∑ q ∈ V04.band N (U18.endpoint k) 0.2945,
      Article169.R66A17.kernel (V04.size N q) / ((q:ℝ)-1)) ≤ u := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.R66A17.subset_block hn) ?_) hc
    intro q hq _
    obtain ⟨hp, _, hu⟩ := Article169.R66A17.bounds hn hq
    have hpos : 0 < 0.499899 - V04.size N q := by linarith only [hu]
    exact div_nonneg (div_nonneg (by norm_num) hpos.le)
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) herr)
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q hq ↦
    (Charge55.pointwise hn he (sub hq) (BL18.radius N)).trans (add_le_add ?_ le_rfl)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (scalar_tail hn he ha le_rfl hq)
    (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp (V04.mem_band.mp hq).1).2.one_le))

private theorem panel4 (hn : threshold ≤ N) :
    Article169.R66A17.cost N 0.292 0.2945 ≤ 0.16504390744 := by
  exact panel hn (by norm_num) (by norm_num) le_rfl _ (by norm_num)

private theorem panel3 (hn : threshold ≤ N) :
    Article169.R66A17.cost N 0.288 0.2945 ≤ 0.42795322732 := by
  rw [Article169.R66A17.split_cost hn (by norm_num : (0.288:ℝ) ≤ 0.292) (by norm_num)]
  have h := panel hn (by norm_num : (0.262:ℝ) ≤ 0.288) (by norm_num : (0.288:ℝ) ≤ 0.292)
    (by norm_num) 0.26290931988 (by norm_num)
  linarith only [h,panel4 hn]

private theorem panel2 (hn : threshold ≤ N) :
    Article169.R66A17.cost N 0.284 0.2945 ≤ 0.68955344482 := by
  rw [Article169.R66A17.split_cost hn (by norm_num : (0.284:ℝ) ≤ 0.288) (by norm_num)]
  have h := panel hn (by norm_num : (0.262:ℝ) ≤ 0.284) (by norm_num : (0.284:ℝ) ≤ 0.288)
    (by norm_num) 0.26160021750 (by norm_num)
  linarith only [h,panel3 hn]

private theorem panel1 (hn : threshold ≤ N) :
    Article169.R66A17.cost N 0.28 0.2945 ≤ 0.94999312974 := by
  rw [Article169.R66A17.split_cost hn (by norm_num : (0.28:ℝ) ≤ 0.284) (by norm_num)]
  have h := panel hn (by norm_num : (0.262:ℝ) ≤ 0.28) (by norm_num : (0.28:ℝ) ≤ 0.284)
    (by norm_num) 0.26043968492 (by norm_num)
  linarith only [h,panel2 hn]

private theorem panel0 (hn : threshold ≤ N) :
    Article169.R66A17.cost N 0.276 0.2945 ≤ 1.20941707426 := by
  rw [Article169.R66A17.split_cost hn (by norm_num : (0.276:ℝ) ≤ 0.28) (by norm_num)]
  have h := panel hn (by norm_num : (0.262:ℝ) ≤ 0.276) (by norm_num : (0.276:ℝ) ≤ 0.28)
    (by norm_num) 0.25942394452 (by norm_num)
  linarith only [h,panel1 hn]

private theorem tail1 (hn : threshold ≤ N) (he : Even N) :
    tailCount N 1 ≤ 1.52065019417 * (0.999998799 * H N) + 1.000001 * totalErr N := by
  have e : U18.endpoint 1 = 498543918 / 1838400000 := by norm_num [U18.endpoint,cuts,List.getD]
  refine tail_bound hn he (by rw [e]; norm_num) ?_
  rw [e,Article169.R66A17.split_cost hn (by norm_num : (498543918:ℝ) / 1838400000 ≤ 0.276) (by norm_num)]
  have h := panel hn (by norm_num : (0.262:ℝ) ≤ 498543918/1838400000)
    (by norm_num : (498543918:ℝ)/1838400000 ≤ 0.276) (by norm_num) 0.31123311991 (by norm_num)
  linarith only [h,panel0 hn]

private theorem tail5 (hn : threshold ≤ N) (he : Even N) :
    tailCount N 5 ≤ 1.39254933027 * (0.999998799 * H N) + 1.000001 * totalErr N := by
  have e : U18.endpoint 5 = 502191993 / 1838400000 := by norm_num [U18.endpoint,cuts,List.getD]
  refine tail_bound hn he (by rw [e]; norm_num) ?_
  rw [e,Article169.R66A17.split_cost hn (by norm_num : (502191993:ℝ) / 1838400000 ≤ 0.276) (by norm_num)]
  have h := panel hn (by norm_num : (0.262:ℝ) ≤ 502191993/1838400000)
    (by norm_num : (502191993:ℝ)/1838400000 ≤ 0.276) (by norm_num) 0.18313225601 (by norm_num)
  linarith only [h,panel0 hn]

private theorem tail19 (hn : threshold ≤ N) (he : Even N) :
    tailCount N 19 ≤ 0.94263119193 * (0.999998799 * H N) + 1.000001 * totalErr N := by
  have e : U18.endpoint 19 = 514960256 / 1838400000 := by norm_num [U18.endpoint,cuts,List.getD]
  refine tail_bound hn he (by rw [e]; norm_num) ?_
  rw [e,Article169.R66A17.split_cost hn (by norm_num : (514960256:ℝ) / 1838400000 ≤ 0.284) (by norm_num)]
  have h := panel hn (by norm_num : (0.262:ℝ) ≤ 514960256/1838400000)
    (by norm_num : (514960256:ℝ)/1838400000 ≤ 0.284) (by norm_num) 0.25307774711 (by norm_num)
  linarith only [h,panel2 hn]

private theorem live_of (hp : p ∈ rows N) : p ∈ live N :=
  (mem_filter.mp (mem_filter.mp hp).1).1

private theorem clean_of (hp : p ∈ live N) : p ∈ Base57.clean N :=
  mem_inter.mpr ⟨F01.core_subset_survivors N (F01.live_subset_core N hp),(mem_filter.mp hp).1⟩

private theorem band_mem (hp : p ∈ live N) (hf : q ∈ (N-p).primeFactors)
    (hl : a ≤ V04.size N q) (hu : V04.size N q < b) :
    q ∈ (V04.band N a b).filter fun q => q ∣ N-p := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (clean_of hp)
  have hr := (mem_filter.mp hv).2
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hf
  exact mem_filter.mpr ⟨V04.mem_band.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt hm),pr⟩,
    F11.not_dvd_of_hit (mem_filter.mp hv).1 pr hd,hl,hu⟩,hd⟩

private theorem low_perm (hn : threshold ≤ N) (hp : p ∈ live N) :
    (V20.low N (N-p)).Perm ((BG19.lowFactors N p).toList.map (level N)) := by
  have hr := (mem_filter.mp hp).2.1
  have heq : BG19.lowFactors N p = (N-p).primeFactors.filter fun q => q ∈ Thin.latePrimes N := by
    ext q
    simp only [BG19.lowFactors,mem_filter]
    exact and_congr_right fun h => F09.level_iff_late hn hr h
  rw [heq]
  exact F09.low_perm hn hr

def tailHits (N p k : ℕ) : ℝ :=
  ((V04.band N (U18.endpoint k) 0.2945).filter fun q => q ∣ N-p).card

private theorem hit_sum (N k : ℕ) :
    (∑ p ∈ V20.survivors N, tailHits N p k) = tailCount N k := by
  simp only [tailHits,← sum_boole]
  rw [sum_comm]
  simp only [sum_boole]
  rfl

private def fifteens (s : List ℕ) : ℕ := (s.filter (· == 15)).length

private theorem prefix_tail (hn : threshold ≤ N) (hp : p ∈ live N) (k : ℕ) :
    (fifteens (V20.low N (N-p)):ℝ) ≤
      ((U18.band N (N-p) 0 k).card:ℝ) + tailHits N p k := by
  have h := ((low_perm hn hp).filter (· == 15)).length_eq
  rw [List.filter_map,List.length_map] at h
  let s := (BG19.lowFactors N p).filter fun q => level N q = 15
  have hs : fifteens (V20.low N (N-p)) = s.card := by
    rw [fifteens,h,← List.toFinset_card_of_nodup
      ((nodup_toList (BG19.lowFactors N p)).filter _)]
    apply congrArg Finset.card
    ext q
    simp [s]
  have sub : s ⊆ U18.band N (N-p) 0 k ∪
      (V04.band N (U18.endpoint k) 0.2945).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨hl,ht⟩ := mem_filter.mp hq
    obtain ⟨hf,hu⟩ := mem_filter.mp hl
    have hx : V04.size N q < 0.2945 := lt_of_not_ge fun h => hu.not_ge (V20.level_ge h)
    rcases lt_or_ge (V04.size N q) (U18.endpoint k) with he|he
    · have ha := (V18.le_level_iff (by decide : 1 ≤ 15) (by decide)).mp ht.ge
      have hlo : U18.endpoint 0 ≤ V04.size N q := by
        norm_num [edges,List.getD] at ha
        norm_num [U18.endpoint,cuts,List.getD,V04.size]
        linarith only [ha]
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hf,hlo,he⟩))
    · exact mem_union.mpr (Or.inr (band_mem hp hf he hx))
  rw [hs,tailHits,← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))

private theorem full_split (s : List ℕ) :
    (s.map full).sum = (s.map fee).sum + 15849056 * fifteens s := by
  unfold fifteens
  induction s with
  | nil => simp
  | cons i t ih =>
    by_cases h : i = 15
    · subst i
      simp only [List.map_cons,List.sum_cons,List.filter_cons,beq_self_eq_true,ite_true,
        List.length_cons,ih,Nat.mul_add,Nat.mul_one]
      have h15 : full 15 = fee 15 + 15849056 := by decide
      omega
    · simp [h,ih,add_assoc,show fee i = full i by simp [fee,h]]

/-- Every charged subinterval is removed at its actual rate before summing. -/
def debit (N p : ℕ) := price N p + 0.5660377 * tailHits N p 1 +
    0.2264151 * tailHits N p 5 + 0.7924528 * tailHits N p 19

theorem debit_nonneg (N p : ℕ) : 0 ≤ debit N p := by
  unfold debit price Article169.BQ12.single tailHits
  positivity

theorem point (hn : threshold ≤ N) (hp : p ∈ rows N) :
    U20.residual N (N-p) ≤ debit N p := by
  have hl := live_of hp
  have hw : units (V20.low N (N-p)) ≤ ((V20.low N (N-p)).map full).sum := by
    obtain ⟨i,j,_,_,hs,ht⟩ := test hp
    rw [hs]
    simpa using ht.1
  rw [full_split] at hw
  have hu := (Int.cast_le (R := ℝ)).mpr hw
  rw [Int.cast_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hu
  rw [U20.residual,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low,V19.pay_eq_three]
  refine max_le ?_ (debit_nonneg N p)
  unfold debit price Article169.BQ12.single
  linarith only [hu,prefix_tail hn hl 1,prefix_tail hn hl 5,prefix_tail hn hl 19]

theorem debit_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, debit N p) ≤ 14.828439 * H N + 5.830195 * totalErr N := by
  simp only [debit,sum_add_distrib,← mul_sum,hit_sum]
  linarith only [price_bound hn he,tail1 hn he,tail5 hn he,tail19 hn he,
    P13.hpos (above hn),Band55.total_nonneg N]

theorem bill_upper (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ 14.828439 * H N + 5.830195 * totalErr N := by
  have hs : rows N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (clean_of (live_of hp))).1
  exact (sum_le_sum (fun _ hp => point hn hp)).trans
    ((sum_le_sum_of_subset_of_nonneg hs fun q _ _ => debit_nonneg N q).trans (debit_bound hn he))

private def high (N p : ℕ) := (N-p).primeFactors \ BG19.lowFactors N p

private theorem high_ge {r : ℕ} (h : r ∈ high N p) : 0.2945 ≤ V04.size N r :=
  F04.level16_iff.mp (le_of_not_gt fun hh => (mem_sdiff.mp h).2
    (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hh⟩))

private theorem high_nonneg (N p : ℕ) : 0 ≤ B76N10.debit N p := by
  unfold B76N10.debit
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ h =>
    sub_nonneg.mpr (V04.mem_band.mp (mem_filter.mp h).1).2.2.2.le)

private theorem high_share (hl : p ∈ live N) :
    (∑ q ∈ high N p, B76N10.wt N q) ≤
      ∑ q ∈ B76N10.window N with q ∣ N-p, B76N10.wt N q := by
  let t := (high N p).filter fun q => V04.size N q < 0.36935
  have sub : t ⊆ (B76N10.window N).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨hf,hu⟩ := mem_filter.mp hq
    exact band_mem hl (mem_sdiff.mp hf).1 (high_ge hf) hu
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun q h _ =>
    sub_nonneg.mpr (V04.mem_band.mp (mem_filter.mp h).1).2.2.2.le)
  unfold t
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  split
  · exact le_rfl
  · exact sub_nonpos.mpr (by order)

-- A small payment forces every 15-mark into a more expensive size class.
private theorem choose_cut (N p : ℕ) :
    ∃ t : Fin 3, (applied t:ℝ) ≤ 10^7 * pay (charge N) (N-p) ∧
      ∀ q ∈ (N-p).primeFactors, level N q = 15 →
        (floorAt t 15:ℝ) ≤ 18384000 * V04.size N q := by
  have low {q : ℕ} (h : level N q = 15) : U18.endpoint 0 ≤ V04.size N q := by
    have hq := (V18.le_level_iff (by decide : 1 ≤ 15) (by decide)).mp h.ge
    norm_num [edges,List.getD] at hq
    norm_num [U18.endpoint,cuts,List.getD,V04.size]
    linarith only [hq]
  have e1 : U18.endpoint 1 = 498543918/1838400000 := by norm_num [U18.endpoint,cuts,List.getD]
  have e19 : U18.endpoint 19 = 514960256/1838400000 := by norm_num [U18.endpoint,cuts,List.getD]
  rw [V19.pay_eq_three]
  have h0 (k : ℕ) := Nat.cast_nonneg (α := ℝ) (U18.band N (N-p) 0 k).card
  have pos (k : ℕ) (h : (U18.band N (N-p) 0 k).Nonempty) :
      (1:ℝ) ≤ (U18.band N (N-p) 0 k).card := by exact_mod_cast card_pos.mpr h
  by_cases h1 : (U18.band N (N-p) 0 1).Nonempty
  · have h19 : (U18.band N (N-p) 0 19).Nonempty := by
      obtain ⟨q,hq⟩ := h1
      obtain ⟨hf,hl,hu⟩ := mem_filter.mp hq
      exact ⟨q,mem_filter.mpr ⟨hf,hl,hu.trans_le (by rw [e1,e19]; norm_num)⟩⟩
    refine ⟨0,?_,?_⟩
    · change ((13584905:ℕ):ℝ) ≤ _
      rw [Nat.cast_ofNat]
      linarith only [pos 1 h1,pos 19 h19,h0 5]
    · intro q _ hq
      have he := low hq
      norm_num [U18.endpoint,cuts,List.getD] at he
      change ((4830396:ℕ):ℝ) ≤ _
      rw [Nat.cast_ofNat]
      linarith only [he]
  have upper (k : ℕ) (h : ¬ (U18.band N (N-p) 0 k).Nonempty) (q : ℕ)
      (hf : q ∈ (N-p).primeFactors) (hq : level N q = 15) :
      U18.endpoint k ≤ V04.size N q := le_of_not_gt fun hu =>
    h ⟨q,mem_filter.mpr ⟨hf,low hq,hu⟩⟩
  by_cases h19 : (U18.band N (N-p) 0 19).Nonempty
  · refine ⟨1,?_,?_⟩
    · change ((7924528:ℕ):ℝ) ≤ _
      rw [Nat.cast_ofNat]
      linarith only [pos 19 h19,h0 1,h0 5]
    · intro q hf hq
      change ((4985439:ℕ):ℝ) ≤ _
      rw [Nat.cast_ofNat]
      linarith only [e1,upper 1 h1 q hf hq]
  · refine ⟨2,?_,?_⟩
    · change ((0:ℕ):ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
    · intro q hf hq
      change ((5149602:ℕ):ℝ) ≤ _
      rw [Nat.cast_ofNat]
      linarith only [e19,upper 19 h19 q hf hq]

private theorem four_geom (hn : threshold ≤ N) (hp : p ∈ four N) {i j : ℕ}
    (t : Fin 3) (htg : ∀ q ∈ (N-p).primeFactors, level N q = 15 →
      (floorAt t 15:ℝ) ≤ 18384000 * V04.size N q)
    (h : V20.low N (N-p) = [i,j]) :
    floorAt t i + floorAt t j < 7555824 ∧
    max 0 ((floorAt t i:ℝ) + floorAt t j - 4803740) ≤
      18384000 * (0.10805 / 18 * B76N10.debit N p) := by
  obtain ⟨ht,h4⟩ := mem_filter.mp hp
  have hl := live_of ht
  have hr := (mem_filter.mp hl).2.1
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions (mem_filter.mp hl).1 hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hb : V04.size N (N-p) < 1 := by
    rw [V04.size, div_lt_one (Real.log_pos (by exact_mod_cast hr.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  obtain ⟨hcard,hsum⟩ := BG19.clean_sizes (clean_of hl)
  have hperm := low_perm hn hl
  rw [h] at hperm
  have h2 := hperm.length_eq
  rw [List.length_map,length_toList] at h2
  change 2 = _ at h2
  have sub : BG19.lowFactors N p ⊆ (N-p).primeFactors := filter_subset _ _
  have hhi : (high N p).card = 2 := by
    rw [high,card_sdiff_of_subset sub,hcard,h4,← h2]
  have hs : (∑ q ∈ high N p, V04.size N q) + (∑ q ∈ BG19.lowFactors N p, V04.size N q) < 1 := by
    rw [high,sum_sdiff sub,hsum]
    exact hb
  have hg : 0.589 ≤ ∑ q ∈ high N p, V04.size N q := by
    have h := sum_le_sum (s := high N p) fun _ hq => high_ge hq
    rw [sum_const,nsmul_eq_mul,hhi] at h
    norm_num at h
    linarith only [h]
  have hlow : (floorAt t i:ℝ) + floorAt t j ≤
      18384000 * ∑ q ∈ BG19.lowFactors N p, V04.size N q := by
    have eq := (hperm.map (floorAt t)).sum_eq
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      List.map_map,sum_map_toList,Function.comp_apply] at eq
    rw [← Nat.cast_add,eq,Nat.cast_sum,mul_sum]
    refine sum_le_sum fun q hq => ?_
    by_cases hh : level N q = 15
    · rw [hh]
      exact htg q (sub hq) hh
    · rw [floorAt,ite_eq_right hh]
      exact (Z18.factor_prices hn hl h4 (sub hq)).1
  constructor
  · apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [hs,hg,hlow]
  · refine max_le (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (high_nonneg N p))) ?_
    have hshare := high_share hl
    unfold B76N10.wt at hshare
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hhi,Nat.cast_ofNat] at hshare
    unfold B76N10.debit B76N10.wt
    linarith only [hs,hlow,hshare]

/-- On four-factor rows, just 7.804% of the high-factor debit suffices.
Use one ten-millionth of the unused high-rank charge for table rounding. -/
theorem four_point (hn : threshold ≤ N) (hp : p ∈ four N) :
    U20.residual N (N-p) ≤ 0.07804 * B76N10.debit N p + 0.0000001 * B76N06.due N p := by
  obtain ⟨i,j,hi,hj,h,ht⟩ := test (mem_filter.mp hp).1
  obtain ⟨t,hpay,htg⟩ := choose_cut N p
  obtain ⟨hb,hg⟩ := four_geom hn hp t htg h
  have hu := (Int.cast_le (R := ℝ)).mpr (ht.2 t hb)
  push_cast at hu
  have hd : (roundFee i j : ℝ) * 10000000 ≤
      Article169.B76N06.unitsDue ([i,j].map BG12.bin) := by
    exact_mod_cast Nat.div_mul_le_self (Article169.B76N06.unitsDue ([i,j].map BG12.bin)) 10000000
  have hn0 := high_nonneg N p
  have hc : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun _ _ => charge_nonneg _ _ _
  have hr := (mem_filter.mp (live_of (mem_filter.mp hp).1)).2.1
  rw [U20.residual,W,ite_eq_left hr,V20.units_low,B76N06.due,R66A20.word,h]
  refine max_le ?_ (by positivity)
  linarith only [hu,hg,hd,hn0,hpay]

/-- Subtract the level-12 payment available on unused high-rank rows. -/
private def netFee (i : ℕ) : ℕ := fee i - if i = 12 then 2264149 else 0
private def rebate (i : ℕ) : ℕ := if i = 12 then 2264149 else 0

def netDebit (N p : ℕ) :=
  Article169.BQ12.single netFee (V20.low N (N-p)) + 0.5660377 * tailHits N p 1 +
    0.2264151 * tailHits N p 5 + 0.7924528 * tailHits N p 19

def levelCredit (N p : ℕ) := Article169.BQ12.single rebate (V20.low N (N-p))

theorem net_nonneg (N p : ℕ) : 0 ≤ netDebit N p := by
  unfold netDebit Article169.BQ12.single tailHits
  positivity

private theorem net_table : ∀ i j : Fin 16,
    fee i.val = netFee i.val + rebate i.val ∧
    rebate i.val + rebate j.val ≤
      Article169.B76N06.unitsDue ([i.val,j.val].map BG12.bin) := by decide +kernel

theorem net_point (hn : threshold ≤ N) (hp : p ∈ rows N) :
    U20.residual N (N-p) ≤ netDebit N p + levelCredit N p ∧
    levelCredit N p ≤ B76N06.due N p := by
  obtain ⟨i,j,hi,hj,hl,_⟩ := test hp
  obtain ⟨h1,h2⟩ := net_table ⟨i,hi⟩ ⟨j,hj⟩
  have h3 := (net_table ⟨j,hj⟩ ⟨i,hi⟩).1
  dsimp only at h1 h2 h3
  constructor
  · refine (point hn hp).trans_eq ?_
    unfold debit price netDebit levelCredit Article169.BQ12.single
    rw [hl]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,h1,h3,Nat.cast_add]
    ring
  · rw [B76N06.due,R66A20.word,levelCredit,Article169.BQ12.single,hl]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) (by norm_num)

theorem net_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, netDebit N p) ≤ 14.661028 * H N + 5.830195 * totalErr N := by
  have ht := general_price hn he netFee (by decide +kernel) 0.987261757081
    (by norm_num) (by decide +kernel)
  push_cast at ht
  simp only [netDebit,sum_add_distrib,← mul_sum,hit_sum]
  linarith only [ht,tail1 hn he,tail5 hn he,tail19 hn he,
    P13.hpos (above hn),Band55.total_nonneg N]

def three (N : ℕ) := (rows N).filter fun p => (N-p).primeFactorsList.length = 3
def rankThree (N : ℕ) := ∑ p ∈ three N, U20.residual N (N-p)
def rankFour (N : ℕ) := ∑ p ∈ four N, U20.residual N (N-p)

theorem rank_split (N : ℕ) : bill N = rankThree N + rankFour N := by
  simp only [bill,rankThree,rankFour,three,four,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hk := mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).2
  have hor : (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4 := by omega
  rcases hor with h|h <;> simp [h]

theorem three_as_trios (N : ℕ) :
    three N = (Base57.trios N).filter fun p => (V20.low N (N-p)).length = 2 := by
  ext p
  simp only [three,rows,smallRanks,Base57.trios,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨⟨hl,_⟩,h⟩,hk⟩
    exact ⟨⟨hl,hk⟩,h⟩
  · rintro ⟨⟨hl,hk⟩,h⟩
    exact ⟨⟨⟨hl,by omega,by omega⟩,h⟩,hk⟩

private theorem row_covered (hp : p ∈ rows N) :
    p ∈ V20.survivors N \ B76N06.rows N ∧ p ∈ V20.survivors N \ emptyRows N := by
  have hs := (mem_inter.mp (clean_of (live_of hp))).1
  refine ⟨mem_sdiff.mpr ⟨hs,fun h => ?_⟩,mem_sdiff.mpr ⟨hs,fun h => ?_⟩⟩
  · exact (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).2).2.not_ge
      (mem_Ico.mp (mem_filter.mp h).2).1
  · have hh := (mem_filter.mp hp).2
    rw [(mem_filter.mp h).2] at hh
    contradiction

def drawn06 (N : ℕ) := (∑ p ∈ three N, levelCredit N p) +
    0.0000001 * ∑ p ∈ four N, B76N06.due N p
def drawn10 (N : ℕ) := 0.07804 * ∑ p ∈ four N, B76N10.debit N p

theorem drawn06_le (hn : threshold ≤ N) : drawn06 N ≤ B76N06.unused N := by
  have sub : rows N ⊆ V20.survivors N \ B76N06.rows N := fun _ hp => (row_covered hp).1
  have nn (p : ℕ) : 0 ≤ B76N06.due N p := by unfold B76N06.due; positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => nn p)
  simp only [drawn06,three,four,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases h3 : (N-p).primeFactorsList.length = 3
  · simpa [h3] using (net_point hn hp).2
  · rw [ite_eq_right h3,zero_add]
    split <;> linarith only [nn p]

theorem drawn10_le (N : ℕ) : drawn10 N ≤ 0.07804 * B76N10.refund N := by
  have sub : four N ⊆ V20.survivors N \ emptyRows N :=
    fun _ hp => (row_covered (mem_filter.mp hp).1).2
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => high_nonneg N p).trans ?_
  refine le_add_of_nonneg_right (sum_nonneg fun p hp => ?_)
  rw [A76N10.empty_price hp,sub_nonneg]
  rw [B76N10.empty_eq] at hp
  unfold B76N10.debit
  linarith only [Article169.B76N10.rows hp]

theorem four_paid (hn : threshold ≤ N) :
    rankFour N ≤ drawn10 N + 0.0000001 * ∑ p ∈ four N, B76N06.due N p := by
  have h := sum_le_sum (s := four N) fun _ hp => four_point hn hp
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  exact h

/-- Standalone estimate when no funds from the rank-zero-label account are retained. -/
theorem four_upper (hn : threshold ≤ N) (he : Even N) :
    rankFour N ≤ 2.5465231 * H N + 0.9731221 * totalErr N := by
  have sub : four N ⊆ V20.survivors N := fun _ hp =>
    (mem_sdiff.mp (row_covered (mem_filter.mp hp).1).1).1
  have h6 : (∑ p ∈ four N, B76N06.due N p) ≤
      12.047277 * H N + 235.2227916 * totalErr N :=
    (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => by unfold B76N06.due; positivity).trans
      (B76N06.budget hn he)
  have h10 := B76N10.actual_residue hn he
  have hpos : 0 ≤ ∑ p ∈ emptyRows N, U20.residual N (N-p) :=
    sum_nonneg fun _ _ => le_max_right _ _
  linarith only [h6,h10,hpos,four_paid hn,drawn10_le N,
    P13.hpos (above hn),Band55.total_nonneg N]

/-- All incidences off the three-prime rows survive for use by other sectors. -/
def unused (N : ℕ) := ∑ p ∈ V20.survivors N \ three N, netDebit N p

theorem unused_nonneg (N : ℕ) : 0 ≤ unused N :=
  sum_nonneg fun _ _ => net_nonneg _ _

theorem three_paid (hn : threshold ≤ N) (he : Even N) :
    rankThree N + unused N ≤ 14.661028 * H N + 5.830195 * totalErr N +
      ∑ p ∈ three N, levelCredit N p := by
  have hs : three N ⊆ V20.survivors N := fun _ hp =>
    (mem_sdiff.mp (row_covered (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (s := three N) fun _ hp => (net_point hn (mem_filter.mp hp).1).1
  rw [sum_add_distrib] at h
  rw [rankThree,unused,sum_sdiff_eq_sub hs]
  linarith only [h,net_bound hn he]

/-- Joint net estimate. The two draws occupy disjoint slices of the R76 credits. -/
theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    bill N - drawn06 N - drawn10 N + unused N ≤
      14.661028 * H N + 5.830195 * totalErr N := by
  rw [rank_split,drawn06]
  linarith only [three_paid hn he,four_paid hn]

def other (N : ℕ) := (smallRanks N \ emptyRows N) \ rows N

theorem other_iff : p ∈ other N ↔ p ∈ smallRanks N ∧
    V20.low N (N-p) ≠ [] ∧ (V20.low N (N-p)).length ≠ 2 := by
  simp only [other,rows,emptyRows,mem_sdiff,mem_filter]
  tauto

theorem marked_split (N : ℕ) :
    A76N10.marked N = (∑ p ∈ other N, U20.residual N (N-p)) + bill N := by
  have sub : rows N ⊆ smallRanks N \ emptyRows N := fun _ hp =>
    mem_sdiff.mpr ⟨(mem_filter.mp hp).1,(mem_sdiff.mp (row_covered hp).2).2⟩
  exact (sum_sdiff sub).symm

theorem available (hn : threshold ≤ N) :
    0 ≤ B76N06.credits N - drawn06 N ∧
    0.92196 * B76N10.refund N ≤ B76N10.refund N - drawn10 N := by
  constructor
  · unfold B76N06.credits
    linarith only [drawn06_le hn,(B76N06.nonneg N).1,R70A11.refund_nonneg N]
  · linarith only [drawn10_le N]

/-- The remaining bill contains no double-low rows. The two old refunds
are reduced by the amounts used above. All unused new charges are returned. -/
def remaining (N : ℕ) :=
  (∑ p ∈ other N, U20.residual N (N-p)) + 18 * (OffDiagonal.count N:ℝ) -
    J07a.credit N - V17.saving N - (B76N06.credits N - drawn06 N) -
    A76N20.negative N - (B76N10.refund N - drawn10 N) - unused N

theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N ≤ remaining N + 14.661028 * H N + 5.830195 * totalErr N := by
  rw [Sieve76.marked,marked_split,remaining]
  linarith only [net_upper hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    4.372710796711312873 * H N - 298.780983010000585040524 * totalErr N -
      remaining N < 18 * (D b170 N:ℝ) := by
  linarith only [Sieve76.marked_count hn he,marked_upper hn he]

#print axioms bill_upper
#print axioms four_upper
#print axioms four_point
#print axioms available
#print axioms net_upper
#print axioms marked_upper
#print axioms count
end Article169.A77N02
