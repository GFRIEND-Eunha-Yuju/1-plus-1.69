import Pooled92

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A93N20
open Finset Real
open A88N05 (region survivors outputs abovePrimes partners)
open A90N09 (rate rate_nn pay_nn)
open A90N09.Joint (payment weight z)
open A90N09.Lift (restrict admissible Admissible)
open C86N05 (rem strip W)
open Move90 (high high_band)
open Tail90 (tailT)
open B90N16 (tailS)
variable {N : ℕ}

open V04 (size)
open A88N10 (eps W_nn)
open private Article169.E90N01.D Article169.E90N01.L Article169.E90N01.G
  Article169.E90N01.J Article169.E90N01.L_nn Article169.E90N01.log_line
  Article169.E90N01.G_bounds Article169.E90N01.fall Article169.E90N01.scale
  Article169.E90N01.scale_nn Article169.E90N01.row Article169.E90N01.row_bound
  Article169.E90N01.row_nonneg Article169.E90N01.node Article169.E90N01.X
  Article169.E90N01.center Article169.E90N01.center_eq Article169.E90N01.Z
  Article169.E90N01.node_bounds Article169.E90N01.value Article169.E90N01.price
  Article169.E90N01.reduction Article169.E90N01.grid_cover Article169.E90N01.price_sum
  Article169.E90N01.count from E90N01
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
open private Article169.B90N16.right_sum Article169.B90N16.first_cell from B90N16
local notation "den" => Article169.E90N01.D
local notation "ell" => Article169.E90N01.L
local notation "ker" => Article169.E90N01.G
local notation "slope" => Article169.E90N01.J
local notation "sc" => Article169.E90N01.scale
local notation "row" => Article169.E90N01.row
local notation "node" => Article169.E90N01.node
local notation "price" => Article169.E90N01.price
local notation "ctr" => Article169.E90N01.center
variable {a b x c : ℝ} {i : ℕ}

open A92N16 (recovery account rejects first_half)
open private Article169.E90N01.R
  Article169.E90N01.V
  Article169.E90N01.poly
  Article169.E90N01.D_low
  Article169.E90N01.rounded from E90N01
open private Article169.A92N16.Bands.valid
  Article169.A92N16.Bands.prim
  Article169.A92N16.Bands.integrate from A92N16
open private Article169.A92N16.integrate
  Article169.A92N16.prim from A92N16

/- Use the next three odd terms explicitly. The certified integer prices
   still contain just the original ten terms. -/
private lemma log_fine {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.295) :
    log ((1+t)/(1-t)) ≤ 2 * Article169.E90N01.poly t + 8/10^13 := by
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le (x := t)
    (by rw [abs_of_nonneg ht]; linarith only [hu]) 13)).2
  rw [abs_of_nonneg ht] at h
  have h2 := pow_le_pow_left₀ ht hu 2
  have he : t^(2*13+1) / (1-t^2) ≤ 6/10^15 := by
    apply (div_le_iff₀ (by linarith only [h2] : 0 < 1-t^2)).mpr
    linarith only [h2,pow_le_pow_left₀ ht hu (2*13+1)]
  rw [sum_range_succ,sum_range_succ,sum_range_succ] at h
  unfold Article169.E90N01.poly
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul] at h he
  linarith only [h,he,pow_le_pow_left₀ ht hu 21,pow_le_pow_left₀ ht hu 23,
    pow_le_pow_left₀ ht hu 25]

private lemma fine (hi : i < 27100) :
    Article169.E90N01.G (Article169.E90N01.center i) / 114900 ≤ ((Article169.E90N01.price i:ℝ) + 1)/10^16 := by
  obtain ⟨ha,hab,hb⟩ := Article169.E90N01.node_bounds hi
  have hx : 0.087 ≤ Article169.E90N01.center i := by rw [Article169.E90N01.center_eq]; linarith only [ha,hab]
  have hy : Article169.E90N01.center i ≤ 371/1149 := by rw [Article169.E90N01.center_eq]; linarith only [hb,hab]
  have hv : Article169.E90N01.Z i ≤ 229800 := by unfold Article169.E90N01.Z; omega
  have hr : Article169.E90N01.Z i ≤ 81400 := by unfold Article169.E90N01.Z; omega
  have hV : (Article169.E90N01.V i:ℝ) = 229800*(1-Article169.E90N01.center i) := by
    unfold Article169.E90N01.V Article169.E90N01.center
    rw [Nat.cast_sub hv,Nat.cast_ofNat]
    ring
  have hR : (Article169.E90N01.R i:ℝ) = 229800*(407/1149-Article169.E90N01.center i) := by
    unfold Article169.E90N01.R Article169.E90N01.center
    rw [Nat.cast_sub hr,Nat.cast_ofNat]
    ring
  let t := (Article169.E90N01.R i:ℝ)/Article169.E90N01.V i
  have hv0 : 0 < (Article169.E90N01.V i:ℝ) := by linarith only [hy,hV]
  have h0 : 0 ≤ t := by unfold t; positivity
  have h3 : t ≤ 0.295 := (div_le_iff₀ hv0).mpr (by linarith only [hx,hR,hV])
  have he : (1+t)/(1-t) = (778/1149-Article169.E90N01.center i)/(371/1149) := by
    apply (div_eq_div_iff (by linarith only [h3] : 1-t ≠ 0) (by norm_num)).mpr
    have ht : t * (Article169.E90N01.V i:ℝ) = (Article169.E90N01.R i:ℝ) := div_mul_cancel₀ _ hv0.ne'
    rw [hV,hR] at ht
    linarith only [ht]
  have hl := log_fine h0 h3
  rw [he] at hl
  have hd := Article169.E90N01.D_low hx hy
  have hs : Article169.E90N01.G (Article169.E90N01.center i) ≤ 2 * Article169.E90N01.poly t / Article169.E90N01.D (Article169.E90N01.center i) + 11/10^12 := by
    have hdp : 0 < Article169.E90N01.D (Article169.E90N01.center i) := by linarith only [hd]
    unfold Article169.E90N01.G Article169.E90N01.L
    rw [div_le_iff₀ hdp,add_mul,div_mul_cancel₀ _ hdp.ne']
    linarith only [hl,hd]
  have h := Article169.E90N01.rounded hi
  rw [show (Article169.E90N01.Z i:ℝ)/229800 * ((Article169.E90N01.V i:ℝ)/229800) = Article169.E90N01.D (Article169.E90N01.center i) by
    rw [hV]; unfold Article169.E90N01.D Article169.E90N01.center; ring] at h
  unfold t at hs
  linarith only [h,hs]

#print axioms fine
private theorem cell (hn : threshold ≤ N) (hi : i < 27100) :
    (∑ r ∈ strip N (node i) (node (i+1)), row N r) ≤
      sc N * (((price i:ℝ) + 1671)/10^16) := by
  obtain ⟨ha,_,hb⟩ := Article169.E90N01.node_bounds hi
  have hw : node (i+1)-node i = 1/114900 := by
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    ring
  have he := Article169.E90N01.center_eq i
  have hl : node i = ctr i - 1/229800 := by linarith only [hw,he]
  have hr : node (i+1) = ctr i + 1/229800 := by linarith only [hw,he]
  refine (Article169.A92N16.integrate hn ha hb (c:=ctr i) (by linarith only [hl]) (by linarith only [hr])
    (by linarith only [hl]) (by linarith only [hr])).trans
    (mul_le_mul_of_nonneg_left ?_ (Article169.E90N01.scale_nn N))
  rw [hl,hr]
  unfold Article169.A92N16.prim
  linarith only [fine hi]

variable {q g j k : ℝ}
private theorem local_cell {u : ℝ} (hvalid : Article169.A92N16.Bands.valid q g j k) (hqa : q ≤ node i)
    (hu : 1 + 10^16*(k/12/114900^3+2/10^12/114900+9/10^25) ≤ u)
    (hn : threshold ≤ N) (hi : i < 27100) :
    (∑ r ∈ strip N (node i) (node (i+1)), row N r) ≤
      sc N * (((price i:ℝ) + u)/10^16) := by
  obtain ⟨ha,_,hb⟩ := Article169.E90N01.node_bounds hi
  have hw : node (i+1)-node i = 1/114900 := by
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    ring
  have he := Article169.E90N01.center_eq i
  have hl : node i = ctr i - 1/229800 := by linarith only [hw,he]
  have hr : node (i+1) = ctr i + 1/229800 := by linarith only [hw,he]
  refine (Article169.A92N16.Bands.integrate hvalid hqa hn ha hb (c:=ctr i) (by linarith only [hl]) (by linarith only [hr])
    (by linarith only [hl]) (by linarith only [hr])).trans
    (mul_le_mul_of_nonneg_left ?_ (Article169.E90N01.scale_nn N))
  rw [hl,hr]
  unfold Article169.A92N16.Bands.prim
  linarith only [fine hi,hu]

#print axioms local_cell

private def fee (n : ℕ) : ℕ :=
  1184 * min n 1490 +
  63 * min n 2065 +
  52 * min n 2639 +
  44 * min n 3214 +
  37 * min n 3788 +
  31 * min n 4363 +
  27 * min n 4937 +
  44 * min n 6086 +
  33 * min n 7235 +
  26 * min n 8384 +
  20 * min n 9533 +
  16 * min n 10682 +
  13 * min n 11831 +
  11 * min n 12980 +
  12 * min n 14704 +
  10 * min n 16427 +
  8 * min n 18151 +
  6 * min n 19874 +
  6 * min n 22172 +
  5 * min n 24470 +
  3 * min n 26194 + 20*n

private def inc (i : ℕ) : ℝ := (fee (i+1):ℝ) - (fee i:ℝ)

private theorem total (m n : ℕ) :
    ∑ i ∈ range n, inc (m+i) = (fee (m+n):ℝ) - (fee m:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,inc,← Nat.add_assoc]
    ring

private theorem step {i u : ℕ} (hu : fee (i+1) = fee i + u) : inc i = (u:ℝ) := by
  rw [inc,hu,Nat.cast_add]
  ring

private theorem adaptive (hn : threshold ≤ N) (hi : i < 27100) :
    (∑ r ∈ strip N (node i) (node (i+1)), row N r) ≤
      sc N * (((price i:ℝ) + inc i)/10^16) := by
  by_cases h0 : i < 1490
  · rw [step (show fee (i+1) = fee i + 1671 by
      unfold fee
      omega)]
    push_cast
    exact cell hn hi
  by_cases h1 : i < 2065
  · rw [step (show fee (i+1) = fee i + 487 by
      have hh : 1490 ≤ i := Nat.le_of_not_lt h0
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.10) (g:=6.521) (j:=91.298) (k:=883.994) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (1490:ℝ) ≤ i := by exact_mod_cast (show 1490 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h2 : i < 2639
  · rw [step (show fee (i+1) = fee i + 424 by
      have hh : 2065 ≤ i := Nat.le_of_not_lt h1
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.105) (g:=6.162) (j:=83.725) (k:=769.405) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (2065:ℝ) ≤ i := by exact_mod_cast (show 2065 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h3 : i < 3214
  · rw [step (show fee (i+1) = fee i + 372 by
      have hh : 2639 ≤ i := Nat.le_of_not_lt h2
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.11) (g:=5.836) (j:=77.141) (k:=674.219) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (2639:ℝ) ≤ i := by exact_mod_cast (show 2639 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h4 : i < 3788
  · rw [step (show fee (i+1) = fee i + 328 by
      have hh : 3214 ≤ i := Nat.le_of_not_lt h3
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.115) (g:=5.538) (j:=71.376) (k:=594.425) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (3214:ℝ) ≤ i := by exact_mod_cast (show 3214 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h5 : i < 4363
  · rw [step (show fee (i+1) = fee i + 291 by
      have hh : 3788 ≤ i := Nat.le_of_not_lt h4
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.12) (g:=5.264) (j:=66.294) (k:=526.965) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (3788:ℝ) ≤ i := by exact_mod_cast (show 3788 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h6 : i < 4937
  · rw [step (show fee (i+1) = fee i + 260 by
      have hh : 4363 ≤ i := Nat.le_of_not_lt h5
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.125) (g:=5.012) (j:=61.797) (k:=469.575) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (4363:ℝ) ≤ i := by exact_mod_cast (show 4363 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h7 : i < 6086
  · rw [step (show fee (i+1) = fee i + 233 by
      have hh : 4937 ≤ i := Nat.le_of_not_lt h6
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.13) (g:=4.778) (j:=57.788) (k:=420.346) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (4937:ℝ) ≤ i := by exact_mod_cast (show 4937 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h8 : i < 7235
  · rw [step (show fee (i+1) = fee i + 189 by
      have hh : 6086 ≤ i := Nat.le_of_not_lt h7
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.14) (g:=4.360) (j:=50.991) (k:=341.143) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (6086:ℝ) ≤ i := by exact_mod_cast (show 6086 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h9 : i < 8384
  · rw [step (show fee (i+1) = fee i + 156 by
      have hh : 7235 ≤ i := Nat.le_of_not_lt h8
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.15) (g:=3.996) (j:=45.469) (k:=280.975) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (7235:ℝ) ≤ i := by exact_mod_cast (show 7235 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h10 : i < 9533
  · rw [step (show fee (i+1) = fee i + 130 by
      have hh : 8384 ≤ i := Nat.le_of_not_lt h9
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.16) (g:=3.675) (j:=40.916) (k:=234.360) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (8384:ℝ) ≤ i := by exact_mod_cast (show 8384 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h11 : i < 10682
  · rw [step (show fee (i+1) = fee i + 110 by
      have hh : 9533 ≤ i := Nat.le_of_not_lt h10
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.17) (g:=3.391) (j:=37.124) (k:=197.682) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (9533:ℝ) ≤ i := by exact_mod_cast (show 9533 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h12 : i < 11831
  · rw [step (show fee (i+1) = fee i + 94 by
      have hh : 10682 ≤ i := Nat.le_of_not_lt h11
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.18) (g:=3.137) (j:=33.928) (k:=168.367) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (10682:ℝ) ≤ i := by exact_mod_cast (show 10682 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h13 : i < 12980
  · rw [step (show fee (i+1) = fee i + 81 by
      have hh : 11831 ≤ i := Nat.le_of_not_lt h12
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.19) (g:=2.908) (j:=31.209) (k:=144.624) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (11831:ℝ) ≤ i := by exact_mod_cast (show 11831 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h14 : i < 14704
  · rw [step (show fee (i+1) = fee i + 70 by
      have hh : 12980 ≤ i := Nat.le_of_not_lt h13
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.2) (g:=2.700) (j:=28.875) (k:=125.157) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (12980:ℝ) ≤ i := by exact_mod_cast (show 12980 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h15 : i < 16427
  · rw [step (show fee (i+1) = fee i + 58 by
      have hh : 14704 ≤ i := Nat.le_of_not_lt h14
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.215) (g:=2.422) (j:=25.955) (k:=102.008) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (14704:ℝ) ≤ i := by exact_mod_cast (show 14704 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h16 : i < 18151
  · rw [step (show fee (i+1) = fee i + 48 by
      have hh : 16427 ≤ i := Nat.le_of_not_lt h15
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.23) (g:=2.177) (j:=23.578) (k:=84.185) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (16427:ℝ) ≤ i := by exact_mod_cast (show 16427 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h17 : i < 19874
  · rw [step (show fee (i+1) = fee i + 40 by
      have hh : 18151 ≤ i := Nat.le_of_not_lt h16
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.245) (g:=1.959) (j:=21.620) (k:=70.200) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (18151:ℝ) ≤ i := by exact_mod_cast (show 18151 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h18 : i < 22172
  · rw [step (show fee (i+1) = fee i + 34 by
      have hh : 19874 ≤ i := Nat.le_of_not_lt h17
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.26) (g:=1.763) (j:=19.991) (k:=59.037) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (19874:ℝ) ≤ i := by exact_mod_cast (show 19874 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h19 : i < 24470
  · rw [step (show fee (i+1) = fee i + 28 by
      have hh : 22172 ≤ i := Nat.le_of_not_lt h18
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.28) (g:=1.529) (j:=18.219) (k:=47.349) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (22172:ℝ) ≤ i := by exact_mod_cast (show 22172 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h20 : i < 26194
  · rw [step (show fee (i+1) = fee i + 23 by
      have hh : 24470 ≤ i := Nat.le_of_not_lt h19
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.30) (g:=1.320) (j:=16.800) (k:=38.286) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (24470:ℝ) ≤ i := by exact_mod_cast (show 24470 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  · rw [step (show fee (i+1) = fee i + 20 by
      have hh : 26194 ≤ i := Nat.le_of_not_lt h20
      unfold fee
      omega)]
    push_cast
    refine local_cell (q:=0.315) (g:=1.177) (j:=15.922) (k:=32.757) (by norm_num [Article169.A92N16.Bands.valid]) ?_
      (by norm_num) hn hi
    have hlu : (26194:ℝ) ≤ i := by exact_mod_cast (show 26194 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
private theorem totalWing : (∑ i ∈ range 27100, inc i) = 5445419 := by
  have h := total 0 27100
  simp only [Nat.zero_add] at h
  rw [h]
  norm_num [fee]

private theorem totalTail : (∑ i ∈ range 25035, inc (2065+i)) = 2675604 := by
  rw [total]
  norm_num [fee]

#print axioms adaptive
theorem wing_grid (hn : threshold ≤ N) :
    ((region (E90N01.S N) (high N) N).card : ℝ) ≤
      0.6598996512859310996512852712 * (N:ℝ) / log N := by
  refine ((Article169.E90N01.reduction N).trans (Article169.E90N01.grid_cover N)).trans ?_
  have h := sum_le_sum (s := range 27100) fun i hi => adaptive hn (mem_range.mp hi)
  rw [← mul_sum,← sum_div,sum_add_distrib,Article169.A88N15.sum_acc,
    Article169.E90N01.price_sum,totalWing] at h
  refine h.trans_eq ?_
  unfold Article169.E90N01.scale
  norm_num
  ring

theorem tail_grid (hn : threshold ≤ N) :
    ((region (tailS N) (high N) N).card : ℝ) ≤
      0.5378558743379105558743373727 * ((N:ℝ)/log N) := by
  have heq : (region (tailS N) (high N) N).card =
      ∑ m ∈ tailS N, (partners (high N) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ tailS N, Article169.E90N01.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.E90N01.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (Article169.E90N01.row_nonneg N)
    (fun i ↦ node (2065+i)) (strip N) hsub 25035 (by decide)
  rw [show node (2065+25035) = 371/1149 by norm_num [Article169.E90N01.node,Article169.E90N01.X]] at h
  refine (A88N10.cut_sum N (Article169.E90N01.row N)
    (by norm_num [Article169.E90N01.node,Article169.E90N01.X] : (0.105:ℝ) ≤ node 2065)
    (by norm_num [Article169.E90N01.node,Article169.E90N01.X] : node 2065 ≤ 371/1149)
    (fun r _ => Article169.E90N01.row_nonneg N r)).trans ?_
  have h' := sum_le_sum (s := range 25035) fun i hi ↦
    adaptive hn (i:=2065+i) (by have := mem_range.mp hi; omega)
  rw [← mul_sum,← sum_div,sum_add_distrib,Article169.B90N16.right_sum,
    totalTail] at h'
  refine (add_le_add (first_half hn) (h.trans h')).trans_eq ?_
  unfold Article169.E90N01.scale
  norm_num
  ring

theorem grid_tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) ≤
      (8.000000000000000016 * 0.5378558743379105558743373727 + 1/10^99) * H N :=
  A92N16.paid_cap hn he (Best91.tail_embedding hn) (tail_grid hn)

theorem wing_bound (hn : threshold ≤ N) (he : Even N) :
    ((A90N18.wing N A90N18.Y).card:ℝ) ≤
      (8.000000000000000016 * 0.6598996512859310996512852712 + 1/10^99) * H N :=
  Precision91.wing_bound hn he E90N01.cover (wing_grid hn)

#print axioms grid_tail_bound
#print axioms wing_bound

open A88N05 (onAP corrected)
open A90N09.Joint (moduli mass mass_bound)
open A90N09.Lift (full full_eq defect single_cost distribution)
open A90N09.Joint.Flex (collect retained exceptional_cost)
open Product86 (exceptionSet)
variable {S : Finset ℕ}

/-- The signed defect enters the AP count with a minus sign.
Each positive summand therefore saves twice its size. -/
def unitGain (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ x ∈ region S (high N) N, ∑ q ∈ moduli N,
    (|weight N q * defect N (x.1*x.2) q| + weight N q * defect N (x.1*x.2) q)

def delta (N : ℕ) (S : Finset ℕ) (q : ℕ) : ℝ :=
  weight N q * (full S (high N) N q - corrected S (high N) N (exceptionSet N) q)

def gain (N : ℕ) (S : Finset ℕ) : ℝ :=
  unitGain N S + (∑ q ∈ moduli N, (|delta N S q| - delta N S q)) +
    max 0 (-retained S (high N) N)

theorem gain_nn (N : ℕ) (S : Finset ℕ) : 0 ≤ gain N S := by
  refine add_nonneg (add_nonneg ?_ (sum_nonneg fun q _ => sub_nonneg.mpr (le_abs_self _)))
    (le_max_left _ _)
  refine sum_nonneg fun x _ => sum_nonneg fun q _ => ?_
  exact neg_le_iff_add_nonneg.mp (neg_le_abs _)

theorem signed_unit (hn : threshold ≤ N) (hs : Admissible S N) :
    (∑ q ∈ moduli N, weight N q * ((onAP S (high N) N q).card:ℝ)) -
      (∑ q ∈ moduli N, weight N q * full S (high N) N q) + unitGain N S ≤
        H N / 10^130 := by
  rw [← sum_sub_distrib]
  simp_rw [Shift89.test_eq,full_eq,mul_sum,← sum_sub_distrib]
  rw [sum_comm,unitGain,← sum_add_distrib]
  refine (sum_le_sum fun x hx ↦ ?_).trans (Shift89.moment_cost (high_band hn) hn hs.range)
  refine le_trans ?_ (single_cost hn (mem_filter.mp hx).2 (Precision91.product_tag hn hs hx))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  unfold defect
  linarith only

theorem signed_price (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    (∑ x ∈ region S (high N) N, payment N (weight N) x) + gain N S ≤
      rate N * (region S (high N) N).card + H N / 10^125 := by
  let T := high N
  have h : (∑ q ∈ moduli N, weight N q * full S T N q) -
      (∑ q ∈ moduli N, weight N q * corrected S T N (exceptionSet N) q) +
      (∑ q ∈ moduli N, (|delta N S q| - delta N S q)) ≤ H N / 10^241 := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine le_trans ?_ (distribution S T hn (high_band hn) hs.range he)
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_sub,← abs_mul]
    change delta N S q + (|delta N S q| - delta N S q) ≤ |delta N S q|
    linarith only
  rw [collect] at h
  have eq : (∑ x ∈ region S T N, payment N (weight N) x) =
      ∑ q ∈ moduli N, weight N q * ((onAP S T N q).card:ℝ) := by
    unfold payment
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hrate := A90N09.rate_le N
  rw [add_mul,add_div] at hrate
  have hu := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  have hm := mul_le_mul_of_nonneg_right (mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hr : retained S T N + max 0 (-retained S T N) ≤
      (8.000000000000000015 * (1/10^40) * CN N / log N) * (region S T N).card := by
    rcases le_total 0 (retained S T N) with hr|hr
    · rw [max_eq_left (neg_nonpos.mpr hr),add_zero]
      exact exceptional_cost S T hn he
    rw [max_eq_right (neg_nonneg.mpr hr),add_neg_cancel]
    positivity
  unfold gain
  linarith only [h,eq,hu,hm,signed_unit hn hs,hr,P13.hpos (above hn)]

#print axioms gain_nn
#print axioms signed_unit
#print axioms signed_price
theorem paid_cap (hn : threshold ≤ N) (he : Even N) {X R : Finset ℕ} {a : ℝ}
    (hX : X ⊆ outputs (restrict R N) (high N) N)
    (hv0 : ((region R (high N) N).card:ℝ) ≤ a * ((N:ℝ)/log N)) :
    (X.card:ℝ) + recovery N R X + gain N (restrict R N) ≤ (8.000000000000000016 * a + 5/10^100) * H N := by
  rw [account hX]
  let S := restrict R N
  let T := high N
  have hs : Admissible S N := admissible _ _
  have hsub : region S T N ⊆ region R T N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have h : ((survivors S T N).card:ℝ) ≤
      ((survivors S T N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ survivors S T N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S T N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]
  have hp := sum_sdiff (f:=payment N (weight N))
    (show survivors S T N ⊆ region S T N from filter_subset _ _)
  have hv : rate N * (region S T N).card ≤ 8.000000000000000016 * a * H N := by
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hsub)).trans
      hv0) (rate_nn N)).trans_eq ?_
    unfold rate H
    ring
  change ((survivors S T N).card:ℝ) +
    (∑ x ∈ region S T N \ survivors S T N, payment N (weight N) x) + gain N S ≤ _
  linarith only [h,hp,hv,signed_price hn he hs,
    A90N09.Joint.Flex.small_pairs S T hn hs.range (high_band hn),P13.hpos (above hn)]

open A90N18 (Y wing)
private theorem paid_wing (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} {a : ℝ}
    (cover : ∀ {r s : ℕ}, r ∈ primes N → s ∈ primes N → 100/1149 ≤ size N r →
      size N r < 371/1149 → 371/1149 ≤ size N s → size N r + 2 * size N s < 1 →
      r*s ≤ N → r*s ∈ S)
    (hv : ((region S (high N) N).card:ℝ) ≤ a * (N:ℝ)/log N) :
    ((wing N Y).card:ℝ) + recovery N S (wing N Y) + gain N (restrict S N) ≤ (8.000000000000000016 * a + 5/10^100) * H N := by
  rw [mul_div_assoc] at hv
  refine paid_cap hn he ?_ hv
  intro p hp
  obtain ⟨hw,heq⟩ := mem_filter.mp hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,_,hc,_,hb⟩ := A90N18.factors hn A90N18.Y_safe hw
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hw).1).1).1).1
  exact Precision91.enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (cover hr hs ha (hb heq) hc (Shift89.below hn pr ps hst hle)
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))


/-- Both charges occur separately in the marked-row inequality. -/
def tailGain (N : ℕ) := gain N (restrict (tailS N) N)

def wingGain (N : ℕ) := recovery N (E90N01.S N) (wing N Y) +
  gain N (restrict (E90N01.S N) N)

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N ≤
      (8.000000000000000016 * 0.5378558743379105558743373727 + 5/10^100) * H N :=
  paid_cap hn he (Best91.tail_embedding hn) (tail_grid hn)

theorem strict_tail (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      2.4724928000024724928e-9 * H N <
      (8.000000000000000016 * 0.5378558746469721558746464343 + 1/10^99) * H N := by
  linarith only [tail_bound hn he,P13.hpos (above hn)]

theorem wing_signed (hn : threshold ≤ N) (he : Even N) :
    ((wing N Y).card:ℝ) + wingGain N ≤
      (8.000000000000000016 * 0.6598996512859310996512852712 + 5/10^100) * H N := by
  rw [wingGain,← add_assoc]
  exact paid_wing hn he E90N01.cover (wing_grid hn)

#print axioms tail_bound
#print axioms strict_tail
#print axioms wing_signed

/-- In units of the tail charge. The mixed moment enters positively
and the fourth moment negatively. -/
def momentGain (N : ℕ) :=
  7 * (0.001812725239677 * H N - Quartic70.fourth N) +
  (B90N08.cross N - 0.00000279766423 * H N) / 6 +
  (BQ16.cross N 0 11 - 0.01152937201141124 * H N) +
  (0.000182493616299 * H N - Union92.crowded N)

theorem moment_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ momentGain N := by
  unfold momentGain
  linarith only [(B89N19.moments hn he).2,B90N08.cross_lower hn he,
    A92N06.boost hn he,Union92.crowded_le hn,A92N08.short_bound hn he]

def extra (N : ℕ) :=
  (momentGain N + tailGain N + 2 * wingGain N) / 6 +
    2.97614037911739442 * (H N / log N)

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  have hw : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (gain_nn _ _)
  have ht : 0 ≤ tailGain N := gain_nn _ _
  have hm := moment_nn hn he
  have h := (P13.hpos (above hn)).le
  have hl := log_natCast_nonneg N
  unfold extra
  positivity

open Best92 (reserve)
open Reverse92 (score)
theorem lower (hn : threshold ≤ N) (he : Even N) :
    1.532971649907820611770 * H N + 2 * reserve N + 2 * extra N +
      2 * H N / 10^107 < score N := by
  unfold score reserve extra momentGain
  have h := Best92.anchor hn he
  unfold A92N18.scored at h
  linarith only [h,Union92.combined hn,wing_signed hn he,Fine91.core_cap hn he,
    tail_bound hn he,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.766485824953910305885 * H N + reserve N + extra N +
      ((B90N16.spare N).card:ℝ) < (D12 N:ℝ) := by
  have h := lower hn he
  unfold score at h
  rw [← B90N16.two_split N,Nat.cast_add]
  linarith only [h,B90N16.fresh_cut hn Y,Clip90.split N Y]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766485824953910305885 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,Best92.reserve_nn hn,extra_nn hn he,
    Nat.cast_nonneg (α:=ℝ) (B90N16.spare N).card]

theorem target (hn : threshold ≤ N) (he : Even N) :
    Frontier92.baseline N + 1.0327325866672e-8 * H N + 8 * extra N <
      Frontier92.obstruction N + 2e-99 * H N +
      8 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold Frontier92.baseline
  linarith only [h,(Frontier92.pinpoint hn he).1]

#print axioms moment_nn
#print axioms extra_nn
#print axioms lower
#print axioms signed
#print axioms chen
#print axioms target
end Article169.A93N20
