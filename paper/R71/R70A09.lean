import Coupled69
import R66A16
import Route52.J15a
import Route54.U18

/-! Sieve only the admissible interval of the switched prime coordinate.
Take differences of the SAME upper weights before applying the two BV errors.
The charge for the removed length competes with the old outside mass. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.R70A09
open Finset Real Filter Sift U15 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.BQ06.bv Article169.BQ06.u Article169.BQ06.radius
  Article169.BQ06.lam Article169.BQ06.range_u Article169.BQ06.window
  Article169.BQ06.weight_pos from Route60.Q06
open private Article169.BG06.large Article169.BG06.scale from Route57.G06
open private Article169.BP06.span from Route59.P06
open private Article169.BE13.x from Route56.E13
open private Article169.BN06.short from Route58.N06
open private Article169.R64A08.support Article169.R64A08.residual
  Article169.R64A08.density Article169.R64A08.y Article169.R64A08.ends
  Article169.R64A08.logs Article169.R64A08.logpos Article169.R64A08.logbounds
  Article169.R64A08.cost_eq from R64A08
open private Article169.R66A16.covered from R66A16
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N r X L : ℕ} {t : ℝ}

private def major (t : ℝ) (N r q : ℕ) : ℝ :=
  vonMangoldt q * wSum (BG06.sieving N) (Article169.BQ06.lam t N r) (N-r*q)

private theorem dominates (hn : threshold ≤ N) (t : ℝ) (r q : ℕ) :
    BQ06.weight N r q ≤ major t N r q := by
  have hD : 1 < Kernel53.level N 0.1249 (Article169.BQ06.radius t N r) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.1249)).trans_le (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left
    ((upperWeights_riLam_split (primeSplit_filter (is_prime N 0.1249) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper (N-r*q)) vonMangoldt_nonneg

private theorem prefix_error (hn : threshold ≤ N) (hr : r ∈ rows N) (ht : 0.49 ≤ t)
    (hb : BQ06.uniform (t + 0.0000000000000000001) (N/r+1)) (hx : X ≤ N/r) :
    |(∑ q ∈ Icc 1 X, major t N r q) -
      (X:ℝ) * wDensity (BG06.sieving N) Decomp.gShift (Article169.BQ06.lam t N r)| ≤
      ((N:ℝ)/r) * (0.0000000000000000001 * CN N / log N) := by
  let e (d : ℕ) := F20.psiAP X d (BG06.residue N r d) - (X:ℝ) / d.totient
  let A := (BG06.moduli N).filter fun d => Article169.BQ06.lam t N r d ≠ 0
  have hsub : A ⊆ Icc 1 ⌊(↑(N/r+1 : ℕ):ℝ)^(t+0.0000000000000000001)⌋₊ :=
    fun _ h => Article169.R64A08.support hn hr ht (mem_filter.mp h).1 (mem_filter.mp h).2
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  have sw : (∑ q ∈ Icc 1 X, major t N r q) = ∑ d ∈ BG06.moduli N,
      Article169.BQ06.lam t N r d * F20.psiAP X d (BG06.residue N r d) := by
    simp only [major, wSum, sum_filter, mul_sum, F20.psiAP, Nat.floor_natCast]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => sum_congr rfl fun q hq => ?_
    simp only [BG06.switch_iff hn hr hd ((mem_Icc.mp hq).2.trans hx)]
    split <;> simp [mul_comm]
  have eq : (∑ q ∈ Icc 1 X, major t N r q) -
      (X:ℝ) * wDensity (BG06.sieving N) Decomp.gShift (Article169.BQ06.lam t N r) =
      ∑ d ∈ A, Article169.BQ06.lam t N r d * e d := by
    rw [sw, show (∑ d ∈ A, Article169.BQ06.lam t N r d * e d) =
        ∑ d ∈ BG06.moduli N, Article169.BQ06.lam t N r d * e d from
        sum_filter_of_ne fun d _ h => left_ne_zero_of_mul h]
    rw [wDensity, BG06.moduli, modulus, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
    unfold e
    ring
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun d => |e d|) fun d hd => ?_) ?_
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds
      (D:=Article169.BQ06.radius t N r) hn (by norm_num : (0:ℝ) < 0.1249) true
      (mem_filter.mp hd).1).1
  · exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      ((hb (BG06.residue N r) (BG06.reduced N r) X (hx.trans (Nat.le_succ _))).trans
        (Article169.R64A08.residual hn hr))

/-- The open left endpoint is removed before applying the sieve. -/
def segment (L X : ℕ) := Icc 1 X \ Icc 1 L

theorem interval_mass (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5)
    (hb : BQ06.uniform (t + 0.0000000000000000001) (N/r+1))
    (hl : L ≤ X) (hx : X ≤ N/r) :
    (∑ q ∈ segment L X, BQ06.weight N r q) * (t * (1 - log r / log N)) ≤
      (4.000000000000000008 * ((X:ℝ)-L) + 0.000000000000000000059 * ((N:ℝ)/r)) *
        (CN N / log N) := by
  have h₁ := (abs_le.mp (prefix_error hn hr ht.1 hb hx)).2
  have h₂ := (abs_le.mp (prefix_error hn hr ht.1 hb (hl.trans hx))).1
  have h₃ : (∑ q ∈ segment L X, BQ06.weight N r q) ≤
      (∑ q ∈ Icc 1 X, major t N r q) - (∑ q ∈ Icc 1 L, major t N r q) := by
    rw [← sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hl)]
    exact sum_le_sum fun q _ => dominates hn t r q
  let E := ((N:ℝ)/r) * (0.0000000000000000001 * CN N / log N)
  have hu : (∑ q ∈ segment L X, BQ06.weight N r q) ≤
      ((X:ℝ)-L) * wDensity (BG06.sieving N) Decomp.gShift (Article169.BQ06.lam t N r) +
        2 * E := by
    unfold E
    linarith only [h₁,h₂,h₃]
  obtain ⟨ha,hb'⟩ := Article169.BQ06.window hn hr ht
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hL := log_pos (Article169.BG06.large hn)
  have hE : 0 ≤ 2*E := by unfold E; positivity
  have hd := mul_le_mul_of_nonneg_left (Article169.R64A08.density hn he hr ht)
    (sub_nonneg.mpr (Nat.cast_le.mpr hl : (L:ℝ) ≤ X))
  have hs := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ t * Article169.BQ06.u N r by linarith only [ha])
  have eq : 1 - log r / log N = Article169.BQ06.u N r := by
    rw [Article169.BQ06.u, Article169.BP06.span, Article169.BE13.x, sub_add_cancel]
  rw [eq]
  have her := mul_le_mul_of_nonneg_left hb' hE
  unfold E at hs her
  simp only [div_eq_mul_inv] at hs hd her ⊢
  linarith only [hs,hd,her]


/-- Only the residual mass *within* the interval is charged after truncation. -/
def inside (N r L X : ℕ) : ℝ :=
  (∑ q ∈ segment L X \ Q16.Q N r, BQ06.weight N r q) / log ((N:ℝ)/r)

open BQ06

/-- Localized version of the small-coordinate comparison of R64A08. -/
private theorem compare (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hsub : Q16.Q N r ⊆ segment L X) :
    ((Q16.Q N r).card:ℝ) + inside N r L X ≤
      (∑ q ∈ segment L X, weight N r q) / log (Article169.R64A08.y N r) +
        2 * Article169.R64A08.y N r := by
  have hl := Article169.R64A08.logpos hn hr
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hy : 0 < Article169.R64A08.y N r := by unfold Article169.R64A08.y; positivity
  have hz : (N:ℝ) ^ (0.1249:ℝ) < Article169.R64A08.y N r := by
    rw [← log_lt_log_iff (by positivity) hy, log_rpow hp, (Article169.R64A08.logs hn hr).1]
    exact mul_lt_mul_of_pos_right (by linarith only [(Article169.BQ06.range_u hn hr).1])
      (log_pos (Article169.BG06.large hn))
  have hpoint (q : ℕ) (hq : q ∈ Q16.Q N r) :
      (1:ℝ) ≤ weight N r q / log (Article169.R64A08.y N r) + (if (q:ℝ) ≤ Article169.R64A08.y N r then 1 else 0) +
        (if (↑(N-r*q : ℕ) : ℝ) ≤ Article169.R64A08.y N r then 1 else 0) := by
    have hnq := div_nonneg (Article169.BQ06.weight_pos N r q) hl.le
    split_ifs <;> try linarith only [hnq]
    rename_i h1 h2
    obtain ⟨hprime,_,_,hval,_⟩ := mem_filter.mp hq
    have hs : siftInd (BG06.sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      intro p h hdiv
      exact ((S10.small_lt_z hn h).trans (hz.trans (lt_of_not_ge h2))).ne (congrArg Nat.cast
        ((Nat.prime_dvd_prime_iff_eq (is_prime N _ p h) hval).mp hdiv))
    rw [add_zero,add_zero,one_le_div hl,BQ06.weight,hs,mul_one,
      vonMangoldt_apply_prime (mem_filter.mp hprime).2]
    exact (log_lt_log hy (lt_of_not_ge h1)).le
  have hq := Article169.BN06.short (s := Q16.Q N r) (f := fun q => q)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.pos) (fun _ _ _ _ h => h) hy.le
  have hv := Article169.BN06.short (s := Q16.Q N r) (f := fun q => N-r*q)
    (fun _ h => (mem_filter.mp h).2.2.2.1.pos) (by
      intro a ha b hb heq
      have ha' := (mem_filter.mp (show a ∈ Q16.Q N r from ha)).2.2.1
      have hb' := (mem_filter.mp (show b ∈ Q16.Q N r from hb)).2.2.1
      exact Nat.eq_of_mul_eq_mul_left (row_prime hr).pos (by dsimp at heq; omega)) hy.le
  have hh := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib, ← sum_div] at hh
  have hx : inside N r L X ≤ (∑ q ∈ segment L X \ Q16.Q N r, weight N r q) / log (Article169.R64A08.y N r) :=
    div_le_div_of_nonneg_left (sum_nonneg fun q _ => Article169.BQ06.weight_pos N r q) hl (Article169.R64A08.logbounds hn hr).2
  rw [← sum_sdiff hsub, add_div]
  linarith only [hh,hx,hq,hv]

/-- The part of the leading term removed by restricting q to (L,X]. -/
def cut (N r L X : ℕ) : ℝ :=
  8 * ((N:ℝ)/r - ((X:ℝ)-L)) * CN N / log ((N:ℝ)/r)^2

def rate : ℝ := 0.4999999999999999998
def factor : ℝ := 8.0000000000000000196

private theorem log_span (hn : threshold ≤ N) (hr : r ∈ rows N) :
    log ((N:ℝ)/r) = (1 - log r / log N) * log N := by
  rw [(Article169.R64A08.logs hn hr).2, Article169.BQ06.u, Article169.BP06.span,
    Article169.BE13.x, sub_add_cancel]

private theorem priced (hn : threshold ≤ N) (hr : r ∈ rows N) :
    H N * R64A08.rowCost N r * log ((N:ℝ)/r)^2 = ((N:ℝ)/r) * CN N := by
  have hL := log_pos (Article169.BG06.large hn)
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hu : 0 < Article169.BQ06.u N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  rw [Article169.R64A08.cost_eq, (Article169.R64A08.logs hn hr).2, H]
  field_simp

private theorem quote (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hb : uniform (rate + 0.0000000000000000001) (N/r+1))
    (hl : L ≤ X) (hx : X ≤ N/r) (hsub : Q16.Q N r ⊆ segment L X) :
    ((Q16.Q N r).card:ℝ) + (inside N r L X + cut N r L X) ≤
      factor * H N * R64A08.rowCost N r + 2 * Article169.R64A08.y N r := by
  let D := (∑ q ∈ segment L X, weight N r q) / log (Article169.R64A08.y N r)
  have hL := log_pos (Article169.BG06.large hn)
  have hp := Article169.R64A08.logpos hn hr
  have hm := hp.trans_le (Article169.R64A08.logbounds hn hr).2
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd : 0 ≤ D := div_nonneg (sum_nonneg fun q _ => Article169.BQ06.weight_pos N r q) hp.le
  have hlog : 0.99999999999999999998 * log ((N:ℝ)/r) ≤ log (Article169.R64A08.y N r) := by
    rw [(Article169.R64A08.logs hn hr).2, ← mul_assoc]
    exact (Article169.R64A08.logbounds hn hr).1
  have h₁ := mul_le_mul_of_nonneg_left hlog hd
  rw [show D * log (Article169.R64A08.y N r) = (∑ q ∈ segment L X, weight N r q)
    from div_mul_cancel₀ _ hp.ne'] at h₁
  have hrt : 0 < rate * log ((N:ℝ)/r) := mul_pos (by norm_num [rate]) hm
  have h₂ := mul_le_mul_of_nonneg_right (interval_mass hn he hr
    (t := rate) (by norm_num [rate]) hb hl hx) hL.le
  rw [mul_assoc, mul_assoc rate, ← log_span hn hr,
    mul_assoc _ (CN N / log N), div_mul_cancel₀ _ hL.ne'] at h₂
  have h₃ := (mul_le_mul_of_nonneg_right h₁ hrt.le).trans h₂
  have hlen : (X:ℝ)-L ≤ (N:ℝ)/r :=
    (sub_le_self _ (Nat.cast_nonneg L)).trans ((Nat.cast_le.mpr hx).trans Nat.cast_div_le)
  have hedge := mul_le_mul_of_nonneg_right hlen hc.le
  have hn0 : 0 ≤ (N:ℝ)/r * CN N := by positivity
  have key : D + cut N r L X ≤ factor * H N * R64A08.rowCost N r := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
    rw [add_mul, cut, div_mul_cancel₀ _ (sq_pos_of_pos hm).ne', mul_assoc factor,
      mul_assoc factor, priced hn hr]
    unfold rate at h₃
    unfold factor
    linarith only [h₃,hedge,hn0]
  have hh : ((Q16.Q N r).card:ℝ) + inside N r L X ≤
      D + 2 * Article169.R64A08.y N r := compare hn hr hsub
  linarith only [hh,key]

/-- Clamp an empty interval at the diagonal. The true upper endpoint is the
smaller of floor((N-2)/r) and ceil(r^(500000/349999))-1. -/
def endpoint (N r : ℕ) := max r (J15a.stop N r 1)

theorem endpoint_bound (hr : r ∈ rows N) : endpoint N r ≤ N/r := by
  have h : r ≤ N/r := (Nat.le_div_iff_mul_le (row_prime hr).pos).mpr
    (by simpa [sq] using (mem_filter.mp hr).2.le)
  exact max_le h ((min_le_left _ _).trans (Nat.div_le_div_right (Nat.sub_le _ _)))

theorem targets (hr : r ∈ rows N) : Q16.Q N r ⊆ segment r (endpoint N r) := by
  intro q hq
  have hm : q ∈ (Q16.Q N r).filter fun q => 1 < N - r*q :=
    mem_filter.mpr ⟨hq,(mem_filter.mp hq).2.2.2.1.one_lt⟩
  rw [J15a.row_eq (row_prime hr)] at hm
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
  exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨(row_prime hr).pos.trans hl,hu.trans (le_max_right _ _)⟩,
    fun h => hl.not_ge (mem_Icc.mp h).2⟩

/-- For every nonempty row family member the two cuts together remove at
least r arguments from the continuous full length, even if the row is empty. -/
theorem cut_floor (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0 < 8 * (r:ℝ) * CN N / log ((N:ℝ)/r)^2 ∧
    8 * (r:ℝ) * CN N / log ((N:ℝ)/r)^2 ≤ cut N r r (endpoint N r) := by
  have hp := (Article169.R64A08.logpos hn hr).trans_le (Article169.R64A08.logbounds hn hr).2
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hu : (endpoint N r:ℝ) ≤ (N:ℝ)/r :=
    (Nat.cast_le.mpr (endpoint_bound hr)).trans Nat.cast_div_le
  refine ⟨by positivity, div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hc.le)
    (sq_nonneg _)⟩
  linarith only [hu]

/-- Use the better comparison separately on each row. -/
def gain (N r : ℕ) := max (extra N r)
  (inside N r r (endpoint N r) + cut N r r (endpoint N r))

theorem gain_floor (hn : threshold ≤ N) (hr : r ∈ rows N) :
    8 * (r:ℝ) * CN N / log ((N:ℝ)/r)^2 ≤ gain N r := by
  have h : 0 ≤ inside N r r (endpoint N r) :=
    div_nonneg (sum_nonneg fun q _ => Article169.BQ06.weight_pos N r q)
      ((Article169.R64A08.logpos hn hr).le.trans (Article169.R64A08.logbounds hn hr).2)
  exact (cut_floor hn hr).2.trans ((le_add_of_nonneg_left h).trans (le_max_right _ _))

private theorem row (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hb : uniform (rate + 0.0000000000000000001) (N/r+1)) :
    ((Q16.Q N r).card:ℝ) + gain N r ≤
      factor * H N * R64A08.rowCost N r + 2 * Article169.R64A08.y N r := by
  rw [gain, add_max]
  refine max_le ?_ (quote hn he hr hb (le_max_left _ _) (endpoint_bound hr) (targets hr))
  have hsub : Q16.Q N r ⊆ segment 0 (N/r) := by
    intro q hq
    have h := mem_Icc.mp (mem_sdiff.mp (targets hr hq)).1
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h.1,h.2.trans (endpoint_bound hr)⟩,
      fun h' => Nat.not_lt_of_le (mem_Icc.mp h').2 h.1⟩
  have hh := quote hn he hr hb (Nat.zero_le _) le_rfl hsub
  have hx : inside N r 0 (N/r) = extra N r := by simp [inside,segment,extra]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hz : 0 ≤ cut N r 0 (N/r) := by
    rw [cut,Nat.cast_zero,sub_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr Nat.cast_div_le)) hc.le) (sq_nonneg _)
  rw [hx] at hh
  linarith only [hh,hz]

/-- Below the R66A16 edge, either discard the row using the small-coordinate
bound or charge the excess of its gain over its entire sieve allowance. -/
def localGain (N r : ℕ) : ℝ :=
  if R66A16.edge < log r / log N then gain N r
  else max 0 (gain N r - factor * H N * R64A08.rowCost N r)

def credit (N : ℕ) : ℝ :=
  (∑ r ∈ BE13.active N, localGain N r) +
    factor * H N * (0.65667980108567116223 - ∑ r ∈ R66A16.longRows N, R64A08.rowCost N r)

theorem long_gain (hn : threshold ≤ N) :
    (∑ r ∈ R66A16.longRows N, gain N r) ≤ credit N := by
  rw [credit, R66A16.longRows, sum_filter]
  refine le_add_of_le_of_nonneg (sum_le_sum fun r _ => ?_) (mul_nonneg
    (mul_nonneg (by norm_num [factor]) (P13.hpos (above hn)).le)
    (sub_nonneg.mpr (R66A16.long_price hn)))
  unfold localGain
  split <;> first | exact le_rfl | exact le_max_left _ _

theorem full_gain (hn : threshold ≤ N) :
    (∑ r ∈ BE13.active N, gain N r) + 8 * R66A16.remainder N * H N -
      0.000000000000015854638 * H N ≤ credit N := by
  have hh (r : ℕ) (_ : r ∈ BE13.active N) :
      gain N r + factor * H N *
        (if R66A16.edge < log r / log N then R64A08.rowCost N r else 0) ≤
      localGain N r + factor * H N * R64A08.rowCost N r := by
    unfold localGain
    split
    · exact le_rfl
    · rw [mul_zero,add_zero]
      exact sub_le_iff_le_add.mp (le_max_right _ _)
  have hs := sum_le_sum hh
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter] at hs
  have hm := mul_nonneg (R66A16.remainder_nonneg hn) (P13.hpos (above hn)).le
  unfold R66A16.remainder at hm ⊢
  unfold credit R66A16.longRows factor
  unfold factor at hs
  linarith only [hs,hm,P13.hpos (above hn)]

/-- Both alternatives in the previous best credit survive the truncation. -/
theorem dominates_previous (hn : threshold ≤ N) : R66A16.bestCredit N ≤ credit N := by
  refine max_le (le_trans ?_ (long_gain hn)) (le_trans ?_ (full_gain hn))
  · exact sum_le_sum fun _ _ => le_max_left _ _
  · have h : BQ06.credit N ≤ ∑ r ∈ BE13.active N, gain N r :=
      sum_le_sum fun _ _ => le_max_left _ _
    linarith only [h]

theorem positive (hn : threshold ≤ N) : 0 < credit N := by
  have hl := (R66A16.long_window hn).1
  have hne : (R66A16.longRows N).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hl
    norm_num at hl
  refine lt_of_lt_of_le (sum_pos (fun r hr => ?_) hne) (long_gain hn)
  have h : r ∈ rows N := (mem_filter.mp (mem_filter.mp hr).1).1
  exact (cut_floor hn h).1.trans_le (gain_floor hn h)

/-- Explicit finite form with the two prefix estimates supplied by the same
maximal BV bound. The diagonal is charged once, outside the truncated rows. -/
theorem finite (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ BE13.active N, uniform (rate + 0.0000000000000000001) (N/r+1)) :
    (OffDiagonal.count N : ℝ) + credit N + (Q06.diagonal N).card ≤
      5.253438408685369310711 * H N := by
  have hrow (r : ℕ) (hr : r ∈ BE13.active N) :
      ((Q16.Q N r).card:ℝ) + localGain N r ≤
        factor * H N * (if R66A16.edge < log r / log N then R64A08.rowCost N r else 0) +
          2 * Article169.R64A08.y N r := by
    have hr' := (mem_filter.mp hr).1
    have h := row hn he hr' (hb r hr)
    unfold localGain
    split
    · exact h
    · rename_i hle
      rw [mul_zero, zero_add, add_max, add_zero]
      refine max_le ?_ (by linarith only [h])
      linarith only [Article169.R66A16.covered hn hr' (le_of_not_gt hle),
        Nat.cast_nonneg (α := ℝ) (Q16.Q N r).card]
  have hh := sum_le_sum hrow
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter] at hh
  have hs := sum_filter_add_sum_filter_not (rows N)
    (fun r : ℕ => log r / log N ≤ 0.411764013840016) (fun r => ((Q16.Q N r).card:ℝ))
  change (∑ r ∈ BE13.smallRows N, ((Q16.Q N r).card:ℝ)) +
    (∑ r ∈ BE13.active N, ((Q16.Q N r).card:ℝ)) = _ at hs
  rw [U15.count_eq, Nat.cast_sum, ← hs, credit, R66A16.longRows]
  unfold factor at hh ⊢
  linarith only [hh,Article169.R64A08.ends hn,BE13.short_pairs hn,Q06.bound hn,
    P13.hpos (above hn)]

/-- No distribution hypothesis in the eventual result. -/
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) + credit N + (Q06.diagonal N).card ≤
      5.253438408685369310711 * H N := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Article169.BQ06.bv (b := rate + 0.0000000000000000001) (by norm_num [rate]))
  filter_upwards [eventually_ge_atTop threshold, eventually_ge_atTop (m^2)] with N hn hN he
  apply finite hn he
  intro r hr
  have hs : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hN)
  have h : r ∈ rows N := (mem_filter.mp hr).1
  exact hm _ (Nat.cast_le.mp (hs.trans (Article169.BG06.scale h)))

open private Article169.Ux18.theta_lower from Route54.U18

/-- A fixed multiplicative interval below the square-root boundary. -/
def band (N : ℕ) := (⌊0.99999 * √(N:ℝ)⌋₊).primesLE \ (⌊0.00001 * √(N:ℝ)⌋₊).primesLE

private theorem band_mass (hn : threshold ≤ N) :
    0.67997 * √(N:ℝ) ≤ ∑ r ∈ band N, log r := by
  have hs : 10^21 ≤ √(N:ℝ) := le_sqrt_of_sq_le
    (by linarith only [K15.huge hn,log_le_self (Nat.cast_nonneg N)])
  have ht := Article169.Ux18.theta_lower
    (show 10^20 ≤ 0.99999 * √(N:ℝ) by linarith only [hs])
  have hu := Chebyshev.theta_le_log4_mul_x (show 0 ≤ 0.00001 * √(N:ℝ) by positivity)
  have h4 : log 4 ≤ 1.387 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  rw [Chebyshev.theta_eq_sum_primesLE] at ht hu
  rw [band,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono
    (show 0.00001 * √(N:ℝ) ≤ 0.99999 * √(N:ℝ) by linarith only [hs])))]
  linarith only [ht,hu,mul_le_mul_of_nonneg_right h4 (sqrt_nonneg (N:ℝ)),hs]

private theorem band_spec (hn : threshold ≤ N) (hr : r ∈ band N) :
    r ∈ R66A16.longRows N ∧ 0.00001 * √(N:ℝ) ≤ r ∧
    log r ≤ 0.5 * log N ∧ log ((N:ℝ)/r) ≤ 0.50001 * log N := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hr
  obtain ⟨hrx,hp⟩ := Nat.mem_primesLE.mp h₁
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have h0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hp.pos
  have hs := sqrt_pos.mpr hN
  have hlo : 0.00001 * √(N:ℝ) ≤ r := le_of_not_gt fun h =>
    h₂ (Nat.mem_primesLE.mpr ⟨Nat.le_floor h.le,hp⟩)
  have hhi : (r:ℝ) < √(N:ℝ) :=
    ((Nat.le_floor_iff (by positivity)).mp hrx).trans_lt (by linarith only [hs])
  have hx := log_lt_log h0 hhi
  have hy := log_le_log hs (show √(N:ℝ) ≤ 100000 * (r:ℝ) by linarith only [hlo,hs])
  rw [log_mul (by norm_num) h0.ne',log_sqrt hN.le] at hy
  rw [log_sqrt hN.le] at hx
  have hz : 0.49999 * log N < log r := by
    linarith only [K15.huge hn,hy,log_le_self (by norm_num : (0:ℝ) ≤ 100000)]
  have hsq : r^2 < N := by
    have h := pow_lt_pow_left₀ hhi h0.le (by decide : 2 ≠ 0)
    rw [sq_sqrt hN.le] at h
    exact_mod_cast h
  have hlt : r < N := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt hsq
  have hs' : r ∈ rows N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hlt,hp⟩,by linarith only [hL,hz]⟩,hsq⟩
  have hj := (lt_div_iff₀ hL).mpr hz
  have hlong : r ∈ R66A16.longRows N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨hs',not_le.mpr (by linarith only [hj])⟩,
    lt_trans (by norm_num [R66A16.edge,b170]) hj⟩
  refine ⟨hlong,hlo,by linarith only [hx],?_⟩
  rw [log_div hN.ne' h0.ne']
  linarith only [hz]

/-- Charge each pair to its larger member. The Chebyshev upper bound
controls all prefixes, avoiding a replacement of every r by the left endpoint. -/
private theorem ordered_pairs (s : Finset ℕ) (hs : ∀ r ∈ s, Nat.Prime r) :
    (∑ r ∈ s, log r)^2 ≤ 2 * 1.387 * ∑ r ∈ s, (r:ℝ) * log r := by
  let f (r q : ℕ) := if q ≤ r then log r * log q else 0
  have h4 : log 4 ≤ 1.387 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have hp (r : ℕ) (_ : r ∈ s) : (∑ q ∈ s, f r q) ≤ 1.387 * ((r:ℝ) * log r) := by
    have sub : s.filter (fun q => q ≤ r) ⊆ r.primesLE := fun q h =>
      Nat.mem_primesLE.mpr ⟨(mem_filter.mp h).2,hs q (mem_filter.mp h).1⟩
    have hu := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) r)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at hu
    have h := (sum_le_sum_of_subset_of_nonneg sub
      (fun q _ _ => log_natCast_nonneg q)).trans
      (hu.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)))
    unfold f
    rw [← sum_filter,← mul_sum]
    exact (mul_le_mul_of_nonneg_left h (log_natCast_nonneg r)).trans_eq (by ring)
  have h₁ : (∑ r ∈ s, log r)^2 ≤ ∑ r ∈ s, ∑ q ∈ s, (f r q + f q r) := by
    rw [sq,sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    have h := mul_nonneg (log_natCast_nonneg r) (log_natCast_nonneg q)
    unfold f
    split_ifs <;> first | omega | linarith only [h]
  simp only [sum_add_distrib] at h₁
  rw [sum_comm (f := fun r q => f q r)] at h₁
  have h₂ := sum_le_sum hp
  rw [← mul_sum] at h₂
  linarith only [h₁,h₂]

private theorem band_first (hn : threshold ≤ N) :
    0.3333 * (N:ℝ) ≤ (∑ r ∈ band N, (r:ℝ)) * log N := by
  have h := pow_le_pow_left₀ (by positivity) (band_mass hn) 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg N)] at h
  have h' := ordered_pairs (band N) (fun _ hr => Nat.prime_of_mem_primesLE (mem_sdiff.mp hr).1)
  have hs (r : ℕ) (hr : r ∈ band N) :
      (r:ℝ) * log r ≤ (r:ℝ) * (0.5 * log N) :=
    mul_le_mul_of_nonneg_left (band_spec hn hr).2.2.1 (Nat.cast_nonneg _)
  have hh := sum_le_sum hs
  rw [← sum_mul] at hh
  linarith only [h,h',hh,Nat.cast_nonneg (α := ℝ) N]

/-- Absolute main-term recovery from the diagonal-side deletion alone.
The upper-end truncation and any extra sifted mass are left unused here. -/
theorem credit_floor (hn : threshold ≤ N) : 10.66 * (H N / log N) ≤ credit N := by
  have hL := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hsub : band N ⊆ R66A16.longRows N := fun _ hr => (band_spec hn hr).1
  have hh : (∑ r ∈ band N, gain N r) ≤ credit N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun r hr _ => ?_) (long_gain hn)
    have h : r ∈ rows N := (mem_filter.mp (mem_filter.mp hr).1).1
    exact (cut_floor hn h).1.le.trans (gain_floor hn h)
  have hrow (r : ℕ) (hr : r ∈ band N) :
      (r:ℝ) * (8 * CN N / (0.50001 * log N)^2) ≤ gain N r := by
    have h : r ∈ rows N := (mem_filter.mp (mem_filter.mp (hsub hr)).1).1
    have hp := (Article169.R64A08.logpos hn h).trans_le (Article169.R64A08.logbounds hn h).2
    rw [← mul_div_assoc,← mul_assoc,mul_comm (r:ℝ)]
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le (band_spec hn hr).2.2.2 2)) (gain_floor hn h)
  have hs := sum_le_sum hrow
  rw [← sum_mul] at hs
  refine le_trans ?_ (hs.trans hh)
  unfold H
  field_simp
  linarith only [band_first hn,Nat.cast_nonneg (α := ℝ) N]

/-- Compared with R66A16.best_charged, the coefficient strictly decreases
even after keeping its entire credit. The explicit floor is an alternative. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) + (Q06.diagonal N).card +
      max (R66A16.bestCredit N) (10.66 * (H N / log N)) ≤
        5.253438408685369310711 * H N ∧
    5.253438408685369310711 * H N < 5.253438408685369311762 * H N := by
  filter_upwards [eventually_ge_atTop threshold,eventual] with N hn h he
  have hm := max_le (dominates_previous hn) (credit_floor hn)
  exact ⟨by linarith only [hm,h he],mul_lt_mul_of_pos_right (by norm_num) (P13.hpos (above hn))⟩

/-- The entire excluded semiprime count, including the small-product tail. -/
theorem excluded : ∀ᶠ N : ℕ in atTop, Even N →
    (B b170 N:ℝ) + max (R66A16.bestCredit N) (10.66 * (H N / log N)) <
      5.253438408685369310712 * H N := by
  filter_upwards [eventually_ge_atTop threshold,main] with N hn h he
  linarith only [(h he).1,(OffDiagonal.sandwich hn).2,P13.hpos (above hn),
    Nat.cast_nonneg (α := ℝ) (Q06.diagonal N).card]

/-- Eliminate the off-diagonal term and total distribution error in the
coupled estimate. The sign of the remaining expression is still open. -/
theorem coupled : ∀ᶠ N : ℕ in atTop, Even N →
    (3439258:ℝ)/10^12 * H N +
      (0.6 * (J07a.credit N + V17.saving N + 5.3207547 * Third58.refund N - Top.total N) +
        10.8 * (Q06.diagonal N).card + 254.4424498152 * (H N / log N) -
        16.4389292 * Finish67.charge N - 8.473159564147388555679 * H N) / 27.2389292 <
      (D b170 N : ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,eventual,Prefix54.eventual] with N hn h hb he
  have hc := Coupled69.balance hn he
  unfold Coupled69.cost Peak66.pending Sharp54.bill at hc
  refine lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))) hc
  linarith only [h he,credit_floor hn,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms interval_mass
#print axioms targets
#print axioms gain_floor
#print axioms dominates_previous
#print axioms credit_floor
#print axioms finite
#print axioms eventual
#print axioms main
#print axioms excluded
#print axioms coupled
end Article169.R70A09
