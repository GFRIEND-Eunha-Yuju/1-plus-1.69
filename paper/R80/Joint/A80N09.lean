import Close79
import Level79
import A79N09

/-! Signed control of the optimized switched sieve at the printed threshold.
Near the diagonal the complementary Selberg cap already pays for the row.
No progression estimate at all is charged there. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A80N09
open Finset Real Filter Sift U15 A76N09 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open A77N09 (proportion)
open A78N09 (unitCost)
open A78N19 (removed earlyLoss lateLoss)
open A79N19 (drift pick best79 net79 factor79 rate79 clipped)
open private Article169.A76N09.sub from A76N09
open private Article169.A78N09.unit_nn Article169.A78N09.full from A78N09
open private Article169.A78N19.removed_nn from A78N19
open private Article169.A79N19.exists_pick Article169.A79N19.support
  Article169.A79N19.logbounds Article169.A79N19.logpos Article169.A79N19.logs
  Article169.A79N19.mean Article169.A79N19.y from A79N19
open private Article169.BQ06.lam Article169.BQ06.u Article169.BQ06.range_u
  Article169.BQ06.radius from Route60.Q06
open private Article169.BG06.large Article169.BG06.scale from Route57.G06
open private Article169.R64A08.cost_eq from R64A08
open private Article169.A77N12.cn from A77N12
local notation "Y" => Article169.A79N19.y
local notation "U" => Article169.BQ06.u
local notation "Λ₀" => Article169.BQ06.lam rate79
variable {N r x d m : ℕ} {B K : ℝ}

def inner (N : ℕ) := (main N).filter fun r ↦ r^2 ≤ N/2

private theorem half_eq (hn : threshold ≤ N) (he : Even N) :
    proportion N 0 (N/2) = 1/2 := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have h : (2:ℝ) * (↑(N/2:ℕ):ℝ) = N := by exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
  rw [proportion,Nat.cast_zero,sub_zero,div_eq_div_iff hp.ne' (by norm_num)]
  linarith only [h]

private theorem selberg (hn : threshold ≤ N) (hr : r ∈ main N) :
    pick N r (best79 N r) ≤
      (A78N09.eta * (1 - proportion N 0 (r^2)) - factor79) * unitCost N r := by
  have hsq := (mem_filter.mp (Article169.A76N09.sub hr)).2.le
  have h : clipped N r (r^2) N ≤
      proportion N (r^2) N * ((A78N09.eta - B76N09.factor) * unitCost N r) +
      proportion N (r^2) N * ((B76N09.factor - factor79) * unitCost N r) :=
    (min_le_right _ _).trans (add_le_add (min_le_right _ _) le_rfl)
  refine (min_le_right _ _).trans ((sub_le_sub_right h _).trans_eq ?_)
  rw [show proportion N (r^2) N = 1 - proportion N 0 (r^2) by
    linarith only [Article169.A78N09.full hn hsq]]
  ring

/-- A deterministic saving on every prime row above sqrt(N/2). The
small error in the two prices is charged to the removed length itself. -/
theorem diagonal_cap (hn : threshold ≤ N) (he : Even N) (hr : r ∈ main N)
    (hu : N/2 < r^2) :
    pick N r (best79 N r) + 2 * removed N (N/2) N r ≤
      0.00000000000000001 * removed N 0 (N/2) r := by
  have hs := (mem_filter.mp (Article169.A76N09.sub hr)).2.le
  have h1 : N/2 ≤ r*r-1 := by rw [sq] at hu; omega
  have h2 : r*r-1 ≤ N := by rw [sq] at hs; omega
  have hp := Article169.A78N09.unit_nn hn r
  have e : removed N 0 (N/2) r = (1/2) * (B76N09.factor * unitCost N r) := by
    rw [removed,A78N19.lo,min_eq_left h1,max_eq_right (Nat.zero_le _),
      half_eq hn he,A78N19.cap,unitCost,mul_assoc]
  have hl : removed N (N/2) N r ≤
      (proportion N 0 (r^2) - 1/2) * (B76N09.factor * unitCost N r) := by
    rw [removed,A78N19.lo,min_eq_right h2,max_eq_right h1,A78N19.cap,unitCost,
      mul_assoc B76N09.factor,← half_eq hn he]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num [B76N09.factor]) hp)
    rw [proportion,proportion,proportion,← sub_div,Nat.cast_zero,sub_zero,sub_zero]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (Nat.cast_le.mpr (by rw [sq]; exact Nat.sub_le _ _ : r*r-1 ≤ r^2)) _) (Nat.cast_nonneg _)
  rw [e]
  have h3 : proportion N 0 (r^2) ≤ 1 := by
    rw [proportion,Nat.cast_zero,sub_zero,div_le_one (zero_lt_one.trans (Article169.BG06.large hn))]
    exact Nat.cast_le.mpr hs
  have h := selberg hn hr
  unfold A78N09.eta B76N09.factor factor79 at *
  linarith only [h,hl,hp,mul_le_mul_of_nonneg_right h3 hp]

private theorem pick_prefix (_hn : threshold ≤ N) (_hr : r ∈ main N) :
    pick N r (best79 N r) ≤ drift N r 0 N := by
  refine ((Classical.choose_spec (Article169.A79N19.exists_pick N r)).2 0
    (mem_range.mpr (Nat.succ_pos _))).trans ?_
  have hd : drift N r 0 0 = 0 := by simp [drift]
  refine (min_le_left _ _).trans ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq ?_)
  rw [hd,zero_add]

/-- The remaining rows may still optimize their switch independently. -/
theorem inside_pick (hn : threshold ≤ N) (he : Even N) :
    net79 N + 3.169199999999999 * (H N / log N) ≤
      ∑ r ∈ inner N, pick N r (best79 N r) := by
  have loc (r : ℕ) (hr : r ∈ main N) :
      pick N r (best79 N r) + 2 * removed N (N/2) N r ≤
        (if r^2 ≤ N/2 then pick N r (best79 N r) else 0) +
          0.00000000000000001 * removed N 0 (N/2) r := by
    split
    · next h =>
      have hx : r*r-1 ≤ N/2 := by rw [sq] at h; omega
      have hz : removed N (N/2) N r = 0 := by
        rw [removed,A78N19.lo,max_eq_left ((min_le_right _ _).trans hx)]
        simp [proportion]
      rw [hz,mul_zero,add_zero]
      exact le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (Article169.A78N19.removed_nn hn hr _ _))
    · next h =>
      rw [zero_add]
      exact diagonal_cap hn he hr (lt_of_not_ge h)
  have hs := sum_le_sum loc
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter] at hs
  change net79 N + 2 * lateLoss N ≤ (∑ r ∈ inner N, pick N r (best79 N r)) +
      0.00000000000000001 * earlyLoss N at hs
  linarith only [hs,A79N19.late_finite hn,A79N19.restoration hn,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem inside (hn : threshold ≤ N) (he : Even N) :
    net79 N + 3.169199999999999 * (H N / log N) ≤
      ∑ r ∈ inner N, drift N r 0 N :=
  (inside_pick hn he).trans (sum_le_sum fun _ hr ↦ pick_prefix hn (mem_filter.mp hr).1)

#print axioms diagonal_cap
#print axioms inside

/- Single interval errors. Take the absolute value only after subtracting
the short prefix, and only on moduli in the support of the sieve. -/
open A79N09 (label)
open private Article169.A79N09.mass_eq Article169.A79N09.term
  Article169.A79N09.gap from A79N09
open private Article169.A79N19.prefix_eq Article169.A79N19.major from A79N19
open private Article169.A77N12.cn from A77N12

def length (N r : ℕ) := N/r + 1
def moduli (N r : ℕ) := (BG06.moduli N).filter fun d ↦ Λ₀ N r d ≠ 0
def delta (N r d x : ℕ) := F20.psiAP (x:ℝ) d (label N r) - (x:ℝ)/d.totient
def spanErr (N r a : ℕ) := ∑ d ∈ moduli N r, |delta N r d (N/r) - delta N r d a|
def rate (N r a : ℕ) := spanErr N r a * log (length N r) ^ 2 / length N r
def headBill (N : ℕ) := ∑ r ∈ inner N, R64A08.rowCost N r * rate N r 0
def tailBill (N : ℕ) := ∑ r ∈ main N, R64A08.rowCost N r * rate N r r

theorem moduli_le (hn : threshold ≤ N) (hr : r ∈ rows N) :
    moduli N r ⊆ Icc 1 ⌊(length N r:ℝ) ^ ((1:ℝ)/2 - 1/10^36)⌋₊ := by
  intro d hd
  rw [show (1:ℝ)/2-1/10^36 = rate79 + 1/10^36 by norm_num [rate79]]
  exact Article169.A79N19.support hn hr (by norm_num [rate79] : 0.49 ≤ rate79)
    (mem_filter.mp hd).1 (mem_filter.mp hd).2

private theorem grid_identity (N r x : ℕ) :
    A79N09.mass rate79 N r x - x * Article169.A79N19.mean N r =
      ∑ d ∈ moduli N r, Λ₀ N r d * delta N r d x := by
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  rw [A79N09.mass, show (∑ d ∈ moduli N r, Λ₀ N r d * delta N r d x) =
    ∑ d ∈ BG06.moduli N, Λ₀ N r d * delta N r d x from
      sum_filter_of_ne fun d _ h ↦ left_ne_zero_of_mul h]
  rw [Article169.A79N19.mean,wDensity,BG06.moduli,modulus,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
  unfold delta
  ring

theorem signed_sum (hn : threshold ≤ N) (hr : r ∈ rows N) (hx : x ≤ N/r) :
    A79N19.progressionSum N r x = ∑ d ∈ moduli N r, Λ₀ N r d * delta N r d x := by
  have he : (∑ d ∈ BG06.moduli N, Λ₀ N r d * F20.psiAP (x:ℝ) d (BG06.residue N r d)) =
      A79N09.mass rate79 N r x := by
    rw [← Article169.A79N19.prefix_eq hn hr hx,← Article169.A79N09.mass_eq rate79 hn hr x]
    refine sum_congr rfl fun q hq ↦ ?_
    have hq' := (Nat.mul_le_mul_left r ((mem_Icc.mp hq).2.trans hx)).trans (Nat.mul_div_le N r)
    rw [Article169.A79N09.term,Article169.A79N09.gap,ite_eq_left hq']
    rfl
  rw [A79N19.progressionSum,he,grid_identity]

private theorem upper_span (hn : threshold ≤ N) (hr : r ∈ rows N) {a : ℕ} (ha : a ≤ N) :
    drift N r a N ≤ spanErr N r (a/r) / log (Y N r) := by
  rw [A79N19.drift_eq hn hr ha le_rfl,signed_sum hn hr le_rfl,
    signed_sum hn hr (Nat.div_le_div_right ha),← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun d hd ↦ ?_) (Article169.A79N19.logpos hn hr).le
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds
    (D:=Article169.BQ06.radius rate79 N r) hn (by norm_num : (0:ℝ) < 0.1249)
    true (mem_filter.mp hd).1).1

private theorem lengths (hn : threshold ≤ N) (hr : r ∈ rows N) :
    U N r * log N ≤ log (length N r) ∧ (length N r:ℝ) ≤ 1.000001 * ((N:ℝ)/r) := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hp' : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hx : 0 < (N:ℝ)/r := by positivity
  have h1 := Nat.lt_floor_add_one ((N:ℝ)/r)
  rw [Nat.floor_div_eq_div] at h1
  have h2 := log_le_self hx.le
  rw [(Article169.A79N19.logs hn hr).2] at h2
  constructor
  · rw [← (Article169.A79N19.logs hn hr).2,length,Nat.cast_add,Nat.cast_one]
    exact log_le_log hx h1.le
  rw [length,Nat.cast_add,Nat.cast_one]
  have h3 := mul_le_mul_of_nonneg_right (Article169.BQ06.range_u hn hr).1 hl.le
  linarith only [K15.huge hn,h2,h3,show (↑(N/r:ℕ):ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le]

theorem log_length (hn : threshold ≤ N) (hr : r ∈ rows N) :
    log N / 2 ≤ log (length N r) := by
  have h := mul_le_mul_of_nonneg_right (Article169.BQ06.range_u hn hr).1
    (log_pos (Article169.BG06.large hn)).le
  linarith only [h,(lengths hn hr).1]

private theorem normalize (hn : threshold ≤ N) (hr : r ∈ rows N) {A : ℝ} (ha : 0 ≤ A) :
    A / log (Y N r) ≤ 3.0302 *
      (R64A08.rowCost N r * (A * log (length N r) ^ 2 / length N r)) * (H N / log N) := by
  have h0 := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hm : 0 < (length N r:ℝ) := by unfold length; positivity
  have hc : 0 < CN N := by linarith only [Article169.A77N12.cn N]
  have hp := P13.hpos (above hn)
  have hy := Article169.A79N19.logpos hn hr
  have hb : 1.000001 ≤ 3.0302 * CN N * (1-2/10^37) * U N r := by
    have hz : 3.0302 * CN N * (1-2/10^37) ≥ 2.000002 := by linarith only [Article169.A77N12.cn N]
    linarith only [mul_le_mul_of_nonneg_right hz hu.le,(Article169.BQ06.range_u hn hr).1]
  have hM : (length N r:ℝ) * r ≤ 3.0302 * CN N * (1-2/10^37) * U N r * N := by
    have h := mul_le_mul_of_nonneg_right (lengths hn hr).2 hrp.le
    rw [mul_assoc,div_mul_cancel₀ _ hrp.ne'] at h
    exact h.trans (mul_le_mul_of_nonneg_right hb h0.le)
  rw [div_le_iff₀ hy,Article169.R64A08.cost_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Article169.A79N19.logbounds hn hr).1
    (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hu.le hl.le) (lengths hn hr).1 2) ha) hm.le)
      (by positivity : 0 ≤ 1 / ((r:ℝ) * U N r ^ 2))) (by norm_num : (0:ℝ) ≤ 3.0302))
    (by positivity : 0 ≤ H N / log N)) (by positivity : 0 ≤ (1-2/10^37) * U N r * log N))
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hM ha]

theorem local_rate (hn : threshold ≤ N) (hr : r ∈ rows N) {a : ℕ} (ha : a ≤ N) :
    drift N r a N ≤ 3.0302 * (R64A08.rowCost N r * rate N r (a/r)) * (H N / log N) :=
  (upper_span hn hr ha).trans (normalize hn hr (sum_nonneg fun _ _ ↦ abs_nonneg _))

theorem net_head (hn : threshold ≤ N) (he : Even N) :
    net79 N + 3.169199999999999 * (H N / log N) ≤ 3.0302 * headBill N * (H N / log N) := by
  refine (inside hn he).trans ?_
  rw [headBill,mul_sum,sum_mul]
  refine sum_le_sum fun r hr ↦ ?_
  simpa only [Nat.zero_div] using local_rate hn
    (Article169.A76N09.sub (mem_filter.mp hr).1) (Nat.zero_le N)

theorem net_tail (hn : threshold ≤ N) :
    net79 N + 26.159329 * (H N / log N) ≤ 3.0302 * tailBill N * (H N / log N) := by
  refine (A79N19.net_residual hn).trans ?_
  rw [tailBill,mul_sum,sum_mul,A79N19.residual]
  refine sum_le_sum fun r hr ↦ ?_
  have hr' := Article169.A76N09.sub hr
  have h0 := (row_prime hr').pos
  have heq : r^2/r = r := by rw [sq,Nat.mul_div_cancel _ h0]
  simpa only [heq] using local_rate hn hr' (mem_filter.mp hr').2.le

#print axioms net_head
#print axioms net_tail

/-- The two savings can be used in either order. The second test is
an interval sum even if both endpoint discrepancies are individually large. -/
def saving (N : ℕ) := max (3.169199999999999 - 3.0302 * headBill N)
  (26.159329 - 3.0302 * tailBill N)

theorem net_saving (hn : threshold ≤ N) (he : Even N) :
    net79 N + saving N * (H N / log N) ≤ 0 := by
  rw [saving,max_mul_of_nonneg _ _ (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)),add_max]
  exact max_le (by linarith only [net_head hn he]) (by linarith only [net_tail hn])

theorem off_gain (hn : threshold ≤ N) (he : Even N) :
    A78N09.credit N + saving N * (H N / log N) ≤ Window79.offGain N :=
  le_trans (by linarith only [net_saving hn he] :
    _ ≤ A78N09.credit N - net79 N) (le_max_left _ _)

/-- Compare the higher-level bound with a retuned sieve. Only the latter
pays the fixed price for the geometric grid and level 0.4999. -/
theorem window (hn : threshold ≤ N) (he : Even N) :
    (0.19299907120711394 - 6.060401 * A79N09.normal N) * H N +
      6.18768587804092732 * (H N / log N) - Window78.cost N +
      Window78.credit N + Window79.extra N + Window79.pairGain N + A78N09.credit N +
      max (saving N * (H N / log N))
        (-(0.001172591315 + 0.995201 * A79N09.shared N) * H N) < (D b170 N:ℝ) := by
  have hh := P13.hpos (above hn)
  have h0 := mul_nonneg (A79N09.normal_nn N) hh.le
  rw [add_max]
  apply max_lt
  · linarith only [hh,h0,Window79.effective hn he,A79N09.normal_total hn he,off_gain hn he]
  · linarith only [hh,h0,Window79.combined hn he,A79N09.normal_total hn he,A79N09.off_shared hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    (0.19182647989248324 - 7.055602 * A79N09.joint N) * H N +
      6.18768587804092732 * (H N / log N) - Window78.cost N +
      Window78.credit N + Window79.extra N + Window79.pairGain N + A78N09.credit N <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have h1 : A79N09.normal N ≤ A79N09.joint N := le_max_left _ _
  have h2 : A79N09.shared N ≤ A79N09.joint N := le_max_right _ _
  linarith only [Window79.combined hn he,A79N09.normal_total hn he,A79N09.off_shared hn he,
    hp,mul_le_mul_of_nonneg_right h1 hp.le,mul_le_mul_of_nonneg_right h2 hp.le,
    mul_nonneg (A79N09.normal_nn N) hp.le]

#print axioms net_saving
#print axioms off_gain
#print axioms window
#print axioms joint

/- Maximal distribution bounds at a common scale. The index N is the
large input, whereas X can be as small as sqrt N. -/
def exponent : ℝ := 1/2 - 1/10^36

private theorem log_guard {X : ℕ} (hn : threshold ≤ N) (hB : 0 < B)
    (hb : B * log (log N) ≤ log N / (2 * 10^36))
    (hx : log N / 2 ≤ log X) (hx' : log X ≤ log N) :
    B * log (log X) ≤ log X / 10^36 := by
  have hp : 0 < log X := by linarith only [hx,K15.huge hn]
  have h1 := mul_le_mul_of_nonneg_left (log_le_log hp hx') hB.le
  linarith only [hx,h1,hb]

theorem admissible {X : ℕ} (hn : threshold ≤ N) (hB : 0 < B)
    (hb : B * log (log N) ≤ log N / (2 * 10^36))
    (hx : log N / 2 ≤ log X) (hx' : log X ≤ log N) :
    ⌊(X:ℝ)^exponent⌋₊ ≤ ⌊√(X:ℝ) / (log X)^B⌋₊ := by
  have hp : 0 < log X := by linarith only [hx,K15.huge hn]
  have h0 : 0 < (X:ℝ) := lt_of_lt_of_le hp (log_le_self (Nat.cast_nonneg _))
  apply Nat.floor_mono
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_rpow h0,
    log_div (by positivity) (by positivity),log_sqrt h0.le,log_rpow hp,exponent]
  linarith only [log_guard hn hB hb hx hx']

theorem guard_of_cutoff (hn : threshold ≤ N) (hB : 0 < B) (h : (20000*B)^2 ≤ log N) :
    B * log (log N) ≤ log N / (2 * 10^36) := by
  have hp := log_pos (Article169.BG06.large hn)
  have hu : 0 ≤ √(log N) := sqrt_nonneg _
  have hs : 10^120 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [K15.huge hn])
  have ht : 10^60 ≤ √(√(log N)) := le_sqrt_of_sq_le (by linarith only [hs])
  have h1 := (le_sqrt (by positivity : 0 ≤ 20000*B) hp.le).mpr h
  have h2 := log_le_self (sqrt_nonneg (√(log N)))
  rw [log_sqrt hu,log_sqrt hp.le] at h2
  have h3 : 10^60 * √(√(log N)) ≤ √(log N) := by
    have h := mul_le_mul_of_nonneg_right ht (sqrt_nonneg (√(log N)))
    rw [← sq, sq_sqrt hu] at h
    exact h
  have h4 : 10^59 * log (log N) ≤ √(log N) := by linarith only [h2,h3,hu]
  linarith only [mul_le_mul_of_nonneg_left h4 hB.le,mul_le_mul_of_nonneg_right h1 hu,
    sq_sqrt hp.le,hp]

private theorem length_top (hn : threshold ≤ N) (hr : r ∈ rows N) :
    log (length N r) ≤ log N := by
  have hm : 0 < (length N r:ℝ) := by unfold length; positivity
  refine log_le_log hm ((lengths hn hr).2.trans ?_)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast (row_prime hr).two_le
  rw [← mul_div_assoc,div_le_iff₀ (by linarith only [hr2])]
  linarith only [mul_le_mul_of_nonneg_left hr2 hp.le,hp]

private theorem interval_moduli (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hB : 0 < B) (hb : B * log (log N) ≤ log N / (2 * 10^36)) :
    moduli N r ⊆ Icc 1 ⌊√(length N r:ℝ) / log (length N r)^B⌋₊ :=
  (moduli_le hn hr).trans (Icc_subset_Icc le_rfl
    (admissible hn hB hb (log_length hn hr) (length_top hn hr)))

#print axioms guard_of_cutoff
#print axioms admissible

/-- A common finite maximal progression error.  Only one integer residue is
used throughout the sum, even on the switched side. -/
def domain (N : ℕ) : Finset ℕ :=
  (Icc (1:ℕ) N).filter fun X : ℕ ↦ log N / 2 ≤ log X
def tests (X a : ℕ) :=
  (Icc 1 ⌊(X:ℝ) ^ exponent⌋₊).filter fun q ↦ q.Coprime a
def discrepancy (X m a : ℕ) := ∑ d ∈ tests X a, Prefix54.err a m d
def samples (N : ℕ) :=
  (domain N).sigma fun X ↦ (range (X+1)) ×ˢ (insert N (A79N09.choices N))
def peak (N : ℕ) :=
  ((insert (⟨N,(0,N)⟩ : Σ _ : ℕ, ℕ × ℕ) (samples N)).sup' (insert_nonempty _ _)
    fun p ↦ discrepancy p.1 p.2.1 p.2.2 * log p.1 ^ 3 / p.1)

variable {X a : ℕ}
private theorem peak_le {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ X ∈ domain N, ∀ m ≤ X, ∀ a ∈ insert N (A79N09.choices N),
      discrepancy X m a * log X ^ 3 / X ≤ C) : peak N ≤ C := by
  refine sup'_le _ _ fun p hp ↦ ?_
  rcases mem_insert.mp hp with rfl|hp
  · simpa [discrepancy,Prefix54.err,F20.psiAP] using hc
  obtain ⟨hx,hma⟩ := mem_sigma.mp hp
  exact h _ hx _ (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hma).1))
    _ (mem_product.mp hma).2

theorem peak_nn (N : ℕ) : 0 ≤ peak N := by
  have h := le_sup'
    (s:=insert (⟨N,(0,N)⟩ : Σ _ : ℕ, ℕ × ℕ) (samples N))
    (fun p : Σ _ : ℕ, ℕ × ℕ ↦ discrepancy p.1 p.2.1 p.2.2 * log p.1 ^ 3 / p.1) (mem_insert_self _ _)
  refine le_trans ?_ h
  simp [discrepancy,Prefix54.err,F20.psiAP]

theorem test_le (hx : X ∈ domain N) (hm : m ≤ X)
    (ha : a ∈ insert N (A79N09.choices N)) :
    discrepancy X m a * log X ^ 3 / X ≤ peak N := by
  let p : Σ _ : ℕ, ℕ × ℕ := ⟨X,(m,a)⟩
  have hp : p ∈ insert (⟨N,(0,N)⟩ : Σ _ : ℕ, ℕ × ℕ) (samples N) :=
    mem_insert_of_mem (mem_sigma.mpr ⟨hx,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm),ha⟩⟩)
  exact le_sup' (fun p : Σ _ : ℕ, ℕ × ℕ ↦
    discrepancy p.1 p.2.1 p.2.2 * log p.1 ^ 3 / p.1) hp

private theorem in_domain (hn : threshold ≤ N) (hl : log N / 2 ≤ log X) (hu : log X ≤ log N) :
    X ∈ domain N := by
  have h0 : 0 < (X:ℝ) := by linarith only [K15.huge hn,hl,log_le_self (Nat.cast_nonneg X)]
  have hx : X ≤ N := Nat.cast_le.mp
    ((log_le_log_iff h0 (zero_lt_one.trans (Article169.BG06.large hn))).mp hu)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.cast_pos.mp h0,hx⟩,hl⟩

private theorem at_N (hn : threshold ≤ N) : N ∈ domain N :=
  in_domain hn (by linarith only [log_natCast_nonneg N]) le_rfl

private theorem at_length (hn : threshold ≤ N) (hr : r ∈ rows N) : length N r ∈ domain N :=
  in_domain hn (log_length hn hr) (length_top hn hr)

private theorem shared_le (hx : 1 ≤ X) (m a : ℕ) :
    A79N09.ap X m a ≤ discrepancy X m a := by
  apply sum_le_sum_of_subset_of_nonneg
  · apply filter_subset_filter
    exact Icc_subset_Icc le_rfl (Nat.floor_mono (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hx : (1:ℝ) ≤ X) (by norm_num [exponent] : (0.4999:ℝ) ≤ exponent)))
  · exact fun _ _ _ ↦ abs_nonneg _

private theorem normal_rate (_hn : threshold ≤ N) (hx : X ∈ domain N) (hm : m ≤ X)
    (ha : a ∈ insert N (A79N09.choices N)) :
    (A79N09.ap X m a * log X / X) * log X ^ 2 ≤ peak N := by
  have h := shared_le (mem_Icc.mp (mem_filter.mp hx).1).1 m a
  have hl : 0 ≤ log X := log_natCast_nonneg _
  rw [div_mul_eq_mul_div,mul_assoc,← pow_succ']
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (Nat.cast_nonneg X)).trans (test_le hx hm ha)

theorem normal_peak (hn : threshold ≤ N) :
    A79N09.normal N ≤ peak N / log N ^ 2 := by
  have hl := log_pos (Article169.BG06.large hn)
  refine sup'_le _ _ fun k _ ↦ (le_div_iff₀ (by positivity)).mpr ?_
  exact normal_rate hn (at_N hn)
    ((min_le_left _ _).trans (Nat.sub_le N 2)) (mem_insert_self _ _)

theorem joint_peak (hn : threshold ≤ N) :
    A79N09.joint N ≤ 4 * peak N / log N ^ 2 := by
  have hl := log_pos (Article169.BG06.large hn)
  have h0 := peak_nn N
  refine max_le ((normal_peak hn).trans
    (div_le_div_of_nonneg_right (by linarith only [h0]) (sq_nonneg _))) ?_
  refine A79N09.gridMax_le fun k hk a ha ↦ ?_
  obtain ⟨hl',hu'⟩ := A79N09.node_bounds hn hk
  have hx := in_domain hn hl' (by linarith only [hu',hl])
  have h := normal_rate hn hx le_rfl (mem_insert_of_mem ha)
  have hp : 0 ≤ A79N09.endRate (A79N09.node N k) a :=
    div_nonneg (mul_nonneg (A79N09.ap_nn _ _ _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl' 2) hp
  unfold A79N09.endRate at ht ⊢
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht,h]

private theorem reduced (hn : threshold ≤ N) (hr : r ∈ rows N) :
    moduli N r ⊆ tests (length N r) (label N r) := by
  intro d hd
  have hdiv : d ∣ A79N09.base N := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  exact mem_filter.mpr ⟨moduli_le hn hr hd,
    (Nat.Coprime.of_dvd_right hdiv (A79N09.label_coprime N r)).symm⟩

private theorem short_test (hn : threshold ≤ N) (hr : r ∈ rows N) (hm : m ≤ length N r) :
    (∑ d ∈ moduli N r, |delta N r d m|) * log (length N r)^3 / length N r ≤ peak N := by
  have hs : (∑ d ∈ moduli N r, |delta N r d m|) ≤
      discrepancy (length N r) m (label N r) :=
    sum_le_sum_of_subset_of_nonneg (reduced hn hr) fun _ _ _ ↦ abs_nonneg _
  have hp := log_natCast_nonneg (length N r)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
    (Nat.cast_nonneg _)).trans (test_le (at_length hn hr) hm
      (mem_insert_of_mem (A79N09.label_mem hn hr)))

theorem rate_peak (hn : threshold ≤ N) (hr : r ∈ rows N) :
    rate N r r ≤ 4 * peak N / log N := by
  have hl := log_pos (Article169.BG06.large hn)
  have hx := log_length hn hr
  have hx' := log_natCast_nonneg (length N r)
  have hs : r ≤ N/r := (Nat.le_div_iff_mul_le (row_prime hr).pos).mpr
    (by simpa [sq] using (mem_filter.mp hr).2.le)
  have h1 := short_test hn hr (m:=r) (hs.trans (Nat.le_succ _))
  have h2 := short_test hn hr (m:=N/r) (Nat.le_succ _)
  have hc := sum_le_sum (s:=moduli N r) fun d _ ↦ abs_sub (delta N r d (N/r)) (delta N r d r)
  rw [sum_add_distrib] at hc
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ log (length N r)^3))
    (Nat.cast_nonneg (α:=ℝ) (length N r))
  rw [add_mul,add_div] at h
  have h3 := h.trans (add_le_add h2 h1)
  have h0 : 0 ≤ rate N r r := div_nonneg (mul_nonneg
    (sum_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left hx h0
  rw [le_div_iff₀ hl]
  unfold rate spanErr at h4 ⊢
  simp only [div_eq_mul_inv] at h3 h4 ⊢
  linarith only [h3,h4]

theorem net_peak (hn : threshold ≤ N) :
    net79 N + 26.159329 * (H N / log N) ≤
      7.96 * (peak N / log N) * (H N / log N) := by
  have hp := (P13.hpos (above hn)).le
  have hl := (log_pos (Article169.BG06.large hn)).le
  have hk := peak_nn N
  have h := sum_le_sum (s:=main N) fun r hr ↦ mul_le_mul_of_nonneg_left
    (rate_peak hn (Article169.A76N09.sub hr)) (by unfold R64A08.rowCost; positivity :
      0 ≤ R64A08.rowCost N r)
  rw [← sum_mul] at h
  have hh : tailBill N ≤ 0.656679801085671162197423 * (4 * peak N / log N) :=
    h.trans (mul_le_mul_of_nonneg_right (B76N09.one_interval hn) (by positivity))
  refine (net_tail hn).trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg hp hl))
  have hh' := div_nonneg hk hl
  rw [mul_div_assoc] at hh
  linarith only [hh,hh']

#print axioms joint_peak
#print axioms net_peak

open Charge55 Abel54

/-- Direct Abel transfer from the common third-log norm. This avoids
the fixed mesh loss when the maximal error is small. -/
theorem total_peak (hn : threshold ≤ N) :
    totalErr N ≤ 3.0302 * peak N * (H N / log N) + 2 * (H N / 10^150) := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have he := peak_nn N
  have hh (m : ℕ) (hm : m ∈ cuts N) :
      Side75A12.discrepancy N m ≤ peak N * N / log N ^ 3 := by
    have h := test_le (at_N hn) ((cut_bounds hm).2.trans (Nat.sub_le N 2)) (mem_insert_self _ _)
    refine (shared_le (Nat.one_le_of_lt (above hn)) m N).trans ?_
    exact (le_div_iff₀ (by positivity)).mpr ((div_le_iff₀ hp).mp h)
  have h := sum_le_sum (s:=cuts N) fun m hm ↦ mul_le_mul_of_nonneg_left (hh m hm) (pos hm)
  rw [← sum_mul] at h
  refine (Side75A12.transfer hn).trans (add_le_add
    (h.trans ((mul_le_mul_of_nonneg_right (small_mass N) (by positivity)).trans ?_)) le_rfl)
  rw [H]
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left (Article169.A77N12.cn N) he]

theorem peak_gain (hn : threshold ≤ N) :
    A78N09.credit N + (26.159329 - 7.96 * (peak N / log N)) * (H N / log N) ≤
      Window79.offGain N :=
  le_trans (by linarith only [net_peak hn] : _ ≤ A78N09.credit N - net79 N) (le_max_left _ _)

/-- No analytic hypothesis. Only the coefficient of H/log N pays for
the entire maximal distribution term, including the off-diagonal. -/
theorem effective_peak (hn : threshold ≤ N) (he : Even N) :
    0.196839071207113989 * H N +
      (32.34701487804092732 - 12.120801 * peak N - 7.96 * (peak N / log N)) * (H N / log N)
      - Window78.cost N + Window78.credit N + Window79.extra N + Window79.pairGain N +
        A78N09.credit N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [Window79.effective hn he,peak_gain hn,total_peak hn,hp,
    mul_nonneg (peak_nn N) (div_nonneg hp.le (log_natCast_nonneg N))]

theorem effective_scaled (hn : threshold ≤ N) (he : Even N) :
    0.19299907120711394 * H N +
      (32.34701487804092732 - 14.020401 * (peak N / log N)) * (H N / log N)
      - Window78.cost N + Window78.credit N + Window79.extra N + Window79.pairGain N +
        A78N09.credit N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hu : A79N09.normal N * H N ≤ (peak N / log N) * (H N / log N) := by
    refine (mul_le_mul_of_nonneg_right (normal_peak hn) hp.le).trans_eq ?_
    ring
  linarith only [Window79.effective hn he,peak_gain hn,A79N09.normal_total hn he,hp,hu,
    mul_nonneg (A79N09.normal_nn N) hp.le]

theorem bad_sample (hn : threshold ≤ N) (h : 0 ≤ net79 N) :
    ∃ X ∈ domain N, ∃ m ≤ X, ∃ a ∈ insert N (A79N09.choices N),
      3.286 * log N * X < discrepancy X m a * log X ^ 3 := by
  by_contra! h'
  have hp := P13.hpos (above hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hc : peak N ≤ 3.286 * log N := by
    refine peak_le (by positivity) fun X hx m hm a ha ↦ ?_
    have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hx).1).1
    exact (div_le_iff₀ hx').mpr (h' X hx m hm a ha)
  have hs := (div_le_iff₀ hl).mpr hc
  linarith only [mul_le_mul_of_nonneg_right hs (div_pos hp hl).le,h,net_peak hn,div_pos hp hl]

#print axioms effective_peak
#print axioms effective_scaled
#print axioms bad_sample

/- Use the upstream maximal theorem at two exponents. For the fifth
power the leading coefficient of H/log N survives in the count. The
constants for A = 5 need not be the constants for A = 2. -/
def BV5 (B K : ℝ) : Prop :=
  ∀ X : ℕ, (2:ℝ) ≤ X → ∀ b : ℕ → ℕ, (∀ d, (b d).Coprime d) →
    ∀ m : ℕ, m ≤ X →
      (∑ d ∈ Icc 1 ⌊√(X:ℝ) / (log X)^B⌋₊, Prefix54.err (b d) m d) ≤ K*X/log X^5

theorem constants : ∃ B K, 0 < B ∧ 0 ≤ K ∧ BV5 B K := by
  obtain ⟨B,hB,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 5 (by norm_num)
  refine ⟨B,max K 0,hB,le_max_right _ _,?_⟩
  intro X hX b hb m hm
  have hh := h X hX b hb (fun _ ↦ (m:ℝ))
    (fun _ ↦ ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hm⟩)
  have ht : (∑ d ∈ Icc 1 ⌊√(X:ℝ) / (log X)^B⌋₊, Prefix54.err (b d) m d) ≤ K*X/log X^5 := by
    have hx : (∑ d ∈ Icc 1 ⌊√(X:ℝ) / (log X)^B⌋₊,
        |LeanLab.HeathBrown1985.psi (m:ℝ) d (b d) - (m:ℝ) / d.totient|) ≤ K*X/log X^5 := by
      simpa using hh
    exact hx
  exact ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Nat.cast_nonneg X)) (pow_nonneg (log_natCast_nonneg X) _))

private theorem local_bv (hn : threshold ≤ N) (hB : 0 < B)
    (hb : B * log (log N) ≤ log N / (2 * 10^36)) (hx : X ∈ domain N) (m a : ℕ) :
    ∃ b : ℕ → ℕ, (∀ d, (b d).Coprime d) ∧
      discrepancy X m a ≤ ∑ d ∈ Icc 1 ⌊√(X:ℝ) / (log X)^B⌋₊, Prefix54.err (b d) m d := by
  let b := fun d : ℕ ↦ if d.Coprime a then a else 1
  have hd := mem_Icc.mp (mem_filter.mp hx).1
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr hd.1
  have hh := admissible hn hB hb (mem_filter.mp hx).2 (log_le_log hX (Nat.cast_le.mpr hd.2))
  refine ⟨b,?_,?_⟩
  · intro d
    unfold b
    split
    · next h => exact h.symm
    · exact Nat.coprime_one_left _
  · have hs : tests X a ⊆ Icc 1 ⌊√(X:ℝ) / (log X)^B⌋₊ :=
      (filter_subset _ _).trans (Icc_subset_Icc le_rfl hh)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (f:=fun d ↦ Prefix54.err (b d) m d)
      hs (fun _ _ _ ↦ abs_nonneg _))
    refine sum_congr rfl fun d hd ↦ ?_
    rw [show b d = a from ite_eq_left (mem_filter.mp hd).2]

theorem peak_bv2 (hn : threshold ≤ N) (hB : 0 < B) (hK : 0 ≤ K)
    (h : Level79.BV2 B K) (hb : B * log (log N) ≤ log N / (2 * 10^36)) :
    peak N ≤ K * log N := by
  have hl := log_pos (Article169.BG06.large hn)
  refine peak_le (by positivity) fun X hx m hm a _ ↦ ?_
  obtain ⟨b,ha,hd⟩ := local_bv hn hB hb hx m a
  have h1 := (mem_filter.mp hx).2
  have hp : 0 < log X := by linarith only [hl,h1]
  have hx2 : (2:ℝ) ≤ X := by linarith only [K15.huge hn,h1,log_le_self (Nat.cast_nonneg X)]
  have h0 : 0 < (X:ℝ) := by linarith only [hx2]
  have h2 : log X ≤ log N := log_le_log h0 (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hx).1).2)
  have hh := h X hx2 b ha (fun _ ↦ (m:ℝ)) (fun _ ↦ ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hm⟩)
  have he : discrepancy X m a ≤ K * X / log X ^ 2 := hd.trans hh
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) h0.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 hK)
  field_simp

theorem peak_bv5 (hn : threshold ≤ N) (hB : 0 < B) (hK : 0 ≤ K) (h : BV5 B K)
    (hb : B * log (log N) ≤ log N / (2 * 10^36)) :
    peak N ≤ 4 * K / log N ^ 2 := by
  have hl := log_pos (Article169.BG06.large hn)
  refine peak_le (by positivity) fun X hx m hm a _ ↦ ?_
  obtain ⟨b,ha,hd⟩ := local_bv hn hB hb hx m a
  have h1 := (mem_filter.mp hx).2
  have hp : 0 < log X := by linarith only [hl,h1]
  have hx2 : (2:ℝ) ≤ X := by linarith only [K15.huge hn,h1,log_le_self (Nat.cast_nonneg X)]
  have h0 : 0 < (X:ℝ) := by linarith only [hx2]
  have he := hd.trans (h X hx2 b ha m hm)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) h0.le).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hK]

/-- Use exactly the numerical cutoff function in Level79, with witnesses
at the fifth power. No witness size is postulated. -/
theorem at_cutoff (hn : threshold ≤ N) (hB : 0 < B) (hK : 0 ≤ K) (h : BV5 B K)
    (hc : Level79.cutoff B K ≤ log N) : peak N ≤ 1 / (9 * log N) := by
  obtain ⟨hb,hk⟩ := max_le_iff.mp hc
  have hl := log_pos (Article169.BG06.large hn)
  refine (peak_bv5 hn hB hK h (guard_of_cutoff hn hB hb)).trans ?_
  field_simp
  linarith only [hk]

private theorem tiny_peak (hn : threshold ≤ N) (hm : peak N ≤ 1 / (9 * log N)) :
    peak N ≤ 1/10^40 ∧ peak N / log N ≤ 1/10^40 := by
  have hl := log_pos (Article169.BG06.large hn)
  have h : peak N ≤ 1/10^40 := hm.trans (one_div_le_one_div_of_le
    (by norm_num) (by linarith only [K15.huge hn]))
  refine ⟨h,(div_le_iff₀ hl).mpr ?_⟩
  linarith only [h,K15.huge hn]

theorem certified : ∃ B K, 0 < B ∧ 0 ≤ K ∧ BV5 B K ∧
    ∀ N : ℕ, threshold ≤ N → Level79.cutoff B K ≤ log N →
      net79 N + 26.159328999999999 * (H N / log N) ≤ 0 ∧
      A79N09.joint N ≤ 1 / (2 * log N ^ 3) ∧
      (Even N → 0.196839071207113989 * H N +
        32.34701487804092731 * (H N / log N) - Window78.cost N + Window78.credit N +
        Window79.extra N + Window79.pairGain N + A78N09.credit N < (D b170 N:ℝ)) := by
  obtain ⟨B,K,hB,hK,h⟩ := constants
  refine ⟨B,K,hB,hK,h,?_⟩
  intro N hn hc
  have hb := at_cutoff hn hB hK h hc
  obtain ⟨h1,h2⟩ := tiny_peak hn hb
  have hl := log_pos (Article169.BG06.large hn)
  have hp := div_pos (P13.hpos (above hn)) hl
  refine ⟨?_,?_,?_⟩
  · linarith only [net_peak hn,mul_le_mul_of_nonneg_right h2 hp.le,hp]
  · refine (joint_peak hn).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)).trans ?_)
    field_simp
    norm_num
  · intro he
    linarith only [effective_peak hn he,mul_le_mul_of_nonneg_right h1 hp.le,
      mul_le_mul_of_nonneg_right h2 hp.le,hp]

#print axioms constants
#print axioms peak_bv2
#print axioms peak_bv5
#print axioms certified

/- Concentration: switching is rowwise, so large aggregate errors on
two disjoint sets of rows do not force a loss.  Only the intersection
of the two exceptional sets enters, with no charge on the top band. -/
open private Article169.A79N09.price4 from A79N09

def doubleBad (N : ℕ) (c : ℝ) :=
  (inner N).filter fun r ↦ c < rate N r 0 ∧ c < rate N r r

def badMass (N : ℕ) (c : ℝ) :=
  ∑ r ∈ doubleBad N c, (1 - 1.9999999 * proportion N 0 (r^2)) * (1 / (r:ℝ))

private theorem tail_choice (hn : threshold ≤ N) (_hr : r ∈ main N) :
    pick N r (best79 N r) ≤ drift N r (r^2) N := by
  have hp := Article169.A78N09.unit_nn hn r
  have hh : 0 ≤ proportion N 0 (r^2) := by rw [proportion,Nat.cast_zero,sub_zero]; positivity
  refine (min_le_right _ _).trans ?_
  refine (sub_le_self _ (mul_nonneg hh
    (mul_nonneg (by norm_num [factor79] : 0 ≤ factor79) hp))).trans ?_
  exact min_le_left _ _

private theorem on_good (hn : threshold ≤ N) (hr : r ∈ main N)
    {c : ℝ} (h : ¬ (c < rate N r 0 ∧ c < rate N r r)) :
    pick N r (best79 N r) ≤ 3.0302 * (R64A08.rowCost N r * c) * (H N / log N) := by
  have hp := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  have hr' := Article169.A76N09.sub hr
  have hk : 0 ≤ R64A08.rowCost N r := by unfold R64A08.rowCost; positivity
  have step {a : ℕ} (ha : a ≤ N) (hc : rate N r (a/r) ≤ c) :
      drift N r a N ≤ 3.0302 * (R64A08.rowCost N r * c) * (H N / log N) :=
    (local_rate hn hr' ha).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc hk) (by norm_num)) hp)
  by_cases h0 : c < rate N r 0
  · have h1 : rate N r r ≤ c := le_of_not_gt fun ht ↦ h ⟨h0,ht⟩
    exact (tail_choice hn hr).trans (step (mem_filter.mp hr').2.le
      (by rw [sq,Nat.mul_div_cancel _ (row_prime hr').pos]; exact h1))
  exact (pick_prefix hn hr).trans (step (Nat.zero_le N)
    (by rw [Nat.zero_div]; exact le_of_not_gt h0))

private theorem on_bad (hn : threshold ≤ N) (hr : r ∈ inner N) :
    pick N r (best79 N r) ≤
      32.000001 * ((1 - 1.9999999 * proportion N 0 (r^2)) * (1 / (r:ℝ))) * H N := by
  have hm := (mem_filter.mp hr).1
  have hv := Article169.A78N09.unit_nn hn r
  have hp := P13.hpos (above hn)
  have h0 := zero_lt_one.trans (Article169.BG06.large hn)
  have hs : 0 ≤ proportion N 0 (r^2) := by rw [proportion,Nat.cast_zero,sub_zero]; positivity
  have hs' : 0 ≤ 1 - 2 * proportion N 0 (r^2) := by
    rw [sub_nonneg,proportion,Nat.cast_zero,sub_zero,← mul_div_assoc,div_le_iff₀ h0,one_mul]
    exact_mod_cast (Nat.mul_le_mul_left 2 (mem_filter.mp hr).2).trans (Nat.mul_div_le N 2)
  have h := mul_le_mul_of_nonneg_left (Article169.A79N09.price4 hn (Article169.A76N09.sub hm))
    (mul_nonneg (by linarith only [hs,hs'] : 0 ≤ 1 - 1.9999999 * proportion N 0 (r^2)) hp.le)
  have hx := selberg hn hm
  unfold A78N09.eta factor79 at hx
  unfold unitCost at hx hv
  linarith only [h,hx,hv,mul_nonneg hs hv]

/-- The potentially large errors are paid only on primes where BOTH
tests fail. The coefficient is decreasing across the remaining rows. -/
theorem net_sparse (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : 0 ≤ c) :
    net79 N + (3.169199999999999 - 1.99 * c) * (H N / log N) ≤
      32.000001 * badMass N c * H N := by
  have hp := P13.hpos (above hn)
  have h0 := div_nonneg hp.le (log_natCast_nonneg N)
  have loc (r : ℕ) (hr : r ∈ inner N) :
      pick N r (best79 N r) ≤ 3.0302 * (R64A08.rowCost N r * c) * (H N / log N) +
        (if c < rate N r 0 ∧ c < rate N r r then
          32.000001 * ((1 - 1.9999999 * proportion N 0 (r^2)) * (1 / (r:ℝ))) * H N else 0) := by
    split
    · exact (on_bad hn hr).trans (le_add_of_nonneg_left (by unfold R64A08.rowCost; positivity))
    · next h => rw [add_zero]; exact on_good hn (mem_filter.mp hr).1 h
  have h := (inside_pick hn he).trans (sum_le_sum loc)
  rw [sum_add_distrib,← sum_filter,← sum_mul,← mul_sum,← sum_mul,← sum_mul,← mul_sum] at h
  have hs : (∑ r ∈ inner N, R64A08.rowCost N r) ≤ 0.656679801085671162197423 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ ↦ by
      unfold R64A08.rowCost; positivity)).trans (B76N09.one_interval hn)
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hc) h0
  unfold badMass doubleBad
  linarith only [h,ht,mul_nonneg hc h0]

theorem sparse_gain (hn : threshold ≤ N) (he : Even N) :
    A78N09.credit N + 1.179199999999999 * (H N / log N) -
      32.000001 * badMass N 1 * H N ≤ Window79.offGain N := by
  refine le_trans ?_ (show A78N09.credit N - net79 N ≤ Window79.offGain N from le_max_left _ _)
  linarith only [net_sparse hn he (show (0:ℝ) ≤ 1 by norm_num)]

/-- If the new optimized bill has the wrong sign, a positive number of
prime rows below sqrt(N/2) must simultaneously fail both tests. -/
theorem many_bad (hn : threshold ≤ N) (he : Even N) (h : 0 ≤ net79 N) :
    0.03684 / log N < badMass N 1 ∧
    0.03684 * (N:ℝ)^(0.411764:ℝ) / log N < ((doubleBad N 1).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hs : 0.03684 / log N < badMass N 1 := by
    by_contra! hh
    have h1 := mul_le_mul_of_nonneg_right hh hp.le
    rw [div_mul_eq_mul_div, mul_div_assoc] at h1
    linarith only [h,h1,net_sparse hn he (show (0:ℝ) ≤ 1 by norm_num),div_pos hp hl]
  have h0 := zero_lt_one.trans (Article169.BG06.large hn)
  have hw := rpow_pos_of_pos h0 (0.411764:ℝ)
  refine ⟨hs,?_⟩
  rw [← div_mul_eq_mul_div]
  refine (mul_lt_mul_of_pos_right hs hw).trans_le ?_
  unfold badMass
  rw [sum_mul]
  refine le_trans ?_ (le_of_eq (show (∑ _r ∈ doubleBad N 1, (1:ℝ)) =
    ((doubleBad N 1).card:ℝ) by simp))
  refine sum_le_sum fun r hr ↦ ?_
  have hm := (mem_filter.mp (mem_filter.mp hr).1).1
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime (Article169.A76N09.sub hm)).pos
  have he' : 0.411764 < log r / log N :=
    lt_trans (by norm_num [b170]) (Side75A09.window hn hm).2.1
  have ht : (N:ℝ) ^ (0.411764:ℝ) < r := by
    rw [← log_lt_log_iff hw hrp,log_rpow h0]
    exact (lt_div_iff₀ hl).mp he'
  have hx : 0 ≤ proportion N 0 (r^2) := by rw [proportion,Nat.cast_zero,sub_zero]; positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (by positivity : 0 ≤ 1/(r:ℝ)) (by linarith only [hx] :
      1 - 1.9999999 * proportion N 0 (r^2) ≤ 1)) hw.le) ?_
  rw [one_div,inv_mul_le_iff₀ hrp,mul_one]
  exact ht.le

#print axioms inside_pick
#print axioms net_sparse
#print axioms sparse_gain
#print axioms many_bad

/- Direct comparison of net79 with the R79 grid. Keep only the signed
difference above X^0.4999 in each inner row. This is evaluated at the
same endpoint and residue as the R79 test; no new endpoints are used. -/
open A79N09 (endpoint)
local notation "μ₀" => Article169.A79N19.mean

def fringe (N r : ℕ) :=
  (moduli N r).filter fun d ↦ Wider51.capN (endpoint N r) < d

def excess (N r : ℕ) :=
  max 0 (∑ d ∈ fringe N r, Λ₀ N r d * delta N r d (endpoint N r))

def premium (N r : ℕ) :=
  min 8.000001 (1.5151 * (excess N r * log (endpoint N r) / endpoint N r))

def supplement (N : ℕ) := ∑ r ∈ inner N, premium N r * R64A08.rowCost N r

private theorem fringe_ap (hn : threshold ≤ N) (hr : r ∈ rows N) :
    A79N09.mass rate79 N r (endpoint N r) - (endpoint N r:ℝ) * μ₀ N r ≤
      excess N r + A79N09.ap (endpoint N r) (endpoint N r) (label N r) := by
  let X := endpoint N r
  let s := (moduli N r).filter fun d ↦ ¬ Wider51.capN X < d
  have hs : s ⊆ A79N09.testSet X (label N r) := by
    intro d hd
    have hm := (mem_filter.mp hd).1
    have hx := mem_filter.mp (reduced hn hr hm)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx.1).1,le_of_not_gt (mem_filter.mp hd).2⟩,hx.2⟩
  rw [grid_identity,← sum_filter_add_sum_filter_not (moduli N r) (fun d ↦ Wider51.capN X < d)]
  refine add_le_add (le_max_right _ _) ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d ↦ Prefix54.err (label N r) X d)
    hs (fun _ _ _ ↦ abs_nonneg _))
  refine sum_le_sum fun d hd ↦ (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds
    (D:=Article169.BQ06.radius rate79 N r) hn (by norm_num : (0:ℝ) < 0.1249)
    true (mem_filter.mp (mem_filter.mp hd).1).1).1

private theorem fringe_prefix (hn : threshold ≤ N) (hr : r ∈ rows N) :
    drift N r 0 N ≤
      (excess N r + A79N09.ap (endpoint N r) (endpoint N r) (label N r) +
        ((endpoint N r:ℝ) - ↑(N/r:ℕ)) * μ₀ N r) / log (Y N r) := by
  have hm : N/r ≤ endpoint N r := (Nat.le_succ _).trans (A79N09.transport hn hr).1
  have hz : A79N19.progressionSum N r 0 = 0 := by simp [A79N19.progressionSum,F20.psiAP]
  rw [A79N19.drift_eq hn hr (Nat.zero_le _) le_rfl,Nat.zero_div,hz,sub_zero,
    signed_sum hn hr le_rfl,← grid_identity]
  apply div_le_div_of_nonneg_right _ (Article169.A79N19.logpos hn hr).le
  linarith only [A79N09.mass_mono rate79 hn hr hm,fringe_ap hn hr]

private theorem grid_price (hn : threshold ≤ N) (hr : r ∈ rows N) {A : ℝ} (ha : 0 ≤ A) :
    A / log (Y N r) ≤
      (1.5151 * (A * log (endpoint N r) / endpoint N r)) * unitCost N r := by
  have h0 := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  obtain ⟨_,hlow,hupp,_⟩ := A79N09.transport hn hr
  have hm : 0 < (endpoint N r:ℝ) := (div_pos h0 hrp).trans_le hlow
  have hc : 0 < CN N := by linarith only [Article169.A77N12.cn N]
  have hp := P13.hpos (above hn)
  have hy := Article169.A79N19.logpos hn hr
  have hU := Article169.A78N09.unit_nn hn r
  have hX := log_le_log (div_pos h0 hrp) hlow
  rw [(Article169.A79N19.logs hn hr).2] at hX
  have hM : (endpoint N r:ℝ) * r ≤ 1.5151 * CN N * (1-2/10^37) * N := by
    have h := mul_le_mul_of_nonneg_right hupp hrp.le
    rw [mul_assoc,div_mul_cancel₀ _ hrp.ne'] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [Article169.A77N12.cn N]) h0.le)
  rw [div_le_iff₀ hy]
  have hlx := log_natCast_nonneg (endpoint N r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Article169.A79N19.logbounds hn hr).1 (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hX ha) hm.le) (by norm_num : (0:ℝ) ≤ 1.5151))
    hU) (by positivity : 0 ≤ (1-2/10^37) * U N r * log N))
  rw [unitCost,Article169.R64A08.cost_eq,H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hM ha]

private theorem rounding (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    ((endpoint N r:ℝ) - ↑(N/r:ℕ)) * μ₀ N r / log (Y N r) ≤ 0.00018481 * unitCost N r := by
  have h0 := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hc : 0 < CN N := by linarith only [Article169.A77N12.cn N]
  have hU := Article169.A78N09.unit_nn hn r
  have ht : 0 < rate79 := by norm_num [rate79]
  have hf := A79N19.density hn he hr (by norm_num [rate79] : 0.49 ≤ rate79 ∧ rate79 ≤ 0.5)
  obtain ⟨hx,_,_,hd⟩ := A79N09.transport hn hr
  have hn' : (↑(N/r:ℕ):ℝ) ≤ endpoint N r := Nat.cast_le.mpr ((Nat.le_succ _).trans hx)
  rw [div_le_iff₀ (Article169.A79N19.logpos hn hr)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Article169.A79N19.logbounds hn hr).1 (by positivity))
  apply le_of_mul_le_mul_right _ (mul_pos ht hu)
  rw [mul_assoc ((endpoint N r:ℝ) - ↑(N/r:ℕ))]
  refine (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hn')).trans ?_
  refine (mul_le_mul_of_nonneg_right hd (by positivity :
    0 ≤ (4 + 1/10^40) * CN N / log N)).trans ?_
  rw [unitCost,Article169.R64A08.cost_eq,H]
  unfold rate79
  field_simp
  norm_num

private theorem row_fringe (hn : threshold ≤ N) (he : Even N) (hr : r ∈ main N) :
    pick N r (best79 N r) ≤
      ((0.00018481 + 1.5151 * A79N09.shared N) + premium N r) * unitCost N r := by
  have hr' := Article169.A76N09.sub hr
  have h0 := Article169.A78N09.unit_nn hn r
  have hp := A79N09.shared_nn N
  rw [premium,add_min,min_mul_of_nonneg _ _ h0]
  apply le_min
  · have h := selberg hn hr
    have hs : 0 ≤ proportion N 0 (r^2) := by rw [proportion,Nat.cast_zero,sub_zero]; positivity
    unfold A78N09.eta factor79 at h
    linarith only [h,h0,mul_nonneg hp h0,mul_nonneg hs h0]
  · have h := (pick_prefix hn hr).trans (fringe_prefix hn hr')
    rw [add_div,add_div] at h
    have hx := grid_price hn hr' (show 0 ≤ excess N r from le_max_left _ _)
    have hu := grid_price hn hr' (A79N09.ap_nn (endpoint N r) (endpoint N r) (label N r))
    have hv : A79N09.endRate (endpoint N r) (label N r) ≤ A79N09.shared N :=
      A79N09.le_gridMax hn hr' A79N09.endRate
    unfold A79N09.endRate at hv
    linarith only [hx,hu,rounding hn he hr',h,mul_le_mul_of_nonneg_right hv h0]

/-- A direct bound for the actual R79 net. In addition to the shared
R79 grid, only a clipped signed sum on the thin upper strip remains. -/
theorem net_joint (hn : threshold ≤ N) (he : Even N) :
    net79 N + 3.169199999999999 * (H N / log N) ≤
      (0.000121361 + 0.994936 * A79N09.shared N + supplement N) * H N := by
  have hp := (P13.hpos (above hn)).le
  have hm := A79N09.shared_nn N
  have hs : (∑ r ∈ inner N, R64A08.rowCost N r) ≤ 0.656679801085671162197423 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ ↦ by
      unfold R64A08.rowCost; positivity)).trans (B76N09.one_interval hn)
  have heq (r : ℕ) :
      ((0.00018481 + 1.5151 * A79N09.shared N) + premium N r) * unitCost N r =
        ((0.00018481 + 1.5151 * A79N09.shared N) * R64A08.rowCost N r +
          premium N r * R64A08.rowCost N r) * H N := by unfold unitCost; ring
  have h := (inside_pick hn he).trans (sum_le_sum (s:=inner N) fun r hr ↦
    (row_fringe hn he (mem_filter.mp hr).1).trans_eq (heq r))
  rw [← sum_mul,sum_add_distrib,← mul_sum] at h
  refine h.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) hp)
  exact (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ 0.00018481 + 1.5151 * A79N09.shared N)).trans (by linarith only [hm])

theorem window_joint (hn : threshold ≤ N) (he : Even N) :
    (0.19287771020711394 - 7.055337 * A79N09.joint N - supplement N) * H N +
      9.35688587804092632 * (H N / log N) - Window78.cost N + Window78.credit N +
      Window79.extra N + Window79.pairGain N + A78N09.credit N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have h1 : A79N09.normal N ≤ A79N09.joint N := le_max_left _ _
  have h2 : A79N09.shared N ≤ A79N09.joint N := le_max_right _ _
  have h3 : A78N09.credit N - net79 N ≤ Window79.offGain N := le_max_left _ _
  linarith only [Window79.effective hn he,A79N09.normal_total hn he,net_joint hn he,h3,hp,
    mul_le_mul_of_nonneg_right h1 hp.le,mul_le_mul_of_nonneg_right h2 hp.le,
    mul_nonneg (A79N09.normal_nn N) hp.le]

/-- The common grid already bounds all moduli outside this interval. -/
theorem fringe_range (hn : threshold ≤ N) (hr : r ∈ rows N) (hd : d ∈ fringe N r) :
    (endpoint N r:ℝ) ^ (0.4999:ℝ) < d ∧
      (d:ℝ) ≤ (endpoint N r:ℝ) ^ ((1:ℝ)/2 - 1/10^36) := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hd
  have hx : length N r ≤ endpoint N r := (A79N09.transport hn hr).1
  have hd' := (mem_Icc.mp (moduli_le hn hr h1)).2
  refine ⟨(Nat.floor_lt (by positivity)).mp h2,?_⟩
  refine le_trans ((Nat.le_floor_iff (by positivity)).mp hd') ?_
  exact rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) (by norm_num)

#print axioms net_joint
#print axioms window_joint
#print axioms fringe_range
end Article169.A80N09
