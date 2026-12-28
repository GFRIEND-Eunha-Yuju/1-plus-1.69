import Local99
import B95N08
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A100N07
open Finset Real
open A93N11 (outer mid strip shell)
open A94N19 (screened live back value bid dual)
open A88N05 (region survivors PrimeBand)
open A90N09.Joint (moduli payment cutPrimes z)
open B90N03.Lower (lw)
open C86N05 (rem)
open A99N12.Fine (shellCash)
open Cover94 (primeShell)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.B95N08.lower_expand from B95N08
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ} {S T : Finset ℕ} {x : ℕ × ℕ}

/-- Actual lower payment after negative returns and composite removal. -/
def paid (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  payment N (lw N) x + back N x - (if screened N x then 1 else 0)

lemma rough_one (hn : threshold ≤ N) (hx : x ∈ region S T N)
    (hr : ∀ p ∈ cutPrimes N, ¬ p ∣ rem N x) : payment N (lw N) x = 1 := by
  have ht : B90N03.test N x = 1 := by
    unfold B90N03.test siftInd
    exact ite_eq_left hr
  have h : ¬(A93N08.factors N x).Nonempty := by
    rw [A94N08.sift_value] at ht
    intro ha
    rw [ite_eq_left ha] at ht
    exact zero_ne_one ht
  rw [Article169.B95N08.lower_expand hn hx,not_nonempty_iff_eq_empty.mp h]
  simp [sum_filter,DMinus,descPrimes,riCond]

lemma paid_lower (hn : threshold ≤ N) (hx : x ∈ region S T N) :
    live N x ≤ paid N x + (if rem N x ≤ z N + 1 then 1 else 0) := by
  have ha : 0 ≤ paid N x := by
    unfold paid back
    by_cases h : screened N x
    · rw [ite_eq_left h,rough_one hn hx h.2.2]
      norm_num
    rw [ite_eq_right h,sub_zero]
    linarith only [le_max_right (0:ℝ) (-payment N (lw N) x)]
  by_cases hz : rem N x ≤ z N + 1
  · rw [ite_eq_left hz]
    exact (A97N11.live_unit N x).2.trans (le_add_of_nonneg_left ha)
  rw [ite_eq_right hz,add_zero]
  unfold live
  split
  · rename_i hp
    have hp' := hp.resolve_right (by omega)
    have hr : ∀ p ∈ cutPrimes N, ¬ p ∣ rem N x := by
      intro p hq hd
      have heq := ((Nat.dvd_prime hp').mp hd).resolve_left (Sift.is_prime N _ p hq).ne_one
      have hle : p ≤ z N := Nat.le_floor (S10.small_lt_z hn hq).le
      omega
    have hs : ¬ screened N x := fun h ↦ h.2.1 hp'
    rw [paid,back,ite_eq_right hs,rough_one hn hx hr]
    norm_num
  exact ha

/-- Retain the signed conductor correction on the full rectangle. -/
lemma actual_bid (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, paid N x) ≤
      bid N T (value N) S + H N / 10^241 := by
  have ho := Annulus94.outer_sub hn
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (ho (hs hm))).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ho (ht hm))).2 _ h⟩
  have h : (∑ x ∈ region S T N, payment N (lw N) x) -
      (∑ q ∈ moduli N, lw N q * A88N05.corrected S T N (Product86.exceptionSet N) q)
        ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine le_trans ?_ (B90N03.Lower.distribution S T hn hb
      (Annulus94.range_sub hn (hs.trans ho)) hc he)
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((A88N05.onAP S T N q).card:ℝ) * lw N q - _ ≤ _
    rw [mul_comm _ (lw N q),← mul_sub,← abs_mul]
    exact le_abs_self _
  rw [B90N03.Lower.collect] at h
  unfold paid bid value A94N19.lowPrice A94N19.tilt
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [h]

lemma live_best (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ shell N, live N x) ≤ A94N19.best N + 2 * (H N / 10^241) +
      ((Product85.tiny N (z N + 1)).card:ℝ) := by
  have h₁ := actual_bid hn he (S:=strip N) (T:=outer N) sdiff_subset (Subset.refl _)
    (A88N05.band_above hn (by norm_num))
  have h₂ := actual_bid hn he (T:=strip N) (A93N11.nested hn) sdiff_subset
    (A93N11.band_strip hn)
  have hd (S T : Finset ℕ) : bid N T (value N) S ≤ dual N S T (value N) :=
    (A94N19.bid_le (Subset.refl S) N T (value N)).trans (le_max_left _ _)
  have ht : (shell N).filter (fun x ↦ rem N x ≤ z N + 1) ⊆ Product85.tiny N (z N + 1) := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    have ho := (mem_sdiff.mp hx).1
    rw [A93N11.base_eq hn] at ho
    exact mem_filter.mpr ⟨ho,hz⟩
  have hl := sum_le_sum (s:=shell N) (fun x hx ↦ paid_lower hn (mem_sdiff.mp hx).1)
  rw [sum_add_distrib,sum_boole,A94N19.shell_sum hn (paid N)] at hl
  unfold A94N19.best
  linarith only [hl,h₁,h₂,hd (strip N) (outer N),hd (mid N) (strip N),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card ht)]

/-- In the shell both coordinates are prime. Each fixed remainder has at most two
ordered preimages, so there is no square-root loss at the small endpoint. -/
lemma endpoints (hn : threshold ≤ N) :
    ((Product85.tiny N (z N + 1)).card:ℝ) ≤ H N / 10^300 ∧
    (4:ℝ) ≤ H N / 10^300 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hp := zero_lt_one.trans_le hN
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/6:ℝ) :=
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.16666666666666666666:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have ht : (10:ℝ)^201 * (N:ℝ)^(1/6:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow hp,log_rpow hp]
    push_cast
    linarith only [Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hs : (1:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 1*1 ≤ N by have := above hn; omega))
  have hq := (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (Product85.tiny_le N (z N + 1))
  push_cast at hc
  have h1 := one_le_rpow hN (show (0:ℝ) ≤ 1/6 by norm_num)
  constructor <;> linarith only [hc,h1,hq,ht,hz]

lemma prime_live (N : ℕ) : ((primeShell N).card:ℝ) ≤ ∑ x ∈ shell N, live N x := by
  unfold live
  rw [sum_boole]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  obtain ⟨ho,hi⟩ := mem_sdiff.mp hx
  obtain ⟨ho,hp⟩ := mem_filter.mp ho
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ho,fun h ↦ hi (mem_filter.mpr ⟨h,hp⟩)⟩,Or.inl hp⟩

/-- The net shell credit tracks actual ordered prime-remainder pairs in both directions. -/
theorem shellCash_bounds (hn : threshold ≤ N) (he : Even N) :
    ((primeShell N).card:ℝ) - (4e-241 + 1e-300) * H N ≤ shellCash N ∧
    shellCash N ≤ ((primeShell N).card:ℝ) + 1e-300 * H N := by
  constructor
  · have h : A94N19.best N - 2 * (H N / 10^241) ≤ shellCash N :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith only [prime_live N,live_best hn he,(endpoints hn).1,h]
  · linarith only [A99N12.Fine.shell_cash_bound hn he,A99N12.shell_small hn,(endpoints hn).2]

/-- A sufficient lower bound and a necessary lower bound for the requested cash level. -/
theorem threshold_test (hn : threshold ≤ N) (he : Even N) (c : ℝ) :
    ((c + 4e-241 + 1e-300) * H N ≤ ((primeShell N).card:ℝ) → c * H N ≤ shellCash N) ∧
    (c * H N ≤ shellCash N → (c - 1e-300) * H N ≤ ((primeShell N).card:ℝ)) := by
  obtain ⟨hl,hu⟩ := shellCash_bounds hn he
  constructor <;> intro h <;> linarith only [h,hl,hu]

theorem cash_count (hn : threshold ≤ N) (he : Even N) :
    shellCash N / 2 ≤ (D b170 N:ℝ) + 2.5e-300 * H N := by
  have hx : 0 ≤ A95N19.exclusions N := by unfold A95N19.exclusions; positivity
  linarith only [(shellCash_bounds hn he).2,Power99.count hn,hx,
    Nat.cast_nonneg (α:=ℝ) (Cover94.primeBox N).card,
    Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

theorem zero_obstruction (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    shellCash N ≤ 5e-300 * H N := by
  have hc := cash_count hn he
  rw [hz,Nat.cast_zero] at hc
  linarith only [hc]

theorem target_positive (hn : threshold ≤ N) (he : Even N)
    (hc : 2.002e-220 * H N ≤ shellCash N) : 0 < D b170 N := by
  by_contra! hz
  linarith only [hc,zero_obstruction hn he (Nat.eq_zero_of_le_zero hz),P13.hpos (above hn)]

#print axioms shellCash_bounds
#print axioms threshold_test
#print axioms cash_count
#print axioms zero_obstruction
#print axioms target_positive

open A94N19 (row)
open A95N11 (net)
open Annulus94 (support)
open A96N11 (adjusted offer)

private lemma combine_rows {f g v : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ R ⊆ S, ∑ r ∈ R, f r ≤ (∑ r ∈ R, v r) + a)
    (hg : ∀ R ⊆ S, ∑ r ∈ R, g r ≤ (∑ r ∈ R, v r) + b) :
    ∀ R ⊆ S, ∑ r ∈ R, max (f r) (g r) ≤ (∑ r ∈ R, v r) + (a+b) := by
  intro R hr
  let p := fun r ↦ g r ≤ f r
  have h := hf _ ((filter_subset p R).trans hr)
  have k := hg _ ((filter_subset (fun r ↦ ¬p r) R).trans hr)
  rw [← sum_filter_add_sum_filter_not R p,← sum_filter_add_sum_filter_not R p v]
  have h₁ : ∑ r ∈ R.filter p, max (f r) (g r) = ∑ r ∈ R.filter p, f r :=
    sum_congr rfl fun _ h ↦ max_eq_left (mem_filter.mp h).2
  have h₂ : ∑ r ∈ R.filter (fun r ↦ ¬p r), max (f r) (g r) =
      ∑ r ∈ R.filter (fun r ↦ ¬p r), g r :=
    sum_congr rfl fun _ h ↦ max_eq_right (le_of_not_ge (mem_filter.mp h).2)
  rw [h₁,h₂]
  linarith only [h,k]

/-- Lower weights never overpay a prime, even below the cut. -/
lemma score_false (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    ∑ r ∈ S, Clip94.score N T false r ≤ ((survivors S T N).card:ℝ) + H N / 10^241 := by
  have h : ∑ x ∈ survivors S T N, Annulus94.pay N false x ≤
      ((survivors S T N).card:ℝ) := by
    rw [← mul_one ((survivors S T N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ (Annulus94.test_bounds hn (mem_filter.mp hx).1).1.trans ?_
    rw [A94N08.sift_value]
    split <;> norm_num
  rw [Clip94.sum_score]
  simp only [Annulus94.price,Bool.false_eq_true,ite_false]
  linarith only [h,Annulus94.exact N S T false,
    (abs_le.mp (Annulus94.lower_approx hn he hs ht hb)).1]

def charge (N : ℕ) := 5 * (H N / 10^220) + 2 * (H N / 10^241)

lemma offer_tight (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + offer N S T ≤
      (∑ x ∈ region S T N, live N x) + charge N := by
  let v := row N T (live N)
  have hv (R : Finset ℕ) : ((survivors R T N).card:ℝ) ≤ ∑ r ∈ R, v r := by
    unfold v
    rw [A94N19.rows]
    unfold live
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card fun _ hx ↦ mem_filter.mpr
      ⟨(mem_filter.mp hx).1,Or.inl (mem_filter.mp hx).2⟩)
  have ha : ∀ R ⊆ S, ∑ r ∈ R, row N T (adjusted N) r ≤ (∑ r ∈ R, v r) + H N / 10^241 := by
    intro R hr
    unfold v
    rw [A94N19.rows,A94N19.rows]
    exact A96N11.transfer hn he (hr.trans hs) ht hb
  have hl : ∀ R ⊆ S, ∑ r ∈ R, Clip94.score N T false r ≤ (∑ r ∈ R, v r) + H N / 10^241 :=
    fun R hr ↦ (score_false hn he (hr.trans hs) ht hb).trans (add_le_add (hv R) le_rfl)
  have hu : ∀ R ⊆ S, ∑ r ∈ R, Clip94.score N T true r ≤
      (∑ r ∈ R, v r) + 5 * (H N / 10^220) := by
    intro R hr
    rw [Clip94.sum_score]
    exact (A99N12.Fine.local_bound hn he (hr.trans hs) ht hb true).trans
      (add_le_add (hv R) le_rfl)
  have hz : ∀ R ⊆ S, ∑ _r ∈ R, (0:ℝ) ≤ (∑ r ∈ R, v r) + 0 := by
    intro R _
    rw [sum_const_zero,add_zero]
    exact (Nat.cast_nonneg _).trans (hv R)
  have h := combine_rows ha (combine_rows hz (combine_rows hl hu)) S (Subset.refl S)
  unfold v at h
  rw [A94N19.rows] at h
  unfold offer A96N11.bid Clip94.choose charge
  rw [sum_sub_distrib,A94N19.rows]
  linarith only [h]

#print axioms offer_tight

lemma dual_tight (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (ha : PrimeBand S N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + A96N11.score N (S,T) ≤
      (∑ x ∈ region S T N, live N x) + charge N := by
  rw [A96N11.score,add_max,max_le_iff]
  refine ⟨offer_tight hn he hs ht hb,?_⟩
  have h := offer_tight hn he ht hs ha
  have ns (x : ℕ × ℕ) : net N x.swap = net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hs : screened N x.swap ↔ screened N x := by
      simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hs.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hs.mp hx),ite_eq_right hx]
  have ls (x : ℕ × ℕ) : live N x.swap = live N x := by
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2]
  rw [A94N19.swapped N S T _ ns,A94N19.swapped N S T _ ls] at h
  exact h

def firstBranch (N : ℕ) :=
  (∑ x ∈ shell N, net N x) + A96N11.score N (strip N,outer N) +
    A96N11.score N (mid N,strip N) - 2 * A99N12.Fine.fee N

/-- The two-direction clipped offer loses strictly to the signed full-shell option
after paying the actual R99 fees. This holds regardless of the number of primes. -/
theorem first_dominated (hn : threshold ≤ N) (he : Even N) :
    firstBranch N + 9.999e-220 * H N < A94N19.best N - 2 * (H N / 10^241) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  have h₁ := dual_tight hn he hs ho (A93N11.band_strip hn)
    (A88N05.band_above hn (by norm_num))
  have h₂ := dual_tight hn he hm hs (A88N05.band_above hn (by norm_num))
    (A93N11.band_strip hn)
  have h := live_best hn he
  rw [A94N19.shell_sum hn (live N)] at h
  unfold firstBranch A99N12.Fine.fee
  rw [A94N19.shell_sum hn (net N)]
  unfold charge at h₁ h₂
  linarith only [h₁,h₂,h,(endpoints hn).1,P13.hpos (above hn)]

theorem shellCash_eq (hn : threshold ≤ N) (he : Even N) :
    shellCash N = max 0 (A94N19.best N - 2 * (H N / 10^241)) := by
  have h : firstBranch N ≤ A94N19.best N - 2 * (H N / 10^241) := by
    linarith only [first_dominated hn he,P13.hpos (above hn)]
  exact congrArg (max (0:ℝ)) (max_eq_right h)

theorem positive_iff (hn : threshold ≤ N) (he : Even N) :
    0 < shellCash N ↔ 2 * (H N / 10^241) < A94N19.best N := by
  rw [shellCash_eq hn he,lt_max_iff,lt_self_iff_false,false_or,sub_pos]

theorem target_iff (hn : threshold ≤ N) (he : Even N) :
    2.002e-220 * H N ≤ shellCash N ↔
      (2.002e-220 + 2e-241) * H N ≤ A94N19.best N := by
  have hp := P13.hpos (above hn)
  rw [shellCash_eq hn he,le_max_iff,or_iff_right (by linarith only [hp])]
  constructor <;> intro h <;> linarith only [h]

theorem article_of_cash (hn : threshold ≤ N) (he : Even N)
    (hc : (2 * (3439258/10^12) + 6e-300) * H N ≤ shellCash N) :
    3439258/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [cash_count hn he,hc,P13.hpos (above hn)]

#print axioms first_dominated
#print axioms shellCash_eq
#print axioms positive_iff
#print axioms target_iff
#print axioms article_of_cash

/-- The fee reduction from R97 to R99 cannot change the net shell credit. -/
theorem no_upgrade (hn : threshold ≤ N) (he : Even N) :
    shellCash N = A97N11.shellCash N := by
  apply le_antisymm
  · rw [shellCash_eq hn he]
    exact max_le_max le_rfl (le_max_right _ _)
  apply max_le_max le_rfl
  refine max_le_max (sub_le_sub_left ?_ _) le_rfl
  unfold A97N11.fee A99N12.Fine.fee
  linarith only [P13.hpos (above hn)]

/-- Exact composite budget for the requested net amount. -/
theorem target_budget (hn : threshold ≤ N) (he : Even N) :
    2.002e-220 * H N ≤ shellCash N ↔
      ((A94N19.tight N).card:ℝ) + (2.002e-220 + 2e-241) * H N ≤
        A94N19.lowPrice N * (shell N).card + A94N19.gain N := by
  rw [target_iff hn he,A94N19.best_eq]
  constructor <;> intro h <;> linarith only [h]

#print axioms no_upgrade
#print axioms target_budget
end Article169.A100N07
