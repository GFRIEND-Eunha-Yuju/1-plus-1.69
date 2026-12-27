import Close87
import C86N16
import C86N09

/-! A one-side triple is a prime plus a short prime times a semiprime.
Adapt the completed Rosser sum and the short character argument of C86N09
to a new prime interval, a two-prime support and a variable cut. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A88N16
open Finset Real Base59 Sift Charge55 Wider51
open Anchor57 (start)
open A81N14 (rough candidates row)
open A85N18 (roughCost live edgeCost otherSingles)
open A86N09 (z cutPrimes radius weight support transfer mass response)
open Product85 (payment moduli w U largeMod)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N p q r m : ℕ} {x : ℕ × ℕ}

def base (N : ℕ) : ℝ := (N:ℝ) ^ (0.104999999999:ℝ)
def top (N : ℕ) : ℝ := (N:ℝ) ^ (0.1345:ℝ)
def anchors (N : ℕ) := (Ioc ⌊base N⌋₊ ⌊top N⌋₊).filter Nat.Prime

def outer (N : ℕ) := (Icc 1 N).filter fun m => Squarefree m ∧ m.primeFactors.card = 2 ∧
  ∀ d ∈ m.primeFactors, 0.16675 ≤ V04.size N d

def region (N : ℕ) := (anchors N ×ˢ outer N).filter fun x => x.1*x.2 ≤ N

section Switch
variable (b : Set ℝ)
def price (N m : ℕ) : ℝ :=
  if V04.size N m.minFac ∈ b then
    max 0 (0.178 - ∑ d ∈ m.primeFactors, Base57.pay N d)
  else 0

theorem price_bounds (N m : ℕ) : 0 ≤ price b N m ∧ price b N m ≤ 1 := by
  unfold price
  split
  · exact ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ (sum_nonneg
      fun _ _ => BG01.pay_nonneg _ _)).trans (by norm_num))⟩
  exact ⟨le_rfl,zero_le_one⟩

open C86N09 (payment_eq prime_eq test test_nn test_eq completed hit kernel atom remove orth scale scale_pos)
theorem anchor_prime (hr : r ∈ anchors N) : r.Prime :=
  (mem_filter.mp hr).2
open LeanLab.PNTPort BV
open A80N05 (Pair atMod)
theorem big_anchor (hn : threshold ≤ N) (hr : r ∈ anchors N) : w N < r := by
  have hl := Sector.at_tower hn
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hr' : base N < r := (Nat.floor_lt (by unfold base; positivity)).mp
    (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hh := log_lt_log (by unfold base; positivity) hr'
  rw [base, log_rpow hN] at hh
  by_contra! he
  have hpos : (0:ℝ) < r := by exact_mod_cast (anchor_prime hr).pos
  linarith only [hh,hl,Product85.w_upper hn,log_le_log hpos (Nat.cast_le.mpr he)]

theorem big_outer (hn : threshold ≤ N) (hm : m ∈ outer N) : w N < m := by
  obtain ⟨_,_,hc,hu⟩ := mem_filter.mp hm
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < m.primeFactors.card by omega)
  obtain ⟨h,dv,hp⟩ := Nat.mem_primeFactors.mp hd
  have hl := Sector.at_tower hn
  have hh := (le_div_iff₀ (by linarith : 0 < log N)).mp (hu d hd)
  by_contra! he
  have hpos : (0:ℝ) < d := by exact_mod_cast h.pos
  linarith only [hh,hl,Product85.w_upper hn,log_le_log hpos
    (Nat.cast_le.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hp) dv).trans he))]

def leftMask (N r : ℕ) : ℂ := if r ∈ anchors N then 1 else 0
def rightMask (N m : ℕ) : ℂ := if m ∈ outer N then price b N m else 0
def twist (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ x ∈ region N, (price b N x.2:ℂ) * χ ((x.1*x.2:ℕ):ZMod q)

theorem exact_twist (hn : threshold ≤ N) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Product85.cut (leftMask N) (rightMask b N) N (w N) χ = twist b N χ := by
  have sub : anchors N ⊆ Ioc (w N) N := by
    intro r h
    have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N from above hn)
    refine mem_Ioc.mpr ⟨big_anchor hn h, (mem_Ioc.mp (mem_filter.mp h).1).2.trans ?_⟩
    exact Nat.floor_le_of_le (rpow_le_self_of_one_le hN.le (by norm_num))
  have sub' : outer N ⊆ Ioc (w N) (w N+N) := fun _ h =>
    mem_Ioc.mpr ⟨big_outer hn h,(mem_Icc.mp (mem_filter.mp h).1).2.trans (Nat.le_add_left _ _)⟩
  unfold Product85.cut twist region
  rw [Nat.floor_natCast, sum_filter]
  let F (p : ℕ × ℕ) := Product85.term (leftMask N) (rightMask b N) N χ p.1 p.2
  have eq : (∑ p ∈ Ioc (w N) N ×ˢ Ioc (w N) (w N+N), F p) =
      ∑ t ∈ Ioc (w N) N, ∑ r ∈ Ioc (w N) (w N+N), Product85.term (leftMask N) (rightMask b N) N χ t r := by
    rw [sum_product]
  rw [← eq]
  have h := sum_subset (product_subset_product sub sub') (f := F) (by
    rintro ⟨r,t⟩ _ h
    simp only [mem_product] at h
    by_cases hr : r ∈ anchors N
    · have ht : t ∉ outer N := fun ht => h ⟨hr,ht⟩
      simp [F,Product85.term,rightMask,ht]
    · simp [F,Product85.term,leftMask,hr])
  refine h.symm.trans (sum_congr rfl ?_)
  rintro ⟨r,t⟩ hp
  obtain ⟨hr,ht⟩ := mem_product.mp hp
  simp [F,Product85.term,leftMask,rightMask,hr,ht]
  rw [← Nat.cast_mul]
  simp only [Nat.cast_le]

theorem tail (hn : threshold ≤ N) (he : Even N) :
    largeMod N (fun p => ‖twist b N p.2‖) ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  have hf : ∀ r, ‖leftMask N r‖ ≤ 1 := by intro r; unfold leftMask; split <;> simp
  have hg : ∀ m, ‖rightMask b N m‖ ≤ 1 := by
    intro m
    unfold rightMask
    split
    · simpa [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (price_bounds b N m).1] using
        (price_bounds b N m).2
    · simp
  have h := Product85.weight hn he _ _ hf hg
  simp_rw [exact_twist b hn] at h
  exact h

theorem outer_coprime (hm : m ∈ outer N) (hq : 0 < q)
    (hs : q.primeFactors ⊆ cutPrimes N) : m.Coprime q := by
  refine Nat.coprime_of_dvd fun d hd hdm hdq => ?_
  have hp := (mem_Icc.mp (mem_filter.mp hm).1).1
  have h := (mem_filter.mp hm).2.2.2 d (Nat.mem_primeFactors.mpr ⟨hd,hdm,by omega⟩)
  have h' := (mem_filter.mp (hs (Nat.mem_primeFactors.mpr ⟨hd,hdq,hq.ne'⟩))).2.1
  unfold V04.size at h
  linarith only [h,h']

/-- Each forbidden anchor divisor is restored by a convex combination of
the Rosser tests at the true complement and at the augmented complement. -/
theorem local_formula (hn : threshold ≤ N) (hx : (r,m) ∈ region N) (hw : weight N q ≠ 0) :
    kernel N (r*m) q / (q.totient:ℝ) =
    (1 - (r.totient:ℝ)⁻¹) * hit q (N-r*m) + (r.totient:ℝ)⁻¹ * hit q (r*(N-r*m)) := by
  obtain ⟨hb,hs,hsub,_⟩ := support hn hw
  obtain ⟨hi,hc⟩ := mem_filter.mp (mem_filter.mp hb).1
  obtain ⟨hq,hcap⟩ := mem_Icc.mp hi
  obtain ⟨hx',hle⟩ := mem_filter.mp hx
  obtain ⟨hr,hm⟩ := mem_product.mp hx'
  have hrp := anchor_prime hr
  have hm' : m.Coprime q := outer_coprime hm hq hsub
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  by_cases hd : r ∣ q
  · obtain ⟨d,rfl⟩ := hd
    have hdp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
    have hdv := dvd_mul_left d r
    have hdq := Nat.le_of_dvd hq hdv
    have hrd := Nat.coprime_of_squarefree_mul hs
    have hn' : ¬ r*d ∣ N-r*m := by
      intro h
      have hrn := dvd_trans (dvd_mul_right r d) h
      apply hrp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (dvd_mul_right r d))
      simpa [Nat.sub_add_cancel (show r*m ≤ N from hle)] using
        dvd_add hrn (dvd_mul_right r m)
    have he : hit (r*d) (r*(N-r*m)) = hit d (N-r*m) := by
      simp only [hit,Nat.mul_dvd_mul_iff_left hrp.pos]
    rw [remove hrp,orth hle (hc.symm.coprime_dvd_right hdv) hdp (hdq.trans hcap)
      (hrd.mul_left (hm'.coprime_dvd_right hdv)), he,
      show hit (r*d) (N-r*m) = 0 by simp [hit,hn'],mul_zero,zero_add,
      Nat.totient_mul hrd,Nat.cast_mul]
    have ht : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hdp)
    have hr0 : 0 < (r.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hrp.pos)
    field_simp
  have hrd := hrp.coprime_iff_not_dvd.mpr hd
  have hiff : q ∣ r*(N-r*m) ↔ q ∣ N-r*m :=
    ⟨fun h => hrd.symm.dvd_of_dvd_mul_left h,fun h => dvd_mul_of_dvd_right h _⟩
  rw [orth hle hc.symm hq hcap (hrd.mul_left hm'),mul_div_cancel_right₀ _ hp.ne']
  simp only [hit,hiff]
  ring

theorem completion (hn : threshold ≤ N) (hx : x ∈ region N) :
    completed N x = (1 - (x.1.totient:ℝ)⁻¹) * test N (N-x.1*x.2) +
      (x.1.totient:ℝ)⁻¹ * test N (x.1*(N-x.1*x.2)) := by
  unfold completed test
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hw : weight N q = 0
  · simp [hw]
  rw [div_mul_eq_mul_div, mul_div_assoc,local_formula hn (r:=x.1) (m:=x.2) hx hw]
  ring

theorem anchor_loss (hn : threshold ≤ N) (hr : r ∈ anchors N) :
    scale ≤ 1 - (r.totient:ℝ)⁻¹ := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hu : 10^30 ≤ U N := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hl)
  have hl' : 10^30 ≤ log N * U N := hu.trans
    (le_mul_of_one_le_left (by linarith) hl)
  have hw : (10:ℝ)^30 ≤ (w N:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    exact hl'.trans (le_self_pow₀ (by linarith) (by decide))
  have hr' : w N ≤ r.totient := by
    rw [Nat.totient_prime (anchor_prime hr)]
    have := big_anchor hn hr
    omega
  unfold scale
  simp only [← one_div]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10^30)
    (hw.trans (Nat.cast_le.mpr hr'))) _

theorem major (hn : threshold ≤ N) (hx : x ∈ region N) :
    scale * test N (N-x.1*x.2) ≤ completed N x := by
  rw [completion hn hx]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
    (anchor_loss hn (mem_product.mp (mem_filter.mp hx).1).1) (test_nn hn _))
    (mul_nonneg (by positivity) (test_nn hn _))

def total (N : ℕ) := ∑ x ∈ region N, price b N x.2 * completed N x

def large (N : ℕ) := (region N).filter fun x =>
  (N-x.1*x.2).Prime ∧ z N < N-x.1*x.2
def tailCost (N : ℕ) := ∑ x ∈ large N, price b N x.2

theorem switched (hn : threshold ≤ N) :
    scale * tailCost b N ≤ total b N := by
  have hsub : large N ⊆ region N := filter_subset _ _
  rw [tailCost,mul_sum,total]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ =>
    mul_nonneg (price_bounds b _ _).1 ((mul_nonneg scale_pos.le (test_nn hn _)).trans (major hn hx))))
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hx,hp,hz⟩ := mem_filter.mp hx
  have hm := (mem_filter.mp hx).2
  have eq : test N (N-x.1*x.2) = 1 := by
    rw [test_eq hn,←payment_eq hn (x:=x) hm]
    exact prime_eq hn hm hp hz
  have h := major hn hx
  rw [eq,mul_one] at h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (price_bounds b _ _).1

def volumeOn (N : ℕ) := ∑ x ∈ region N, price b N x.2
def proj (N : ℕ) (t : Pair) := ((starRingEnd ℂ) (t.2 N) * twist b N t.2).re
def low (N q : ℕ) := ∑ t ∈ atMod (capN N) q, if U N < t.1 then 0 else proj b N t
def bias (N : ℕ) := ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) * low b N q

theorem proj_eq (N : ℕ) (t : Pair) :
    proj b N t = ∑ x ∈ region N, price b N x.2 * atom N (x.1*x.2) t := by
  unfold proj twist atom
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem spectral (N : ℕ) :
    total b N = ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
      (volumeOn b N + ∑ t ∈ atMod (capN N) q, proj b N t) := by
  unfold total completed
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have h : volumeOn b N + ∑ t ∈ atMod (capN N) q, proj b N t =
      ∑ x ∈ region N, price b N x.2 * kernel N (x.1*x.2) q := by
    simp_rw [proj_eq b]
    rw [sum_comm,volumeOn,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [kernel,mul_add,mul_one,mul_sum]
  rw [h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem proj_le (N : ℕ) (t : Pair) : |proj b N t| ≤ ‖twist b N t.2‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (t.2.norm_le_one _)

theorem truncate (hn : threshold ≤ N) (he : Even N) :
    total b N ≤ mass N * volumeOn b N + bias b N + (N:ℝ) / (10^25 * log N ^ 4) := by
  refine le_trans ?_ (add_le_add le_rfl (tail b hn he))
  have hsub : ∑ q ∈ moduli N, (q.totient:ℝ)⁻¹ *
        ∑ t ∈ atMod (capN N) q, (if U N < t.1 then ‖twist b N t.2‖ else 0) ≤
        largeMod N (fun t => ‖twist b N t.2‖) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro q _ _
    exact mul_nonneg (by positivity) (sum_nonneg fun t _ => by split <;> positivity)
  refine le_trans ?_ (add_le_add le_rfl hsub)
  rw [spectral b,mass,bias,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [mul_add,add_assoc]
  refine add_le_add le_rfl ?_
  rw [low,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : U N < t.1
  · simp only [ht,ite_true,mul_zero,zero_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient),div_eq_mul_inv]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (A86N09.unit N q))
      (proj_le b N t) (abs_nonneg _) (by positivity)
  simp [ht]

theorem regroup (N : ℕ) :
    bias b N = ∑ x ∈ A86N09.conductors N, response N x.1 * proj b N x := by
  unfold bias low atMod
  simp only [sum_filter,mul_sum]
  rw [sum_comm,A86N09.conductors,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hc : (x.1:ℝ) ≤ Product85.U N
  · have eq : (∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
        (if x.1 ∣ q then (if Product85.U N < x.1 then 0 else proj b N x) else 0)) =
        response N x.1 * proj b N x := by
      rw [response,sum_mul]
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases hd : x.1 ∣ q <;> simp [hd,not_lt.mpr hc]
    rw [eq]
    by_cases hd : x.1 ∈ A86N09.factors N
    · rw [ite_eq_left ⟨hc,hd⟩]
    simp [hd,A86N09.response_zero hd]
  simp [hc,not_le.mp hc]

theorem estimate (hn : threshold ≤ N) (he : Even N) :
    scale * tailCost b N ≤ 8.001617521 * CN N / log N * volumeOn b N +
      (∑ t ∈ A86N09.conductors N, response N t.1 * proj b N t) + H N / 10^24 := by
  have hv : 0 ≤ volumeOn b N := sum_nonneg fun _ _ => (price_bounds b _ _).1
  rw [← regroup b]
  linarith only [switched b hn,truncate b hn he,A86N09.distribution_cost hn,
    P13.hpos (above hn),mul_le_mul_of_nonneg_right (A86N09.mass_bound hn he) hv]
open Product86 (exceptionSet)
variable {t : Pair}
def pref (N : ℕ) (χ : DirichletCharacter ℂ q) (y : ℕ) :=
  ∑ r ∈ anchors N with r ≤ y, χ r

theorem short_sum (hn : threshold ≤ N) (ht : t ∈ A80N05.low N N)
    (he : t ∉ exceptionSet N) (y : ℕ) :
    ‖pref N t.2 y‖ ≤ 10^7 * (y:ℝ) / log N ^ 13 := by
  let u := base N
  let v := min (top N) (y:ℝ)
  have hl := Grid80.tall hn
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from (show 1 < N from above hn).le)
  have hn0 := zero_lt_one.trans_le hn'
  have hu : 1 ≤ u := one_le_rpow hn' (by norm_num)
  have hlog : log u = 0.104999999999 * log N := log_rpow hn0 _
  have hlo : 10^38 ≤ log u := by linarith only [hl,hlog]
  have heq : (anchors N).filter (fun r => r ≤ y) =
      (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime := by
    ext r
    simp only [anchors,u,v,mem_filter,mem_Ioc,Nat.le_floor_iff
      (by unfold top; positivity : 0 ≤ top N),Nat.le_floor_iff
      (by unfold top; positivity : 0 ≤ min (top N) (y:ℝ)),le_min_iff,Nat.cast_le]
    tauto
  rw [pref,heq]
  by_cases hv : u ≤ v
  · have h := A86N03.interval t.2 hu hlo hv (fun x hx _ =>
      (C86N09.Short.ordinary_psi hn ht (fun h => he (mem_filter.mpr ⟨ht,h⟩)) x ((rpow_le_rpow_of_exponent_le hn' (by norm_num : (0.087032:ℝ) ≤ 0.104999999999)).trans hx)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
          (zero_le_one.trans (hu.trans hx))) (by positivity)))
    have hL : 0 < log N := by linarith only [hl]
    refine h.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right (top N) (y:ℝ)) (by norm_num)) (by positivity)).trans ?_)
    rw [hlog]
    have hs : 10^20 ≤ log N ^ 2 :=
      le_trans (show (10:ℝ)^20 ≤ log N by linarith only [hl])
        (le_self_pow₀ (by linarith only [hl]) (by decide))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) y),Nat.cast_nonneg (α:=ℝ) y]
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono (le_of_not_ge hv)),filter_empty,sum_empty,norm_zero]
    have : 0 ≤ log N := log_natCast_nonneg N
    positivity

theorem split_twist (N : ℕ) (χ : DirichletCharacter ℂ q) :
    twist b N χ = ∑ m ∈ outer N, (price b N m:ℂ) * χ m * pref N χ (N/m) := by
  unfold twist region
  rw [sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro m hm
  have h0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  rw [pref,sum_filter,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [Nat.le_div_iff_mul_le h0,Nat.cast_mul,map_mul,mul_ite,mul_zero]
  split <;> ring

theorem character (hn : threshold ≤ N) (ht : t ∈ A80N05.low N N)
    (he : t ∉ exceptionSet N) :
    ‖twist b N t.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 := by
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [hL]
  have hs : ∑ m ∈ outer N, (m:ℝ)⁻¹ ≤ 1 + log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans h
  rw [split_twist b]
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 10^7 * (N:ℝ) / log N ^ 13)).trans ?_))
  · rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hm).1).1
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (price_bounds b _ _).1]
    have hp : price b N m * ‖t.2 m‖ ≤ 1 :=
      (mul_le_of_le_one_right (price_bounds b _ _).1 (t.2.norm_le_one _)).trans (price_bounds b _ _).2
    refine (mul_le_of_le_one_left (norm_nonneg _) hp).trans ((short_sum hn ht he _).trans ?_)
    have hd : ((N/m:ℕ):ℝ) ≤ N / (m:ℝ) := (le_div_iff₀ hm0).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)).trans_eq
      (by ring)
  · have hne : (0:ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
    field_simp
    linarith only [hL]


/- Apply A86N20's primitive count to the new weighted twist. -/
namespace Short
open A80N05 (active)
variable {T : Finset Pair}
def ordinary (N : ℕ) (T : Finset Pair) (p : Pair) : ℝ :=
  if U N < p.1 then 0 else if p ∈ T then 0 else ‖twist b N p.2‖

def fee (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, ordinary b N T p

lemma ordinary_nn (N : ℕ) (T : Finset Pair) (p : Pair) : 0 ≤ ordinary b N T p := by
  unfold ordinary
  split_ifs <;> positivity

lemma fee_nn (N : ℕ) (T : Finset Pair) (q : ℕ) : 0 ≤ fee b N T q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => ordinary_nn b N T p)

/-- The primitive weight is at most one half of the *linear* cutoff.
In particular there is no second factor of U from counting characters. -/
theorem primitive (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist b N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ p ∈ active N, ordinary b N T p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have hu : 0 ≤ U N := (by unfold U; have := log_natCast_nonneg N; positivity)
  have hw : ∑ p ∈ A80N05.low N N, (p.1.totient:ℝ)⁻¹ ≤ U N / 2 :=
    (A80N05.low_weight he N).trans (div_le_div_of_nonneg_right
      (Nat.floor_le hu) (by norm_num))
  have hlow : A80N05.low N N ⊆ active N := filter_subset _ _
  rw [← sum_subset hlow (f := fun p : Pair => ordinary b N T p / p.1.totient)
    (fun p hp hnot => by
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [ordinary,hhi])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold ordinary
  split_ifs with _ ht
  · positivity
  · positivity
  exact h p hp ht

/-- All moduli of the original slice, including those later excluded
by the smoothness restriction. -/
theorem ordinary_sharp (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist b N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee b N T q ≤ 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (A80N05.weight_sum hn he (ordinary b N T) (ordinary_nn b N T)).trans
    ((mul_le_mul_of_nonneg_left (primitive b he h) (by positivity)).trans_eq ?_)
  unfold U
  field_simp
  ring

private theorem log_large (hn : threshold ≤ N) : 10^140 ≤ log N := by
  have h : 10^140 ≤ E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^140 ≤ E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 140 ≤ 14000 by decide)
  exact (show (10:ℝ)^140 ≤ E 6 14000 by exact_mod_cast h).trans (Level79.tower hn)

theorem ordinary_total (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist b N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee b N T q ≤ (N:ℝ) / (10^102 * log N ^ 3) := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (ordinary_sharp b hn he h).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (log_large hn) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- Only the exact projections from the prescribed exceptional set remain. -/
def exrow (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ∑ p ∈ A80N05.low N N ∩ T, if p.1 ∣ q then proj b N p else 0
theorem row_eq (hq : q ∈ slice N) (T : Finset Pair) :
    exrow b N T q = ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then 0 else if p ∈ T then proj b N p else 0 := by
  have hs : ((A80N05.low N N ∩ T).filter fun p => p.1 ∣ q) =
      (atMod (capN N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ T := by
    ext p
    simp only [mem_filter,mem_inter,atMod,A80N05.low,A80N05.active,not_lt,U]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp hq).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [exrow,← sum_filter,hs,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : U N < p.1 <;> simp [hp]


theorem remove_regular (hn : threshold ≤ N) (he : Even N) :
    bias b N ≤ (∑ t ∈ exceptionSet N, response N t.1 * proj b N t) + H N / 10^241 := by
  have hoff := ordinary_total b hn he (T:=exceptionSet N) (fun _ ht hx => character b hn ht hx)
  have hfee : ∑ q ∈ moduli N, fee b N (exceptionSet N) q ≤ H N / 10^241 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => fee_nn b _ _ _)).trans
      (hoff.trans (A86N20.error_H hn))
  have hsub : exceptionSet N ⊆ A80N05.low N N := filter_subset _ _
  rw [← inter_eq_right.mpr hsub]
  refine le_trans ?_ (add_le_add le_rfl hfee)
  unfold bias response
  simp only [sum_mul]
  rw [sum_comm (s:=A80N05.low N N ∩ exceptionSet N), ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hsum : (∑ t ∈ A80N05.low N N ∩ exceptionSet N,
      (if t.1 ∣ q then weight N q / (q.totient:ℝ) else 0) * proj b N t) =
      weight N q / (q.totient:ℝ) * exrow b N (exceptionSet N) q := by
    rw [exrow,mul_sum]
    exact sum_congr rfl fun t _ => by split <;> simp
  rw [hsum,row_eq b (mem_filter.mp hq).1,low,fee,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : U N < t.1
  · simp [ordinary,ht]
  by_cases he' : t ∈ exceptionSet N
  · simp [ordinary,ht,he']
  simp only [ordinary,ht,he',ite_false,mul_zero,zero_add]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient),div_eq_mul_inv]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (A86N09.unit N q))
    (proj_le b N t) (abs_nonneg _) (by positivity)
end Short

theorem volume_nn (N : ℕ) : 0 ≤ volumeOn b N := sum_nonneg fun _ _ => (price_bounds b _ _).1

theorem norm_le_volume (N : ℕ) (t : Pair) : |proj b N t| ≤ volumeOn b N := by
  refine (proj_le b N t).trans ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (price_bounds b _ _).1]
  exact mul_le_of_le_one_right (price_bounds b _ _).1 (t.2.norm_le_one _)

theorem exceptional (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ exceptionSet N, response N t.1 * proj b N t) ≤
      (8.001617521 * (1 / 10^40)) * CN N / log N * volumeOn b N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨t,h⟩
  · rw [h,sum_empty]
    exact mul_nonneg (by positivity) (volume_nn b _)
  obtain ⟨_,z,hz⟩ := mem_filter.mp h
  rw [Product86.single hn hz,sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (Product86.exceptional_mass hn he (Page81.large hn hz))
    (norm_le_volume b N t) (abs_nonneg _) (by positivity)

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    tailCost b N ≤ 8.001617522 * CN N / log N * volumeOn b N + H N / 10^23 := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hp := mul_nonneg (div_nonneg hc hl) (volume_nn b N)
  have h := estimate b hn he
  rw [← regroup b,scale] at h
  have hexc := exceptional b hn he
  simp only [mul_div_assoc, mul_assoc] at hexc h ⊢
  linarith only [h,Short.remove_regular b hn he,hexc,hp,P13.hpos (above hn)]


open V04 (size)
open A79N07 (others)
open A85N11 (adjusted)
open private Article169.C86N16.peel_side Article169.C86N16.split_pair
  Article169.C86N16.marked Article169.C86N16.raw Article169.C86N16.inc from C86N16
open private Article169.A86N11.off_sub from A86N11

def solo (N : ℕ) := (B86N11.thin N).filter fun p =>
  Base60.b N p = 1 ∧ (N-p).primeFactorsList.length = 3
def second (N p : ℕ) := (∏ q ∈ others N p, q).minFac
def selected (N : ℕ) (b : Set ℝ) := (solo N).filter fun p => size N (second N p) ∈ b
def chargeOn (N : ℕ) (b : Set ℝ) := Cut87.bill N (selected N b)

lemma small_factor {s : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (e : s = q*r) : s.minFac = q := by
  subst s
  have h := Nat.minFac_prime (show q*r ≠ 1 from fun h => hq.not_dvd_one
    (by rw [←h];exact dvd_mul_right q r))
  have hle := Nat.minFac_le_of_dvd hq.one_lt (dvd_mul_right q r)
  rcases h.dvd_mul.mp (Nat.minFac_dvd (q*r)) with h1|h1
  · exact (Nat.prime_dvd_prime_iff_eq h hq).mp h1
  have e := (Nat.prime_dvd_prime_iff_eq h hr).mp h1
  omega

lemma enter (hn : threshold ≤ N) (hr : r.Prime)
    (hl : 0.105 ≤ size N r) (hu : size N r < 0.1345) : r ∈ anchors N := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have h0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.pos
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by unfold base;positivity)).mpr ?_,
    Nat.le_floor ?_⟩,hr⟩
  · unfold base
    rw [←log_lt_log_iff (by positivity) h0,log_rpow hp]
    linarith only [(le_div_iff₀ hL).mp hl,hL]
  unfold top
  rw [←log_le_log_iff h0 (by positivity),log_rpow hp]
  exact ((div_lt_iff₀ hL).mp hu).le

theorem signature (hn : threshold ≤ N) (hp : p ∈ solo N) :
    ∃ a q r : ℕ, ((a,1),(q,r)) ∈ C86N16.cells N ∧
      C86N16.hit N ((a,1),(q,r)) = p ∧ q = second N p ∧
      (a,q*r) ∈ region N ∧ N - a*(q*r) = p ∧
      adjusted N p = 0.178 - ∑ i ∈ (q*r).primeFactors, Base57.pay N i := by
  obtain ⟨hp,hb,hk⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp hp).1
  have hf := (mem_filter.mp hl).1
  have hc := Support77.clean hn hf
  have hs := (mem_inter.mp hc).1
  obtain ⟨pr,hpn,_,_,hsq⟩ := Exceptions.conditions (mem_inter.mp hc).2 (mem_filter.mp hs).2
  have hsub := Article169.A86N11.off_sub hn hl
  have hcard : (others N p).card = 2 := by
    rw [others,card_sdiff_of_subset hsub,(BG19.clean_sizes hc).1,hk,← BQ01.card hs,hb]
  obtain ⟨q,r,hqr,eq⟩ := Article169.C86N16.split_pair hcard
  obtain ⟨a,ha,ha',hap,_⟩ := Article169.C86N16.peel_side hn hp
  obtain ⟨hpa,al,au⟩ := ha'.resolve_left (fun e => by have := ha.mp e;omega)
  obtain ⟨hpq,_,hq⟩ := Article169.C86N16.marked hn hp (q:=q) (by rw [eq];simp)
  obtain ⟨hpr,_,hr⟩ := Article169.C86N16.marked hn hp (q:=r) (by rw [eq];simp)
  have pq := (mem_filter.mp hpq).2
  have ps := (mem_filter.mp hpr).2
  have pa := (mem_filter.mp hpa).2
  have eh : (∏ i ∈ others N p, i) = q*r := by simp [eq,hqr.ne]
  have hm : N-p = a*(q*r) := by
    have e := prod_sdiff (f := fun i : ℕ => i) hsub
    rw [Nat.prod_primeFactors_of_squarefree hsq,hap] at e
    rw [←e,mul_comm a,←eh];rfl
  have hmo : (q*r).primeFactors = others N p := by
    rw [←eh]
    exact Nat.primeFactors_prod (s:=others N p) (fun i hi => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hi).1)
  have hlt := hm.symm.trans_lt (Nat.sub_lt (pr.pos.trans hpn) pr.pos)
  have hn' : N - a*(q*r) = p := by rw [←hm,Nat.sub_sub_self hpn.le]
  have hdiv : q*r ∣ N-p := by rw [hm];exact dvd_mul_left _ _
  have hm' : q*r ∈ outer N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pq.pos ps.pos,
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hpn) hdiv).trans (Nat.sub_le _ _)⟩,
      hsq.squarefree_of_dvd hdiv,by rw [hmo,hcard],?_⟩
    rw [hmo,eq]
    simp only [mem_insert,mem_singleton]
    rintro i (rfl|rfl)
    · exact hq hb
    exact hr hb
  have hv : C86N16.value N (a,1) (q,r) = p := by
    simpa [C86N16.value,C86N16.coeff,mul_assoc] using hn'
  have hi : (a,1) ∈ C86N16.tags N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem hpa,mem_insert_self _ _⟩,
      Or.inr ⟨al,au⟩,by simp [pa.ne_one]⟩
  have hj : (q,r) ∈ C86N16.pairs N (a,1) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hpq,hpr⟩,pq.one_lt,hqr,hq hb,
      by simpa [C86N16.coeff,mul_assoc] using hlt,by rw [hv];exact pr⟩
  refine ⟨a,q,r,C86N16.cell_mem.mpr ⟨hi,hj⟩,hv,(small_factor pq ps hqr eh).symm,
    mem_filter.mpr ⟨mem_product.mpr ⟨enter hn pa al au,hm'⟩,hlt.le⟩,hn',?_⟩
  rw [hmo]
  linarith only [Article169.C86N16.raw hn hp]

theorem actual (hn : threshold ≤ N) (he : Even N) :
    chargeOn N b ≤ 8.001617522 * CN N / log N * volumeOn b N + H N / 10^22 := by
  let T := (selected N b).filter fun p => z N < p
  have ht : T ⊆ selected N b := filter_subset _ _
  have link (p) (hp : p ∈ selected N b) :
      ∃ x ∈ region N, N - x.1*x.2 = p ∧ p.Prime ∧ adjusted N p ≤ price b N x.2 := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨a,q,r,hx,_,hq,ha,heq,hw⟩ := signature hn hp
    have hj := (C86N16.cell_mem.mp hx).2
    obtain ⟨⟨hpq,hpr⟩,_,hqr,_,_,h⟩ := (mem_filter.mp hj).imp_left mem_product.mp
    have hq' := small_factor (mem_filter.mp hpq).2 (mem_filter.mp hpr).2 hqr rfl
    refine ⟨(a,q*r),ha,heq,?_,?_⟩
    · change (C86N16.value N (a,1) (q,r)).Prime at h
      rw [← show C86N16.value N (a,1) (q,r) = p by
        simpa [C86N16.value,C86N16.coeff,mul_assoc] using heq]
      exact h
    change adjusted N p ≤ price b N (q*r)
    rw [price,ite_eq_left (by rw [hq',hq];exact hb),hw]
    exact le_max_right _ _
  have small : ∑ p ∈ selected N b \ T, adjusted N p ≤ (z N:ℝ) + 1 := by
    have sub : selected N b \ T ⊆ range (z N + 1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun h =>
        (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)))
    have h1 := sum_le_sum (s:=selected N b \ T) (f:=adjusted N) (g:=fun _ => (1:ℝ))
      (fun p hp => by
        obtain ⟨x,_,_,_,h⟩ := link p (mem_sdiff.mp hp).1
        exact h.trans (price_bounds b N x.2).2)
    rw [sum_const,nsmul_eq_mul,mul_one] at h1
    exact h1.trans (by simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub))
  have big : ∑ p ∈ T, adjusted N p ≤ tailCost b N := by
    choose! f hf hg hu hw using fun p hp => link p (ht hp)
    have inj : Set.InjOn f ↑T := fun p hp t ht e =>
      (hg p hp).symm.trans (by rw [e,hg t ht])
    have sub : T.image f ⊆ large N := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨hf p hp,by rw [hg p hp];exact ⟨hu p hp,(mem_filter.mp hp).2⟩⟩
    unfold tailCost
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (price_bounds b _ _).1))
    rw [sum_image inj]
    exact sum_le_sum hw
  rw [chargeOn,Cut87.bill,← sum_sdiff ht]
  linarith only [small,big,tail_bound b hn he,Product86.cutoff_small hn,P13.hpos (above hn)]



end Switch
open V04 (size)
open private Article169.C86N16.split_pair Article169.C86N16.inc from C86N16
variable (b : ℝ)

abbrev prefixRows (N : ℕ) (b : ℝ) := selected N (Set.Iio b)
abbrev volume (b : ℝ) (N : ℕ) := volumeOn (Set.Iio b) N
abbrev charge (N : ℕ) (b : ℝ) := chargeOn N (Set.Iio b)

open C86N05 (W strip strip_mass)
variable {a l h : ℝ} {u : ℕ}

def L : ℝ := 0.104999999999
def R : ℝ := 0.1345
def Y : ℝ := 0.16675
def Uq : ℝ := 0.447500000001
def P : ℝ := 0.2945
def F (y : ℝ) := min 0.178 (y - 0.1165)

lemma side_bounds (hn : threshold ≤ N) (hu : u ∈ anchors N) :
    u ∈ primes N ∧ L ≤ size N u ∧ size N u ≤ R := by
  obtain ⟨hu,hp⟩ := mem_filter.mp hu
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
  have hn0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hu0 : 0 < (u:ℝ) := Nat.cast_pos.mpr hp.pos
  have hl' := log_lt_log (by unfold base; positivity) ((Nat.floor_lt (by unfold base; positivity)).mp hl)
  have hh' := log_le_log hu0 ((Nat.cast_le.mpr hh).trans (Nat.floor_le (by unfold top;positivity)))
  rw [base,log_rpow hn0] at hl'
  rw [top,log_rpow hn0] at hh'
  refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hp⟩,(le_div_iff₀ hL).mpr hl'.le,
    (div_le_iff₀ hL).mpr hh'⟩
  exact Nat.cast_lt (α:=ℝ) |>.mp ((log_lt_log_iff hu0 hn0).mp (by linarith only [hh',hL]))

lemma wnn (N u : ℕ) : 0 ≤ W N u :=
  div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)

def window (N u : ℕ) (l h : ℝ) := (primes N).filter fun q =>
  l ≤ size N q ∧ size N q < h ∧ size N u + 2 * size N q ≤ 1

def last (N u q : ℕ) := (primes N).filter fun r => u*(q*r) ≤ N

def bin (N u : ℕ) (l h : ℝ) := (outer N).filter fun m =>
  u*m ≤ N ∧ l ≤ size N m.minFac ∧ size N m.minFac < h

def due (N m : ℕ) := max 0 (0.178 - ∑ d ∈ m.primeFactors, Base57.pay N d)

private lemma decomp (hn : threshold ≤ N) (hu : u ∈ anchors N) (hm : m ∈ outer N)
    (hle : u*m ≤ N) :
    ∃ q r : ℕ, q = m.minFac ∧ m = q*r ∧ q ∈ primes N ∧ r ∈ last N u q ∧
      Y ≤ size N q ∧ size N u + 2 * size N q ≤ 1 ∧ due N m ≤ F (size N q) := by
  obtain ⟨hm,hsq,hc,hy⟩ := mem_filter.mp hm
  obtain ⟨hm0,hmN⟩ := mem_Icc.mp hm
  obtain ⟨q,r,hqr,he⟩ := Article169.C86N16.split_pair hc
  have hq : q ∈ m.primeFactors := by rw [he];simp
  have hr : r ∈ m.primeFactors := by rw [he];simp
  have pq := Nat.prime_of_mem_primeFactors hq
  have pr := Nat.prime_of_mem_primeFactors hr
  have hmul := Nat.prod_primeFactors_of_squarefree hsq
  rw [he,prod_insert (by simp [hqr.ne]),prod_singleton] at hmul
  have hn' := (mem_filter.mp (side_bounds hn hu).1).2.one_lt
  have ht : m < N := by
    simpa only [one_mul] using (Nat.mul_lt_mul_of_pos_right hn' hm0).trans_le hle
  have hpr {i : ℕ} (hi : i ∈ m.primeFactors) : i ∈ primes N :=
    mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hi)).trans_lt ht),
      Nat.prime_of_mem_primeFactors hi⟩
  refine ⟨q,r,(small_factor pq pr hqr hmul.symm).symm,hmul.symm,hpr hq,
    mem_filter.mpr ⟨hpr hr,by rwa [hmul]⟩,hy _ hq,?_,?_⟩
  · have hL : 0 < log N := by linarith only [Grid80.tall hn]
    have hr' := Article169.C86N16.inc hn pq.pos hqr
    have h0 : 0 < (u:ℝ) := Nat.cast_pos.mpr (anchor_prime hu).pos
    have h1 : 0 < (q:ℝ) := Nat.cast_pos.mpr pq.pos
    have h2 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
    have hx := log_le_log (mul_pos h0 (mul_pos h1 h2))
      (show (u:ℝ) * (q*r) ≤ N by exact_mod_cast (show u*(q*r) ≤ N by rwa [hmul]))
    rw [log_mul h0.ne' (by positivity),log_mul h1.ne' h2.ne'] at hx
    have hx' : size N u + (size N q + size N r) ≤ 1 := by
      unfold size
      rw [←add_div,←add_div,div_le_iff₀ hL,one_mul];exact hx
    linarith only [hx',hr']
  · have h0 := hy q hq
    have h1 := single_le_sum (f:=Base57.pay N) (fun _ _ => BG01.pay_nonneg _ _) hq
    have h2 : 0.2945 - size N q ≤ Base57.pay N q := le_max_right _ _
    unfold due F
    exact max_le (le_min (by norm_num) (by linarith only [h0]))
      (le_min (by linarith only [h1,BG01.pay_nonneg N q]) (by linarith only [h1,h2]))

lemma bin_le (hn : threshold ≤ N) (hu : u ∈ anchors N) (hl : Y ≤ l) (h : ℝ) :
    ∑ m ∈ bin N u l h, due N m ≤
      ∑ q ∈ window N u l h, ((last N u q).card:ℝ) * F (size N q) := by
  let s := bin N u l h
  have hex (m) (hm : m ∈ s) := decomp hn hu (mem_filter.mp hm).1 (mem_filter.mp hm).2.1
  choose! q r eq em hq hr hy ht hd using hex
  have hsub : ∀ m ∈ s, q m ∈ window N u l h := fun m hm =>
    mem_filter.mpr ⟨hq m hm,by rw [eq m hm];exact (mem_filter.mp hm).2.2.1,
      by rw [eq m hm];exact (mem_filter.mp hm).2.2.2,ht m hm⟩
  rw [← sum_fiberwise_of_maps_to hsub]
  refine sum_le_sum fun t ht => ?_
  let z := s.filter fun m => q m = t
  have ec (m) (hm : m ∈ z) : m = t * r m := by
    obtain ⟨hm,h⟩ := mem_filter.mp hm
    exact (em m hm).trans (by rw [h])
  have hcard : z.card ≤ (last N u t).card := by
    have hinj : Set.InjOn r ↑z := fun x hx y hy h =>
      (ec x hx).trans (by rw [h,←ec y hy])
    rw [←card_image_of_injOn hinj]
    refine card_le_card (image_subset_iff.mpr fun m hm => ?_)
    rw [← (mem_filter.mp hm).2]
    exact hr m (mem_filter.mp hm).1
  refine (sum_le_sum (g:=fun _ => F (size N t)) (fun m hm => ?_)).trans ?_
  · exact (hd m (mem_filter.mp hm).1).trans_eq (by rw [(mem_filter.mp hm).2])
  rw [sum_const,nsmul_eq_mul]
  have h0 : 0.16675 ≤ size N t := hl.trans (mem_filter.mp ht).2.1
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (le_min (by norm_num) (by linarith only [h0]))


def rising (x y : ℝ) := 3.37 + 43.2 * (R-x) + 39 * (y-Y)
def falling (x y : ℝ) := 7.076 + 54.1 * (R-x) + 6 * (Uq-y)

private lemma chord {x y A B f : ℝ} (hx : L ≤ x) (hx' : x ≤ R)
    (hy : 0 ≤ y) (hy' : y ≤ Uq) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : f ≤ (A+B*(R-L))*L*y*(1-L-y)) (hr : f ≤ A*R*y*(1-R-y)) :
    f ≤ (A+B*(R-x))*x*y*(1-x-y) := by
  have hz : 0 ≤ 1-L-R-y := by unfold L R;unfold Uq at hy';linarith only [hy']
  have ht := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'))
    (mul_nonneg hy (show 0 ≤ A+B*(R-x)+B*(1-L-R-y) from
      add_nonneg (add_nonneg ha (mul_nonneg hb (sub_nonneg.mpr hx'))) (mul_nonneg hb hz)))
  apply le_of_mul_le_mul_left _ (show 0 < R-L by norm_num [R,L])
  linarith only [mul_nonneg (show 0 ≤ R-L by norm_num [R,L]) ht,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx)]

theorem low_plane {x y : ℝ} (hx : L ≤ x) (hx' : x ≤ R) (hy : Y ≤ y) (hy' : y ≤ P) :
    1.00002 * F y ≤ rising x y * x * y * (1-x-y) := by
  have h0 : 0 ≤ y-Y := sub_nonneg.mpr hy
  have h1 : y ≤ Uq := hy'.trans (by norm_num [P,Uq])
  rw [F,min_eq_right (by unfold P at hy';linarith only [hy'])]
  unfold rising
  rw [add_right_comm]
  refine chord hx hx' ((show 0 ≤ Y by norm_num [Y]).trans hy) h1 (by positivity) (by norm_num) ?_ ?_
  · unfold L R Y
    unfold Y at hy
    unfold P at hy'
    linarith only [hy,hy',sq_nonneg (y-0.25851),
      mul_nonneg (sub_nonneg.mpr hy') (sq_nonneg (y-0.25851))]
  · unfold R Y
    unfold Y at hy
    unfold P at hy'
    linarith only [hy,hy',sq_nonneg (y-0.20272),
      mul_nonneg (sub_nonneg.mpr hy') (sq_nonneg (y-0.20272))]

theorem high_plane {x y : ℝ} (hx : L ≤ x) (hx' : x ≤ R) (hy : P ≤ y) (hy' : y ≤ Uq) :
    1.00002 * F y ≤ falling x y * x * y * (1-x-y) := by
  have h0 : 0 ≤ Uq-y := sub_nonneg.mpr hy'
  rw [F,min_eq_left (by unfold P at hy;linarith only [hy])]
  unfold falling
  rw [add_right_comm]
  refine chord hx hx' ((show 0 ≤ P by norm_num [P]).trans hy) hy' (by positivity) (by norm_num) ?_ ?_
  all_goals
    unfold Uq at hy' ⊢
    unfold P at hy
    simp only [L,R]
    have ht := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')
    linarith only [hy,hy',ht,mul_nonneg ht (sub_nonneg.mpr hy')]

private lemma last_le (hn : threshold ≤ N) (hu : u ∈ anchors N) (hq : q ∈ window N u l h)
    {G : ℝ} (hl : Y ≤ l) (hw : 1.00002 * F (size N q) ≤
      G * size N u * size N q * (1-size N u-size N q)) :
    ((last N u q).card:ℝ) * F (size N q) ≤
      W N u * (W N q * G) * ((N:ℝ)/log N) := by
  have hx := (side_bounds hn hu).2
  obtain ⟨hq,hy,_,hxy⟩ := mem_filter.mp hq
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hp' : 0 < (u:ℝ) := Nat.cast_pos.mpr (anchor_prime hu).pos
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hq).2.pos
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  let X := (N:ℝ) / ((u:ℝ)*q)
  have h0 : 0 < X := by unfold X; positivity
  have e : log X = (1-size N u-size N q)*log N := by
    unfold X
    rw [log_div hp.ne' (by positivity),log_mul hp'.ne' hq'.ne']
    unfold size
    field_simp
    ring
  have hz : 0.4 ≤ 1-size N u-size N q := by
    have h := hx.2
    unfold R at h
    linarith only [h,hxy]
  have hx1 : 10^38 ≤ log X := by
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right hz hL.le,Grid80.tall hn]
  have hcount := A86N16.prime_count (x:=X)
    (by linarith only [hx1,log_le_sub_one_of_pos h0]) hx1 (last N u q) (by
      intro r hr
      obtain ⟨h1,h2⟩ := mem_filter.mp hr
      refine ⟨(mem_filter.mp h1).2,(le_div_iff₀ (mul_pos hp' hq')).mpr ?_⟩
      rw [mul_comm,mul_assoc]
      exact_mod_cast h2)
  have hF : 0 ≤ F (size N q) :=
    le_min (by norm_num) (by unfold Y at hl;linarith only [hy,hl])
  apply le_of_mul_le_mul_right _ (show 0 < log X by linarith only [hx1])
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hcount hF).trans ?_
  rw [mul_right_comm (1.00002:ℝ),mul_assoc (1.00002:ℝ)]
  rw [show 1.00002 * (F (size N q) * X) = 1.00002 * F (size N q) * X by ring]
  refine (mul_le_mul_of_nonneg_right hw h0.le).trans_eq ?_
  rw [e]
  unfold X W
  field_simp


def len (l h : ℝ) := h-l+1/10^14

def InBand (N : ℕ) (S : Finset ℕ) (l h : ℝ) :=
  ∀ i ∈ S, i ∈ primes N ∧ l ≤ size N i ∧ size N i ≤ h

variable {S : Finset ℕ}

lemma W_le (hn : threshold ≤ N) (hl : 0.10 ≤ l) (hlh : l ≤ h) (hs : InBand N S l h) :
    ∑ i ∈ S, W N i ≤ len l h := by
  exact (sum_le_sum_of_subset_of_nonneg (f:=W N) (show S ⊆ strip N l h from
    fun i hi => mem_filter.mpr (hs i hi)) (fun _ _ _ => wnn _ _)).trans (strip_mass hn hl hlh)

lemma down (hn : threshold ≤ N) (hl : 0.10 ≤ l) (hlh : l ≤ h) (hs : InBand N S l h) :
    ∑ i ∈ S, W N i * (h-size N i) ≤ (len l h)^2/2 := by
  induction S using Finset.strongInductionOn generalizing h with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; positivity
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (size N) hne
    obtain ⟨_,hp1,hp2⟩ := hs p hp
    have hs' : InBand N S l (size N p) :=
      fun i hi => ⟨(hs i hi).1,(hs i hi).2.1,hmax i hi⟩
    have hi := ih (S.erase p) (erase_ssubset hp) hp1 (fun i h => hs' i (mem_of_mem_erase h))
    have eq : ∑ i ∈ S, W N i * (h-size N i) =
        ∑ i ∈ S.erase p, W N i * (size N p-size N i) + (∑ i ∈ S, W N i) * (h-size N p) := by
      rw [sum_mul,← add_sum_erase S (fun i => W N i * (h-size N i)) hp,
        ← add_sum_erase S (fun i => W N i * (h-size N p)) hp,add_left_comm]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq]
    refine (add_le_add hi (mul_le_mul_of_nonneg_right (W_le hn hl hp1 hs')
      (sub_nonneg.mpr hp2))).trans ?_
    unfold len
    linarith only [sq_nonneg (h-size N p)]

lemma up (hn : threshold ≤ N) (hl : 0.10 ≤ l) (hlh : l ≤ h) (hs : InBand N S l h) :
    ∑ i ∈ S, W N i * (size N i-l) ≤ (len l h)^2/2 := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; positivity
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image (size N) hne
    obtain ⟨_,hp1,hp2⟩ := hs p hp
    have hs' : InBand N S (size N p) h :=
      fun i hi => ⟨(hs i hi).1,hmin i hi,(hs i hi).2.2⟩
    have hi := ih (S.erase p) (erase_ssubset hp) (hl.trans hp1) hp2
      (fun i hx => hs' i (mem_of_mem_erase hx))
    have eq : ∑ i ∈ S, W N i * (size N i-l) =
        ∑ i ∈ S.erase p, W N i * (size N i-size N p) + (∑ i ∈ S, W N i) * (size N p-l) := by
      rw [sum_mul,← add_sum_erase S (fun i => W N i * (size N i-l)) hp,
        ← add_sum_erase S (fun i => W N i * (size N p-l)) hp,add_left_comm]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq]
    refine (add_le_add hi (mul_le_mul_of_nonneg_right (W_le hn (hl.trans hp1) hp2 hs')
      (sub_nonneg.mpr hp1))).trans ?_
    unfold len
    linarith only [sq_nonneg (size N p-l)]

def rate (N u : ℕ) (l h : ℝ) (g : ℝ → ℝ → ℝ) :=
  ∑ q ∈ window N u l h, W N q * g (size N u) (size N q)

lemma band_window (N u : ℕ) (l h : ℝ) : InBand N (window N u l h) l h := by
  intro q hq
  obtain ⟨hq,ha,hb,_⟩ := mem_filter.mp hq
  exact ⟨hq,ha,hb.le⟩

lemma low_rate (hn : threshold ≤ N) (hu : u ∈ anchors N) (hy : Y ≤ h) :
    rate N u Y h rising ≤
      (3.37 + 43.2 * (R-size N u)) * len Y h + 39 * (len Y h)^2/2 := by
  have hb := band_window N u Y h
  have ht := up hn (by norm_num [Y] : 0.10 ≤ Y) hy hb
  have hm := W_le hn (by norm_num [Y] : 0.10 ≤ Y) hy hb
  have hx := (side_bounds hn hu).2.2
  have e : rate N u Y h rising =
      (3.37 + 43.2 * (R-size N u)) * (∑ q ∈ window N u Y h,W N q) +
      39 * ∑ q ∈ window N u Y h, W N q * (size N q-Y) := by
    rw [rate,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun q _ => by unfold rising;ring
  linarith only [e,ht,mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 3.37+43.2*(R-size N u) by linarith only [hx])]

lemma high_rate (hn : threshold ≤ N) (hu : u ∈ anchors N) :
    rate N u P Uq falling ≤
      7.076 * len P ((1-size N u)/2) + 54.1 * (R-size N u) * len P Uq +
        6 * (len P Uq)^2/2 := by
  have hb := band_window N u P Uq
  have ht := down hn (by norm_num [P] : 0.10 ≤ P) (by norm_num [P,Uq] : P ≤ Uq) hb
  have hm := W_le hn (by norm_num [P] : 0.10 ≤ P) (by norm_num [P,Uq] : P ≤ Uq) hb
  have hx := (side_bounds hn hu).2.2
  have hb' : InBand N (window N u P Uq) P ((1-size N u)/2) := by
    intro q hq
    have hv := (mem_filter.mp hq).2.2.2
    exact ⟨(hb q hq).1,(hb q hq).2.1,by linarith only [hv]⟩
  have hn' := W_le hn (by norm_num [P] : 0.10 ≤ P)
    (show P ≤ (1-size N u)/2 by unfold P;unfold R at hx;linarith only [hx]) hb'
  have e : rate N u P Uq falling =
      (7.076 + 54.1 * (R-size N u)) * (∑ q ∈ window N u P Uq,W N q) +
      6 * ∑ q ∈ window N u P Uq, W N q * (Uq-size N q) := by
    rw [rate,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun q _ => by unfold falling;ring
  linarith only [e,ht,hn',mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx)]

def area (N : ℕ) (l h : ℝ) (g : ℝ → ℝ → ℝ) :=
  ∑ u ∈ anchors N, W N u * rate N u l h g

lemma volume_sub (N : ℕ) (hlh : l ≤ h) :
    volume h N - volume l N = ∑ u ∈ anchors N, ∑ m ∈ bin N u l h, due N m := by
  simp only [volume,volumeOn]
  rw [←sum_sub_distrib,region,sum_filter,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [bin,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  simp only [price,due,Set.mem_Iio]
  by_cases e : u*m ≤ N
  · by_cases el : size N m.minFac < l
    · simp [e,el,el.trans_le hlh,el.not_ge]
    simp [e,el,le_of_not_gt el]
  simp [e]

lemma volume_start (hn : threshold ≤ N) : volume Y N = 0 := by
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨hu,hm⟩ := mem_product.mp hx
  obtain ⟨q,r,eq,_,_,_,hy,_⟩ := decomp hn hu hm h
  rw [price,Set.mem_Iio,←eq,ite_eq_right hy.not_gt]

theorem volume_area (hn : threshold ≤ N) (hl : Y ≤ l) (hlh : l ≤ h)
    {g : ℝ → ℝ → ℝ} (hg : ∀ x y, L ≤ x → x ≤ R → l ≤ y → y ≤ h →
      1.00002 * F y ≤ g x y * x * y * (1-x-y)) :
    volume h N - volume l N ≤ area N l h g * ((N:ℝ)/log N) := by
  rw [volume_sub N hlh,area,sum_mul]
  refine sum_le_sum fun u hu => (bin_le hn hu hl h).trans ?_
  rw [rate,mul_sum,sum_mul]
  obtain ⟨_,hx,hx'⟩ := side_bounds hn hu
  exact sum_le_sum fun q hq => last_le hn hu hq hl
    (hg _ _ hx hx' (band_window N u l h q hq).2.1 (band_window N u l h q hq).2.2)

def lowArea (b : ℝ) :=
  (3.37 * len Y b + 39 * (len Y b)^2/2) * len L R +
    (43.2 * len Y b) * ((len L R)^2/2)

def highArea :=
  (7.076 * len P ((1-R)/2) + 6*(len P Uq)^2/2) * len L R +
    (7.076/2 + 54.1 * len P Uq) * ((len L R)^2/2)

lemma area_anchors (hn : threshold ≤ N) {f : ℕ → ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ u ∈ anchors N, f u ≤ A+B*(R-size N u)) :
    (∑ u ∈ anchors N, W N u * f u) ≤ A * len L R + B * ((len L R)^2/2) := by
  have hs : InBand N (anchors N) L R := fun _ h => side_bounds hn h
  have h1 := W_le hn (by norm_num [L] : 0.10 ≤ L) (by norm_num [L,R] : L ≤ R) hs
  have h2 := down hn (by norm_num [L] : 0.10 ≤ L) (by norm_num [L,R] : L ≤ R) hs
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun u hu => (mul_le_mul_of_nonneg_left (hf u hu) (wnn N u)).trans_eq (by ring)

theorem low_volume (hn : threshold ≤ N) (hy : Y ≤ h) (hp : h ≤ P) :
    volume h N ≤ lowArea h * ((N:ℝ)/log N) := by
  have hv := volume_area hn (le_refl Y) hy (g:=rising)
    (fun _ _ hx hx' h1 h2 => low_plane hx hx' h1 (h2.trans hp))
  rw [volume_start hn,sub_zero] at hv
  refine hv.trans (mul_le_mul_of_nonneg_right ?_
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
  have hh : 0 ≤ len Y h := by unfold len;linarith only [hy]
  unfold area lowArea
  refine area_anchors hn (by positivity) (by positivity) (fun u hu => ?_)
  linarith only [low_rate hn hu hy]

theorem high_volume (hn : threshold ≤ N) :
    volume Uq N - volume P N ≤ highArea * ((N:ℝ)/log N) := by
  have hv := volume_area hn (by norm_num [Y,P] : Y ≤ P) (by norm_num [P,Uq] : P ≤ Uq)
    (g:=falling) (fun _ _ => high_plane)
  refine hv.trans (mul_le_mul_of_nonneg_right ?_
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
  unfold area highArea
  refine area_anchors hn (by norm_num [len,P,R,Uq]) (by norm_num [len,P,Uq]) fun u hu => ?_
  refine (high_rate hn hu).trans_eq ?_
  unfold len
  ring

private lemma transfer_charge (b : Set ℝ) (hn : threshold ≤ N) (he : Even N) {v : ℝ}
    (hvol : volumeOn b N ≤ v * ((N:ℝ)/log N)) :
    chargeOn N b ≤ (8.001617522 * v + 1/10^22) * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine (actual b hn he).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hvol (show 0 ≤ 8.001617522 * CN N / log N by positivity)) le_rfl).trans_eq ?_)
  rw [H]
  ring

theorem prefix_bound (hn : threshold ≤ N) (he : Even N) (h1 : Y ≤ b) (h2 : b ≤ P) :
    charge N b ≤ (8.001617522 * lowArea b + 1/10^22) * H N :=
  transfer_charge (Set.Iio b) hn he (low_volume hn h1 h2)

theorem below222 (hn : threshold ≤ N) (he : Even N) :
    charge N 0.222 ≤ 0.066311179 * H N := by
  refine (prefix_bound _ hn he (by norm_num [Y] : Y ≤ 0.222) (by norm_num [P])).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num [lowArea,len,Y,L,R]) (P13.hpos (above hn)).le

theorem below2945 (hn : threshold ≤ N) (he : Even N) :
    charge N 0.2945 ≤ 0.195957614 * H N := by
  refine (prefix_bound _ hn he (by norm_num [Y] : Y ≤ 0.2945) (by norm_num [P])).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num [lowArea,len,Y,L,R]) (P13.hpos (above hn)).le

lemma entire (hn : threshold ≤ N) : prefixRows N Uq = solo N := by
  have e : prefixRows N Uq = solo N := by
    refine filter_true_of_mem fun p hp => ?_
    obtain ⟨a,q,r,hx,_,hq,_,_,_⟩ := signature hn hp
    obtain ⟨hi,hj⟩ := C86N16.cell_mem.mp hx
    have hs := C86N16.sum_lt hn hi hj
    have hq' := (mem_product.mp (mem_filter.mp hj).1).1
    have hqr := Article169.C86N16.inc hn (mem_filter.mp hq').2.pos (mem_filter.mp hj).2.2.1
    have ha : 0.105 ≤ size N a := by
      have h := (mem_filter.mp hi).2
      change (_ ∨ _) ∧ (if (1:ℕ) = 1 then a ≠ 1 else _) at h
      exact (h.1.resolve_left (by simpa using h.2)).1
    change size N a + size N 1 + size N q + size N r < 1 at hs
    change size N q < size N r at hqr
    rw [Set.mem_Iio,←hq,Uq]
    linarith only [hs,hqr,ha,show size N 1 = 0 by simp [size]]
  exact e

theorem solo_bound (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (solo N) ≤ 0.484588 * H N := by
  have e := entire hn
  have hv : volume Uq N ≤ (lowArea P + highArea) * ((N:ℝ)/log N) := by
    linarith only [high_volume hn,low_volume hn (by norm_num [P,Y] : Y ≤ P) le_rfl]
  rw [← e]
  refine (transfer_charge (Set.Iio Uq) hn he hv).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num [lowArea,highArea,len,Y,L,R,P,Uq]) (P13.hpos (above hn)).le


lemma volume_interval (N : ℕ) (hlh : l ≤ h) :
    volumeOn (Set.Ico l h) N = volume h N - volume l N := by
  simp only [volume,volumeOn]
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [price,Set.mem_Iio,Set.mem_Ico]
  by_cases e : size N x.2.minFac < l
  · simp [e,e.trans_le hlh,e.not_ge]
  simp [e,le_of_not_gt e]


def T : ℝ := 0.36
def upperPlane (x y : ℝ) := 7.076 + 47.14 * (R-x) + 3.85 * (Uq-y)

theorem upper_valid {x y : ℝ} (hx : L ≤ x) (hx' : x ≤ R) (hy : T ≤ y) (hy' : y ≤ Uq) :
    1.00002 * F y ≤ upperPlane x y * x * y * (1-x-y) := by
  have h0 : 0 ≤ Uq-y := sub_nonneg.mpr hy'
  rw [F,min_eq_left (by unfold T at hy;linarith only [hy])]
  unfold upperPlane
  rw [add_right_comm]
  refine chord hx hx' ((show 0 ≤ T by norm_num [T]).trans hy) hy' (by positivity) (by norm_num) ?_ ?_
  all_goals
    unfold Uq at hy' ⊢
    unfold T at hy
    simp only [L,R]
    have ht := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')
    linarith only [hy,hy',ht,mul_nonneg ht (sub_nonneg.mpr hy')]

lemma upper_rate (hn : threshold ≤ N) (hu : u ∈ anchors N) :
    rate N u T Uq upperPlane ≤
      7.076 * len T ((1-size N u)/2) + 47.14 * (R-size N u) * len T Uq +
        3.85 * (len T Uq)^2/2 := by
  have hb := band_window N u T Uq
  have ht := down hn (by norm_num [T] : 0.10 ≤ T) (by norm_num [T,Uq] : T ≤ Uq) hb
  have hm := W_le hn (by norm_num [T] : 0.10 ≤ T) (by norm_num [T,Uq] : T ≤ Uq) hb
  have hx := (side_bounds hn hu).2.2
  have hb' : InBand N (window N u T Uq) T ((1-size N u)/2) := by
    intro q hq
    have hv := (mem_filter.mp hq).2.2.2
    exact ⟨(hb q hq).1,(hb q hq).2.1,by linarith only [hv]⟩
  have hn' := W_le hn (by norm_num [T] : 0.10 ≤ T)
    (show T ≤ (1-size N u)/2 by unfold T;unfold R at hx;linarith only [hx]) hb'
  have e : rate N u T Uq upperPlane =
      (7.076 + 47.14 * (R-size N u)) * (∑ q ∈ window N u T Uq,W N q) +
      3.85 * ∑ q ∈ window N u T Uq, W N q * (Uq-size N q) := by
    rw [rate,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun q _ => by unfold upperPlane;ring
  linarith only [e,ht,hn',mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx)]

def upperArea :=
  (7.076 * len T ((1-R)/2) + 3.85*(len T Uq)^2/2) * len L R +
    (7.076/2 + 47.14 * len T Uq) * ((len L R)^2/2)

theorem upper_volume (hn : threshold ≤ N) :
    volume Uq N - volume T N ≤ upperArea * ((N:ℝ)/log N) := by
  have hv := volume_area hn (by norm_num [Y,T] : Y ≤ T) (by norm_num [T,Uq] : T ≤ Uq)
    (g:=upperPlane) (fun _ _ => upper_valid)
  refine hv.trans (mul_le_mul_of_nonneg_right ?_
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
  unfold area upperArea
  refine area_anchors hn (by norm_num [len,T,R,Uq]) (by norm_num [len,T,Uq]) fun u hu => ?_
  refine (upper_rate hn hu).trans_eq ?_
  unfold len
  ring

theorem above360 (hn : threshold ≤ N) (he : Even N) :
    chargeOn N (Set.Ico T Uq) ≤ 0.151670772 * H N := by
  have hv := upper_volume hn
  rw [←volume_interval N (show T ≤ Uq by norm_num [T,Uq])] at hv
  refine (transfer_charge _ hn he hv).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num [upperArea,len,T,L,R,Uq]) (P13.hpos (above hn)).le

lemma mem_selected {s : Set ℝ} : p ∈ selected N s ↔ p ∈ solo N ∧ size N (second N p) ∈ s := by
  unfold selected
  exact mem_filter

def wings (N : ℕ) := prefixRows N 0.222 ∪ selected N (Set.Ico T Uq)
def remainder (N : ℕ) := Panel87.remaining N \ wings N

theorem wings_le (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (wings N) ≤ 0.217981951 * H N := by
  have hd : Disjoint (prefixRows N 0.222) (selected N (Set.Ico T Uq)) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have a : size N (second N p) < 0.222 := (mem_selected.mp hp).2
    have c : T ≤ size N (second N p) := (mem_selected.mp hq).2.1
    unfold T at c
    linarith
  have hu := below222 hn he
  have hv := above360 hn he
  unfold wings Cut87.bill
  rw [sum_union hd]
  change charge N 0.222 + chargeOn N (Set.Ico T Uq) ≤ _
  linarith only [hu,hv]

theorem narrowed (hn : threshold ≤ N) (hp : p ∈ remainder N) (hb : Base60.b N p = 1)
    (hk : (N-p).primeFactorsList.length = 3) :
    0.222 ≤ size N (second N p) ∧ size N (second N p) < 0.36 := by
  obtain ⟨hr,hno⟩ := mem_sdiff.mp hp
  obtain ⟨hl,hu,_⟩ := Panel87.shape hn hr
  have hs : p ∈ solo N := mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,hk⟩
  have ht : p ∈ prefixRows N Uq := by rw [entire hn];exact hs
  exact ⟨le_of_not_gt (fun e => hno (mem_union_left _ (mem_selected.mpr ⟨hs,e⟩))),
    lt_of_not_ge (fun e => hno (mem_union_right _ (mem_selected.mpr ⟨hs,e,(mem_selected.mp ht).2⟩)))⟩

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.002837808868324178 * H N + Panel87.credit N <
      Cut87.bill N (remainder N) + 0.178 * Close86.gap N := by
  have hs : wings N ⊆ B86N11.thin N := by
    intro p hp
    rcases mem_union.mp hp with h|h <;> exact (mem_filter.mp (mem_selected.mp h).1).1
  unfold remainder
  linarith only [Cut87.cut N (Panel87.remaining N) (wings N) hs,wings_le hn he,Panel87.bound hn he]

def middlePlane (x y : ℝ) := 7.273 + 51.85 * (R-x) + 12 * (T-y)
def middleArea :=
  (7.273 * len P T + 12*(len P T)^2/2) * len L R +
    (51.85 * len P T) * ((len L R)^2/2)

theorem middle_valid {x y : ℝ} (hx : L ≤ x) (hx' : x ≤ R) (hy : P ≤ y) (hy' : y ≤ T) :
    1.00002 * F y ≤ middlePlane x y * x * y * (1-x-y) := by
  have h0 : 0 ≤ T-y := sub_nonneg.mpr hy'
  rw [F,min_eq_left (by unfold P at hy;linarith only [hy])]
  unfold middlePlane
  rw [add_right_comm]
  refine chord hx hx' ((show 0 ≤ P by norm_num [P]).trans hy) (hy'.trans (by norm_num [T,Uq])) (by positivity) (by norm_num) ?_ ?_
  all_goals
    unfold T at hy' ⊢
    unfold P at hy
    simp only [L,R]
    have ht := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')
    linarith only [hy,hy',ht,mul_nonneg ht (sub_nonneg.mpr hy')]

lemma middle_rate (hn : threshold ≤ N) (hu : u ∈ anchors N) :
    rate N u P T middlePlane ≤
      7.273 * len P T + 51.85 * (R-size N u) * len P T +
        12 * (len P T)^2/2 := by
  have hb := band_window N u P T
  have ht := down hn (by norm_num [P] : 0.10 ≤ P) (by norm_num [P,T] : P ≤ T) hb
  have hm := W_le hn (by norm_num [P] : 0.10 ≤ P) (by norm_num [P,T] : P ≤ T) hb
  have hx := (side_bounds hn hu).2.2
  have e : rate N u P T middlePlane =
      (7.273 + 51.85 * (R-size N u)) * (∑ q ∈ window N u P T,W N q) +
      12 * ∑ q ∈ window N u P T, W N q * (T-size N q) := by
    rw [rate,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun q _ => by unfold middlePlane;ring
  linarith only [e,ht,hm,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx)]

theorem middle_volume (hn : threshold ≤ N) :
    volume T N - volume P N ≤ middleArea * ((N:ℝ)/log N) := by
  have hv := volume_area hn (by norm_num [Y,P] : Y ≤ P) (by norm_num [P,T] : P ≤ T)
    (g:=middlePlane) (fun _ _ => middle_valid)
  refine hv.trans (mul_le_mul_of_nonneg_right ?_
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
  unfold area middleArea
  refine area_anchors hn (by norm_num [len,P,R,T]) (by norm_num [len,P,T]) fun u hu => ?_
  refine (middle_rate hn hu).trans_eq ?_
  unfold len
  ring

theorem middle (hn : threshold ≤ N) (he : Even N) :
    chargeOn N (Set.Ico P T) ≤ 0.130349464 * H N := by
  have hv := middle_volume hn
  rw [←volume_interval N (show P ≤ T by norm_num [P,T])] at hv
  refine (transfer_charge _ hn he hv).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num [middleArea,len,P,T,L,R]) (P13.hpos (above hn)).le

theorem solo_sharp (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (solo N) ≤ 0.477977850 * H N := by
  have hv : volume Uq N ≤ (lowArea P + middleArea + upperArea) * ((N:ℝ)/log N) := by
    linarith only [upper_volume hn,middle_volume hn,low_volume hn (by norm_num [P,Y] : Y ≤ P) le_rfl]
  rw [← entire hn]
  refine (transfer_charge (Set.Iio Uq) hn he hv).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num [lowArea,middleArea,upperArea,len,Y,L,R,P,T,Uq]) (P13.hpos (above hn)).le

#print axioms middle
#print axioms solo_sharp
#print axioms actual
#print axioms below222
#print axioms below2945
#print axioms solo_bound
#print axioms above360
#print axioms wings_le
#print axioms narrowed
#print axioms panel
end Article169.A88N16
