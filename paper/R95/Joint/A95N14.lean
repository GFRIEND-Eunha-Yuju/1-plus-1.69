import Square94

/-! Angular restriction of the R94 two-prime obstruction. Use the same
sieve rectangle in either orientation of the decomposition of N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000
open scoped Classical
namespace Article169.A95N14
open Finset Real Annulus94
open A76N09 (z)
open A86N05 (kernel primitive)
open A88N05 (region)
open A93N11 (outer)
open private Article169.Ceiling94.abel Article169.Ceiling94.mass from Ceiling94
open private Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
local notation "ω" => Article169.BE13.w
variable {N : ℕ}


def slice (N : ℕ) := (small N).filter fun r ↦ 0.4 < z N r
def box (N : ℕ) := region (slice N) (outer N) N
def partners (N r : ℕ) := (outer N).filter fun q ↦ r*q ≤ N

theorem area (N : ℕ) :
    ((box N).card:ℝ) = ∑ r ∈ slice N, ((partners N r).card:ℝ) := by
  have h : ∑ r ∈ slice N, ((region {r} (outer N) N).card:ℝ) = ((box N).card:ℝ) := by
    simpa [box] using Clip94.fibers N (slice N) (outer N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (outer N) N = ({r} : Finset ℕ) ×ˢ partners N r := by
    ext x
    simp only [region,partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem partners_bound (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ small N)
    (hz : z N r ≤ 0.5) :
    ((partners N r).card:ℝ) ≤
      ((1 + 5/log N) * ((N:ℝ)/log N)) * (ω N r * kernel (z N r)) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hn' : 0 < (N:ℝ) := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hr' := (Wide94.facts hn hr).1
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hlr : 0 < log r := log_pos (by exact_mod_cast hr'.one_lt)
  have hlog : log ((N:ℝ)/r) = log N - log r := log_div hn'.ne' hr0.ne'
  have hxN : log N / 2 ≤ log ((N:ℝ)/r) := by
    rw [hlog]; linarith only [(div_le_iff₀ hL).mp hz]
  have hp := A86N05.prime_row hn (s := partners N r) (by positivity) hxN (fun q hq => by
    obtain ⟨hqo,h⟩ := mem_filter.mp hq
    obtain ⟨_,pq,hcut⟩ := mem_filter.mp hqo
    have hqn : q < N := lt_of_lt_of_le
      (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr'.one_lt pq.pos) h
    have hlog := log_lt_log (rpow_pos_of_pos hn' _) hcut
    rw [log_rpow hn'] at hlog
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,pq⟩,hlog⟩,(le_div_iff₀ hr0).mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h)
  have hp' := (le_div_iff₀ (by linarith only [hL,hxN] : 0 < log ((N:ℝ)/r))).mpr hp
  refine hp'.trans (le_of_eq ?_)
  have hc : 0 < log N - log r := by linarith only [hL,hxN,hlog]
  rw [hlog]
  unfold Article169.BE13.w kernel z
  rw [show 1 - log r / log N = (log N - log r)/log N by field_simp]
  field_simp

theorem endpoint : primitive 0.41175 - primitive 0.4 ≤ 0.048729449558443 := by
  have h := Real.sum_range_sub_log_div_le (x:=((3*1647:ℝ)-2*2353)/(3*1647+2*2353))
    (by norm_num) 6
  norm_num [sum_range_succ] at h
  have heq : primitive 0.41175 - primitive 0.4 = log ((3*1647:ℝ)/(2*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (0.4:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem weighted (hn : threshold ≤ N) :
    (∑ p ∈ slice N, ω N p * kernel (z N p)) ≤ 0.048729449558444 := by
  have h := Article169.Ceiling94.abel hn (filter_subset _ _ : slice N ⊆ small N) (by norm_num : (1:ℝ)/6 ≤ 0.4) (by norm_num : (0.4:ℝ) ≤ 0.41175)
    (by norm_num) (fun _ h ↦ (mem_filter.mp h).2) (fun _ h ↦ (Wide94.facts hn (mem_filter.mp h).1).2.2)
  have he := mul_nonneg (sub_nonneg.mpr (Article169.Ceiling94.mass hn (filter_subset _ _ : slice N ⊆ small N) (by norm_num : (1:ℝ)/6 ≤ 0.4)
    (by norm_num : (0.4:ℝ) ≤ 0.41175) (fun _ h ↦ (mem_filter.mp h).2)
    (fun _ h ↦ (Wide94.facts hn (mem_filter.mp h).1).2.2))) (by norm_num [kernel] : 0 ≤ kernel 0.41175)
  have hd : 10/log N * kernel 0.4 ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (log_pos (Article169.BG06.large hn))]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  unfold slice
  linarith only [h,he,hd,endpoint]

theorem volume (hn : threshold ≤ N) :
    ((box N).card:ℝ) ≤ 0.048729449558445 * ((N:ℝ)/log N) := by
  have hv : 5/log N ≤ 5/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have h := sum_le_sum (s:=slice N) fun r hr ↦
    partners_bound hn (mem_filter.mp hr).1 ((Wide94.facts hn (mem_filter.mp hr).1).2.2.trans (by norm_num))
  rw [← mul_sum,← area,mul_right_comm] at h
  have hl := log_natCast_nonneg N
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (weighted hn) (by positivity : (0:ℝ) ≤ 1 + 5/log N)).trans ?_
  linarith only [hv]

open A94N19 (tight)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

def selected (N : ℕ) := (box N).filter (A94N19.screened N)

def gross (N : ℕ) := ∑ x ∈ box N, pay N true x
def refund (N : ℕ) := gross N - ((selected N).card:ℝ)

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N := by
  unfold refund gross selected
  rw [sub_nonneg,← sum_boole]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn hx).2
  by_cases hs : A94N19.screened N x
  · rw [ite_eq_left hs]
    exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact hs.2.2)
  rw [ite_eq_right hs]
  exact B90N03.test_nn N x

theorem gross_le (hn : threshold ≤ N) (he : Even N) :
    gross N < 0.38983559646757 * H N := by
  have hm := A90N09.Joint.mass_bound hn he
  have hv := volume hn
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (Article169.BG06.large hn)
  have hp := div_pos hc hl
  have h : (A90N09.Joint.mass N + epsilon N) ≤ 8.000000000000000016 * (CN N / log N) := by
    unfold epsilon
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hf := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (box N).card)).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [show 8.000000000000000016 * (CN N / log N) * (0.048729449558445 * ((N:ℝ)/log N))
    = 8.000000000000000016 * 0.048729449558445 * H N by unfold H; ring] at hf
  have ha := (abs_le.mp (upper_approx (S:=slice N) (T:=outer N) hn he ((filter_subset _ _).trans (filter_subset _ _))
    (outer_sub hn) (A88N05.band_above hn (by norm_num)))).2
  unfold gross box
  unfold box at hf
  linarith only [hf,ha,P13.hpos (above hn)]


/-- Every prime divisor is above the angular cutoff. -/
def high (N m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → (N:ℝ)^(0.4:ℝ) < (p:ℝ)

def right (N : ℕ) := (Square94.rest N).filter fun m ↦ high N (N-m)

theorem high_z (hn : threshold ≤ N) {p : ℕ} (h : (N:ℝ)^(0.4:ℝ) < (p:ℝ)) :
    0.4 < z N p := by
  have hn' := Article169.BG06.large hn
  have hp := zero_lt_one.trans hn'
  have hl := log_lt_log (rpow_pos_of_pos hp _) h
  rw [log_rpow hp] at hl
  exact (lt_div_iff₀ (log_pos hn')).mpr hl

theorem right_cover (hn : threshold ≤ N) :
    right N ⊆ (selected N).image (rem N) ∪ (Ceiling94.short N).image (rem N) := by
  intro m hm
  obtain ⟨hs,h⟩ := mem_filter.mp hm
  rcases mem_union.mp (Ceiling94.cover N (mem_filter.mp hs).1) with hw|ht
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hb,hscr⟩ := mem_filter.mp hx
    obtain ⟨hprod,hN⟩ := mem_filter.mp hb
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    unfold rem at h
    rw [Nat.sub_sub_self hN] at h
    have hz := high_z hn (h x.1 (Wide94.facts hn hr).1 (dvd_mul_right _ _))
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hz⟩,Cover94.tall_sub hn hq⟩,hN⟩,hscr⟩,rfl⟩)
  exact mem_union_right _ ht

theorem right_bound (hn : threshold ≤ N) (he : Even N) :
    ((right N).card:ℝ) + refund N < 0.39029845810002 * H N := by
  have h := (card_le_card (right_cover hn)).trans (card_union_le _ _)
  have hw : ((selected N).image (rem N)).card ≤ (selected N).card := card_image_le
  have hd := Ceiling94.doubled N
  have ha : 2 * (right N).card ≤ 2 * (selected N).card + (tight N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hc
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (A94N19.tight_sub hn))
  have h₂ := (Shell93.interval hn he).2
  unfold refund
  linarith only [hc,h₁,h₂,gross_le hn he,P13.hpos (above hn)]

def both (N : ℕ) := (Square94.part N 2).filter fun m ↦ high N m ∧ high N (N-m)

theorem both_bound (hn : threshold ≤ N) (he : Even N) :
    ((both N).card:ℝ) < 0.39029845810002 * H N := by
  have hs : both N ⊆ right N := fun _ hm ↦ mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2.2⟩
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs),right_bound hn he,refund_nn hn]


open Square94 (part)
open A90N09.Joint (cutPrimes)

theorem screen (hn : threshold ≤ N) {m : ℕ} (hm : m ∈ part N 2) :
    1 < N-m ∧ ¬ (N-m).Prime ∧ ∀ p ∈ cutPrimes N, ¬p ∣ N-m := by
  have ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have hreg : x ∈ region (support N) (support N) N :=
    (mem_union.mp hx).elim
      (fun h ↦ Composite94.wide_sub hn (Distinct94.W_sub N h))
      (fun h ↦ Composite94.shell_sub hn (Distinct94.T_sub N h))
  obtain ⟨hprod,hle⟩ := mem_filter.mp hreg
  obtain ⟨ha,hb⟩ := mem_product.mp hprod
  have pa := (mem_filter.mp ha).2.1
  have pb := (mem_filter.mp hb).2.1
  unfold rem
  rw [Nat.sub_sub_self hle]
  refine ⟨one_lt_mul_of_lt_of_le pa.one_lt pb.one_lt.le,?_,?_⟩
  · intro hp
    have e := (Nat.prime_dvd_prime_iff_eq pa hp).mp (dvd_mul_right _ _)
    have h := Nat.mul_lt_mul_of_pos_left pb.one_lt pa.pos
    rw [mul_one] at h
    exact h.ne e
  intro p hp hd
  obtain ⟨hp,hz,_⟩ := mem_filter.mp hp
  have pp := (mem_filter.mp hp).2
  have hn' := Article169.BG06.large hn
  have hn0 := zero_lt_one.trans hn'
  have hbig : ∀ r ∈ support N, ¬p ∣ r := by
    intro r hr hd'
    obtain ⟨_,pr,hl⟩ := mem_filter.mp hr
    have e := (Nat.prime_dvd_prime_iff_eq pp pr).mp hd'
    rw [← e] at hl
    have hl' := log_lt_log (rpow_pos_of_pos hn0 _) hl
    rw [log_rpow hn0] at hl'
    have hgt : 1/6 < z N p := (lt_div_iff₀ (log_pos hn')).mpr hl'
    have hbad := lt_trans hgt hz
    norm_num at hbad
  exact (pp.dvd_mul.mp hd).elim (hbig _ ha) (hbig _ hb)

theorem factors (hn : threshold ≤ N) {m : ℕ} (hm : m ∈ part N 2) :
    1 < m ∧ m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r*q := by
  obtain ⟨hs,h2⟩ := mem_filter.mp hm
  obtain ⟨hc,hsq⟩ := mem_filter.mp hs
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  obtain ⟨hlt,_,h⟩ := Distinct94.shape hn ha
  have ho := (h.resolve_left hp).1
  have hm0 : m ≠ 0 := by omega
  refine ⟨ho,hlt,?_⟩
  obtain ⟨r,q,eq⟩ := List.length_eq_two.mp h2
  have hprod := Nat.prod_primeFactorsList hm0
  rw [Nat.squarefree_iff_nodup_primeFactorsList hm0,eq] at hsq
  simp [eq] at hprod
  have pr := ((Nat.mem_primeFactorsList hm0).mp (show r ∈ m.primeFactorsList by simp [eq])).1
  have pq := ((Nat.mem_primeFactorsList hm0).mp (show q ∈ m.primeFactorsList by simp [eq])).1
  have hne : r ≠ q := by simpa using hsq
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact ⟨r,q,pr,pq,hl,hprod.symm⟩
  exact ⟨q,r,pq,pr,hl,hprod.symm.trans (mul_comm _ _)⟩


def left (N : ℕ) := (part N 2).filter (high N)
def central (N : ℕ) := (left N).filter fun m ↦
  ∃ r ∈ outer N, ∃ q ∈ outer N, r < q ∧ m = r*q

theorem switched (hn : threshold ≤ N) {r q : ℕ} (hr : r ∈ outer N)
    (hq : q ∈ outer N) (hm : r*q ∈ part N 2) : (r,q) ∈ B89N05.composites N := by
  obtain ⟨hl,hp,h⟩ := screen hn hm
  have hreg : (r,q) ∈ Product85.region N := by
    rw [← A93N11.base_eq hn]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,(factors hn hm).2.1.le⟩
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hreg,fun hs ↦ hp (mem_filter.mp hs).2⟩,hl,?_⟩
  intro p hcut
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hcut
  exact h p (mem_filter.mpr ⟨h₁,h₂.trans (by norm_num),h₃⟩)

theorem central_twice (hn : threshold ≤ N) :
    2 * (central N).card ≤ (B89N05.composites N).card := by
  let f (x : ℕ × ℕ) := (x.1*x.2,decide (x.1 < x.2))
  have hs : central N ×ˢ (univ : Finset Bool) ⊆ (B89N05.composites N).image f := by
    rintro ⟨m,b⟩ h
    obtain ⟨hm,r,hr,q,hq,hl,rfl⟩ := mem_filter.mp (mem_product.mp h).1
    have hm' : r*q ∈ part N 2 := (mem_filter.mp hm).1
    cases b
    · exact mem_image.mpr ⟨(q,r),switched hn hq hr (by rwa [mul_comm]),by simp [f,hl.not_gt,mul_comm]⟩
    exact mem_image.mpr ⟨(r,q),switched hn hr hq hm',by simp [f,hl]⟩
  have h := (card_le_card hs).trans card_image_le
  rwa [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h

theorem central_bound (hn : threshold ≤ N) (he : Even N) :
    ((central N).card:ℝ) < 2.087333892125961 * H N + (D b170 N:ℝ) := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (central_twice hn)
  push_cast at hc
  have ht := Best94.chen hn he
  rw [P01.split b170,← A90N13.bad_split,Nat.cast_add,Nat.cast_add] at ht
  linarith only [hc,ht,B89N05.paid_composites hn,B89N05.off_with_refund hn he,
    A93N10.leftover_bound hn,P13.hpos (above hn)]

def low (N : ℕ) := Icc 1 ⌊(N:ℝ)^(0.8235:ℝ)⌋₊

theorem low_bound (hn : threshold ≤ N) : ((low N).card:ℝ) ≤ H N / 10^150 := by
  rw [low,Nat.card_Icc,Nat.add_sub_cancel]
  refine (Nat.floor_le (by positivity)).trans (le_trans ?_ (Sector.tiny_bound hn))
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  rw [← log_le_log_iff (by positivity) ht,log_rpow hN]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg N)).trans
    (D89N06.tiny_log_fine hn)


def product (x : ℕ × ℕ) := x.1*x.2

theorem left_cover (hn : threshold ≤ N) :
    left N ⊆ central N ∪ ((selected N).image product ∪ low N) := by
  intro m hm
  obtain ⟨hpart,hhi⟩ := mem_filter.mp hm
  obtain ⟨ho,hlt,r,q,pr,pq,hl,hprod⟩ := factors hn hpart
  have hq : q ≤ N := by
    have h := Nat.mul_le_mul_right q pr.one_lt.le
    rw [one_mul,← hprod] at h
    exact h.trans hlt.le
  have hr := hl.le.trans hq
  have hN := Article169.BG06.large hn
  have hN0 := zero_lt_one.trans hN
  by_cases hbig : (N:ℝ)^(0.41175:ℝ) < (q:ℝ)
  · have hqo : q ∈ outer N := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hq),pq,hbig⟩
    by_cases hrbig : (N:ℝ)^(0.41175:ℝ) < (r:ℝ)
    · have hro : r ∈ outer N := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hr),pr,hrbig⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hm,r,hro,q,hqo,hl,hprod⟩)
    have hpow := hhi r pr (by rw [hprod]; exact dvd_mul_right _ _)
    have hsup : r ∈ support N := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hr),pr,
        (rpow_le_rpow_of_exponent_le hN.le (by norm_num : (1:ℝ)/6 ≤ 0.4)).trans_lt hpow⟩
    have hz := log_le_log (Nat.cast_pos.mpr pr.pos) (le_of_not_gt hrbig)
    rw [log_rpow hN0] at hz
    have hrs : r ∈ slice N := mem_filter.mpr
      ⟨mem_filter.mpr ⟨hsup,(div_le_iff₀ (log_pos hN)).mpr hz⟩,high_z hn hpow⟩
    have hbox : (r,q) ∈ box N := mem_filter.mpr
      ⟨mem_product.mpr ⟨hrs,hqo⟩,hprod.symm.le.trans hlt.le⟩
    have hs : A94N19.screened N (r,q) := by
      change 1 < N-r*q ∧ ¬(N-r*q).Prime ∧ ∀ p ∈ cutPrimes N, ¬p ∣ N-r*q
      rw [← hprod]
      exact screen hn hpart
    exact mem_union_right _ (mem_union_left _ (mem_image.mpr
      ⟨(r,q),mem_filter.mpr ⟨hbox,hs⟩,hprod.symm⟩))
  refine mem_union_right _ (mem_union_right _ (mem_Icc.mpr ⟨ho.le,Nat.le_floor ?_⟩))
  have hu := le_of_not_gt hbig
  rw [hprod,Nat.cast_mul,show (0.8235:ℝ) = 0.41175+0.41175 by norm_num,rpow_add hN0]
  exact mul_le_mul ((Nat.cast_le.mpr hl.le).trans hu) hu (Nat.cast_nonneg _) (by positivity)

theorem left_split (hn : threshold ≤ N) (he : Even N) :
    ((left N).card:ℝ) + refund N <
      0.389835596467571 * H N + (central N).card := by
  have h := (card_le_card (left_cover hn)).trans (card_union_le _ _)
  have h' := card_union_le ((selected N).image product) (low N)
  have hi : ((selected N).image product).card ≤ (selected N).card := card_image_le
  have hcard : (left N).card ≤ (central N).card + (selected N).card + (low N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hcard
  push_cast at hc
  unfold refund
  linarith only [hc,low_bound hn,gross_le hn he,P13.hpos (above hn)]

theorem left_off (hn : threshold ≤ N) (he : Even N) :
    ((left N).card:ℝ) + refund N + (OffDiagonal.count N:ℝ) <
      3.243732707467571 * H N := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (central_twice hn)
  push_cast at hc
  linarith only [left_split hn he,hc,B89N05.paid_composites hn,B89N05.off_with_refund hn he]

theorem left_bound (hn : threshold ≤ N) (he : Even N) :
    ((left N).card:ℝ) + refund N < 2.477169488593532 * H N + (D b170 N:ℝ) := by
  linarith only [left_split hn he,central_bound hn he]

theorem left_failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    ((left N).card:ℝ) + refund N < 2.477172927851532 * H N := by
  linarith only [left_bound hn he,hd]



/-- On the two-factor row, the residual obstruction requires a small
prime on each side. Higher rows still contribute to this set. -/
def residual (N : ℕ) := Square94.rest N \ (left N ∪ right N)

theorem angles {m : ℕ} (hm : m ∈ part N 2) :
    m ∈ residual N ↔
      (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p:ℝ) ≤ (N:ℝ)^(0.4:ℝ)) ∧
      (∃ q : ℕ, q.Prime ∧ q ∣ N-m ∧ (q:ℝ) ≤ (N:ℝ)^(0.4:ℝ)) := by
  have hrest : m ∈ Square94.rest N := (mem_filter.mp hm).1
  rw [residual,mem_sdiff,mem_union,left,right,mem_filter,mem_filter]
  simp only [hrest,hm,true_and,not_or,high]
  push Not
  rfl

theorem accounting (N : ℕ) :
    ((Square94.rest N).card:ℝ) + (both N).card =
      ((residual N).card:ℝ) + (left N).card + (right N).card := by
  have hs : left N ∪ right N ⊆ Square94.rest N := union_subset
    (fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).1) (filter_subset _ _)
  have hi : both N = left N ∩ right N := by
    ext m
    simp only [both,left,right,part,mem_filter,mem_inter]
    tauto
  have h := card_sdiff_add_card_eq_card hs
  have h' := card_union_add_card_inter (left N) (right N)
  rw [hi, residual]
  exact_mod_cast (show (Square94.rest N).card + (left N ∩ right N).card =
    (Square94.rest N \ (left N ∪ right N)).card + (left N).card + (right N).card by omega)

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    4.0793022875830868861498 * H N + Composite94.credit N / 2 +
      2 * refund N + (both N).card < ((residual N).card:ℝ) := by
  have h := Square94.margin hn he
  unfold Square94.limit at h
  linarith only [accounting N,h,hd,right_bound hn he,left_failure hn he hd]

theorem residual_bound (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    4.0793022875830868861498 * H N < ((residual N).card:ℝ) := by
  apply or_iff_not_imp_left.mpr
  intro hd
  linarith only [obstruction hn he (le_of_not_gt hd), Composite94.credit_nn hn he,
    refund_nn hn, Nat.cast_nonneg (α:=ℝ) (both N).card]

#print axioms right_bound
#print axioms both_bound
#print axioms left_off
#print axioms left_bound
#print axioms angles
#print axioms obstruction
#print axioms residual_bound
end Article169.A95N14

