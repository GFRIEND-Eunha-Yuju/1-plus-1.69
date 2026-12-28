import A95N14
import A95N10
import High95

/-! A single oriented sieve bound for the right-hand factor restriction.
The first coordinate extends through the full R94 shell. We only use
the smaller angle there, so there is no separate shell charge.
The integral estimate is uniform in its lower endpoint. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.B95N14
open Finset Real Annulus94
open A76N09 (z)
open A86N05 (kernel primitive)
open A88N05 (region)
open A93N11 (outer mid)
open A95N14 (partners)
open A94N19 (screened tight)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.Wide94.decreasing Article169.Wide94.tangent from Wide94
local notation "ω" => Article169.BE13.w
variable {N : ℕ} {s : Finset ℕ}


def top : ℝ := 0.41176401384
def rate : ℝ := 8.000000000000000015
def priceAt (a : ℝ) := rate * (primitive top - primitive a) + 1/10^35

def slice (N : ℕ) (a : ℝ) := (support N).filter fun r ↦ a < z N r ∧ z N r ≤ top
def box (N : ℕ) (a : ℝ) := region (slice N a) (outer N) N
def selected (N : ℕ) (a : ℝ) := (box N a).filter (screened N)
def gross (N : ℕ) (a : ℝ) := ∑ x ∈ box N a, pay N true x
def refund (N : ℕ) (a : ℝ) := gross N a - ((selected N a).card:ℝ)

def high (N : ℕ) (a : ℝ) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → (N:ℝ)^a < (p:ℝ)

def right (N : ℕ) (a : ℝ) := (Square94.rest N).filter fun m ↦ high N a (N-m)
def rowTwo (N : ℕ) (a : ℝ) := (Square94.part N 2).filter fun m ↦ high N a (N-m)

variable {a : ℝ}

/- Extend the R94 Abel estimate to primes from the whole support. -/
private theorem mass (hn : threshold ≤ N) (hs : s ⊆ support N)
    {a b : ℝ} (ha : 1/6 ≤ a) (hab : a ≤ b)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, ω N p) ≤ b-a+10/log N := by
  have hL := log_pos (Article169.BG06.large hn)
  have h0 := mul_nonneg (show 0 ≤ a by linarith only [ha]) hL.le
  have h1 := mul_le_mul_of_nonneg_right hab hL.le
  have hsub : s ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N a := by
    intro p hp
    have hp' := (mem_filter.mp (hs hp)).2.1
    rw [mem_sdiff,Article169.BE13.cut_mem hp',Article169.BE13.cut_mem hp']
    exact ⟨(div_le_iff₀ hL).mp (hu p hp),not_le.mpr ((lt_div_iff₀ hL).mp (hl p hp))⟩
  have hm : Article169.BE13.cut N a ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h1))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub hm]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (a*log N)) / log N ≤ _
  rw [div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans h1)).2]

private theorem abel (hn : threshold ≤ N) (hs : s ⊆ support N)
    {a b : ℝ} (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, ω N p * kernel (z N p)) +
      (b - a + 10/log N - ∑ p ∈ s, ω N p) * kernel b ≤
    primitive b - primitive a + 10/log N * kernel a := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hL := log_pos (Article169.BG06.large hn)
      linarith only [(Article169.Wide94.tangent ha hab hb).1,
        mul_le_mul_of_nonneg_left (Article169.Wide94.decreasing ha hab hb) (by positivity : 0 ≤ 10/log N)]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) hne
    have hpa := (hl p hp).le
    have hpb := hu p hp
    have ht := mass hn hs ha hpa hl hmax
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      hpa (hpb.trans hb) (fun _ h => hl _ (mem_of_mem_erase h))
      (fun _ h => hmax _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (Article169.Wide94.decreasing (ha.trans hpa) hpb hb))
    rw [← add_sum_erase s (ω N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ ω N q * kernel (z N q)) hp]
    linarith only [hi,hm,(Article169.Wide94.tangent (ha.trans hpa) hpb hb).1]

theorem area (N : ℕ) (a : ℝ) :
    ((box N a).card:ℝ) = ∑ r ∈ slice N a, ((partners N r).card:ℝ) := by
  have h : ∑ r ∈ slice N a, ((region {r} (outer N) N).card:ℝ) = ((box N a).card:ℝ) := by
    simpa [box] using Clip94.fibers N (slice N a) (outer N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (outer N) N = ({r} : Finset ℕ) ×ˢ partners N r := by
    ext x
    simp only [region,partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem partners_bound (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ support N)
    (hz : z N r ≤ 0.5) :
    ((partners N r).card:ℝ) ≤
      ((1 + 5/log N) * ((N:ℝ)/log N)) * (ω N r * kernel (z N r)) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hn' : 0 < (N:ℝ) := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hr' := (mem_filter.mp hr).2.1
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


theorem integral (hn : threshold ≤ N) (ha : 1/6 ≤ a) (hb : a ≤ top) :
    (∑ p ∈ slice N a, ω N p * kernel (z N p)) ≤ primitive top - primitive a + 1/10^38 := by
  have hs : slice N a ⊆ support N := filter_subset _ _
  have hl : ∀ p ∈ slice N a, a < z N p := fun _ h ↦ (mem_filter.mp h).2.1
  have hu : ∀ p ∈ slice N a, z N p ≤ top := fun _ h ↦ (mem_filter.mp h).2.2
  have h := abel hn hs ha hb (by norm_num [top]) hl hu
  have he := mul_nonneg (sub_nonneg.mpr (mass hn hs ha hb hl hu))
    (by norm_num [kernel,top] : 0 ≤ kernel top)
  have hd : 10/log N * kernel a ≤ 1/10^38 := by
    have hL := log_pos (Article169.BG06.large hn)
    refine (mul_le_mul_of_nonneg_left (Article169.Wide94.decreasing le_rfl ha
      (hb.trans (by norm_num [top]))) (by positivity : 0 ≤ 10/log N)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [h,he,hd]

theorem integral_le (ha : 1/6 ≤ a) (hb : a ≤ top) :
    primitive top - primitive a ≤ 2 := by
  have ht : top ≤ 0.5 := by norm_num [top]
  refine (Article169.Wide94.tangent ha hb ht).2.trans ?_
  refine (mul_le_mul_of_nonneg_right (Article169.Wide94.decreasing le_rfl ha (hb.trans ht))
    (sub_nonneg.mpr hb)).trans ?_
  norm_num [kernel,top]
  linarith only [ha]

theorem volume (hn : threshold ≤ N) (ha : 1/6 ≤ a) (hb : a ≤ top) :
    ((box N a).card:ℝ) ≤ (primitive top - primitive a + 1/10^37) * ((N:ℝ)/log N) := by
  have hv : 5/log N ≤ 5/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have h := sum_le_sum (s:=slice N a) fun r hr ↦
    partners_bound hn (mem_filter.mp hr).1 ((mem_filter.mp hr).2.2.trans (by norm_num [top]))
  rw [← mul_sum,← area,mul_right_comm] at h
  have hl := log_pos (Article169.BG06.large hn)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (integral hn ha hb) (by positivity : (0:ℝ) ≤ 1 + 5/log N)).trans ?_
  have herr := mul_le_mul_of_nonneg_left (integral_le ha hb) (by positivity : 0 ≤ 5/log N)
  linarith only [hv,herr]

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N a := by
  unfold refund gross selected
  rw [sub_nonneg,← sum_boole]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn hx).2
  by_cases hs : A94N19.screened N x
  · rw [ite_eq_left hs]
    exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact hs.2.2)
  rw [ite_eq_right hs]
  exact B90N03.test_nn N x


theorem gross_bound (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ a) (hb : a ≤ top) :
    gross N a < priceAt a * H N := by
  have hm := A90N09.Joint.mass_bound hn he
  have hv := volume hn ha hb
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (Article169.BG06.large hn)
  have hp := div_pos hc hl
  have h : (A90N09.Joint.mass N + epsilon N) ≤ (rate + 1/10^38) * (CN N / log N) := by
    unfold epsilon rate
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hr : 0 < rate := by norm_num [rate]
  have hf := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (box N a).card)).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [show (rate + 1/10^38) * (CN N / log N) *
        ((primitive top - primitive a + 1/10^37) * ((N:ℝ)/log N))
    = ((rate + 1/10^38) * (primitive top - primitive a + 1/10^37)) * H N by unfold H; ring] at hf
  have hu := (abs_le.mp (upper_approx (S:=slice N a) (T:=outer N) hn he (filter_subset _ _)
    (outer_sub hn) (A88N05.band_above hn (by norm_num)))).2
  have hd := mul_le_mul_of_nonneg_right (integral_le ha hb) (P13.hpos (above hn)).le
  unfold gross box priceAt rate
  unfold box rate at hf
  linarith only [hf,hu,hd,P13.hpos (above hn)]

/-- A shell pair admits an orientation with the first coordinate at
most the mid cutoff. The screening condition survives the swap. -/
theorem orient {x : ℕ × ℕ} (hx : x ∈ tight N) :
    ∃ y ∈ tight N, y.1 ∉ mid N ∧ rem N y = rem N x := by
  by_cases h : x.1 ∈ mid N
  · obtain ⟨ho,hi⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    have hq : x.2 ∉ mid N := fun h' ↦ hi (mem_filter.mpr
      ⟨mem_product.mpr ⟨h,h'⟩,(mem_filter.mp ho).2⟩)
    exact ⟨x.swap,Ceiling94.flip hx,hq,A94N10.rem_flip _ _⟩
  exact ⟨x,hx,h,rfl⟩

theorem angle (hn : threshold ≤ N) {p : ℕ} (ho : p ∈ outer N) (hm : p ∉ mid N) :
    z N p ≤ top := by
  obtain ⟨hr,pr,_⟩ := mem_filter.mp ho
  have h : (p:ℝ) ≤ (N:ℝ)^top :=
    le_of_not_gt fun h ↦ hm (mem_filter.mpr ⟨hr,pr,h⟩)
  have hN := Article169.BG06.large hn
  have ht := log_le_log (Nat.cast_pos.mpr pr.pos) h
  rw [log_rpow (zero_lt_one.trans hN)] at ht
  exact (div_le_iff₀ (log_pos hN)).mpr ht

theorem cover (hn : threshold ≤ N) :
    right N a ⊆ (selected N a).image (rem N) := by
  intro m hm
  obtain ⟨hs,hhi⟩ := mem_filter.mp hm
  have hex : ∃ x : ℕ × ℕ, x.1 ∈ support N ∧ z N x.1 ≤ top ∧ x.2 ∈ outer N ∧
      x.1*x.2 ≤ N ∧ screened N x ∧ rem N x = m := by
    rcases mem_union.mp (Ceiling94.cover N (mem_filter.mp hs).1) with hw | ht
    · obtain ⟨x,hx,heq⟩ := mem_image.mp hw
      obtain ⟨hb,hsc⟩ := mem_filter.mp hx
      obtain ⟨hprod,hN⟩ := mem_filter.mp hb
      obtain ⟨hr,hq⟩ := mem_product.mp hprod
      exact ⟨x,(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans (by norm_num [top]),
        Cover94.tall_sub hn hq,hN,hsc,heq⟩
    obtain ⟨x,hx,heq⟩ := mem_image.mp ht
    obtain ⟨y,hy,hmid,hrem⟩ := orient (mem_filter.mp hx).1
    obtain ⟨hb,hsc⟩ := mem_filter.mp hy
    obtain ⟨hprod,hN⟩ := mem_filter.mp (mem_sdiff.mp hb).1
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    exact ⟨y,outer_sub hn hr,angle hn hr hmid,hq,hN,hsc,hrem.trans heq⟩
  obtain ⟨x,hr,ht,hq,hle,hsc,rfl⟩ := hex
  unfold rem at hhi
  rw [Nat.sub_sub_self hle] at hhi
  have hN := Article169.BG06.large hn
  have hz := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _)
    (hhi x.1 (mem_filter.mp hr).2.1 (dvd_mul_right _ _))
  rw [log_rpow (zero_lt_one.trans hN)] at hz
  have hsl : x.1 ∈ slice N a :=
    mem_filter.mpr ⟨hr,(lt_div_iff₀ (log_pos hN)).mpr hz,ht⟩
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hsl,hq⟩,hle⟩,hsc⟩,rfl⟩

theorem right_integral (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ a) (hb : a ≤ top) :
    ((right N a).card:ℝ) + refund N a < priceAt a * H N := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (cover (a:=a) hn)).trans card_image_le)
  unfold refund
  linarith only [hc,gross_bound hn he ha hb]

theorem rowTwo_sub (N : ℕ) (a : ℝ) : rowTwo N a ⊆ right N a := by
  intro m hm
  obtain ⟨hm,h⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨(mem_filter.mp hm).1,h⟩

theorem right_mono (hn : threshold ≤ N) {b : ℝ} (hab : a ≤ b) :
    right N b ⊆ right N a := by
  intro m hm
  obtain ⟨hm,h⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm,fun p hp hd ↦
    (rpow_le_rpow_of_exponent_le (Article169.BG06.large hn).le hab).trans_lt (h p hp hd)⟩

/-- The exact left endpoint of the interval allowed by the integral
majorant for a budget c, including the finite-N error. -/
def endpoint (c : ℝ) := top / (top + (1-top) * exp ((c-1/10^35)/rate))

theorem log_ratio (ha : 0 < a) (hb : a < 1) :
    primitive top - primitive a = log ((top*(1-a))/((1-top)*a)) := by
  have h₁ : 0 < 1 - a := sub_pos.mpr hb
  have h₂ : 0 < top := by norm_num [top]
  have h₃ : 0 < 1 - top := by norm_num [top]
  unfold primitive
  rw [log_div (by positivity) (by positivity),log_mul h₂.ne' h₁.ne',
    log_mul h₃.ne' ha.ne']
  ring

theorem price_iff {c : ℝ} (ha : 0 < a) (hb : a < 1) :
    priceAt a ≤ c ↔ endpoint c ≤ a := by
  have hr : 0 < rate := by norm_num [rate]
  have h₂ : 0 < top := by norm_num [top]
  have h₃ : 0 < 1 - top := by norm_num [top]
  have h₁ := sub_pos.mpr hb
  unfold priceAt endpoint
  rw [log_ratio ha hb,← le_sub_iff_add_le,mul_comm rate,← le_div_iff₀ hr,
    Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]


/-- Rational endpoints, rounded up. The bracket below certifies the
last digit against the actual price including its error term. -/
def cut : ℝ := 0.39641438562609779009098177753528378
def capCut : ℝ := 0.39615789436815994526314048041727181
def cap : ℝ := 0.5185767457606211852498

private def arg (a : ℝ) := (top*(1-a)-(1-top)*a)/(top*(1-a)+(1-top)*a)

theorem cut_price : priceAt cut ≤ 0.51 := by
  have h := Real.sum_range_sub_log_div_le (x:=arg cut) (by norm_num [arg,top,cut]) 13
  unfold priceAt
  rw [log_ratio (by norm_num [cut]) (by norm_num [cut])]
  norm_num [cut,top,rate,arg,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem below_price : 0.51 < priceAt (cut - 1/10^35) := by
  have h := Real.sum_range_sub_log_div_le (x:=arg (cut - 1/10^35))
    (by norm_num [arg,top,cut]) 13
  unfold priceAt
  rw [log_ratio (by norm_num [cut]) (by norm_num [cut])]
  norm_num [cut,top,rate,arg,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem cap_price : priceAt capCut ≤ cap := by
  have h := Real.sum_range_sub_log_div_le (x:=arg capCut) (by norm_num [arg,top,capCut]) 13
  unfold priceAt
  rw [log_ratio (by norm_num [capCut]) (by norm_num [capCut])]
  norm_num [cap,capCut,top,rate,arg,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem bracket :
    cut - 1/10^35 < endpoint 0.51 ∧ endpoint 0.51 ≤ cut := by
  refine ⟨lt_of_not_ge fun h ↦ below_price.not_ge
    ((price_iff (by norm_num [cut]) (by norm_num [cut])).mpr h),?_⟩
  exact (price_iff (by norm_num [cut]) (by norm_num [cut])).mp cut_price

theorem right_bound (hn : threshold ≤ N) (he : Even N) :
    ((right N cut).card:ℝ) + refund N cut < 0.51 * H N :=
  (right_integral hn he (a:=cut) (by norm_num [cut]) (by norm_num [cut,top])).trans_le
    (mul_le_mul_of_nonneg_right cut_price (P13.hpos (above hn)).le)

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    ((right N (endpoint 0.51)).card:ℝ) + refund N (endpoint 0.51) < 0.51 * H N := by
  have ha : 1/6 ≤ endpoint 0.51 := le_trans (by norm_num [cut]) bracket.1.le
  have hb : endpoint 0.51 ≤ top := bracket.2.trans (by norm_num [cut,top])
  refine (right_integral hn he ha hb).trans_le (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le)
  exact (price_iff (lt_of_lt_of_le (by norm_num) ha)
    (lt_of_le_of_lt hb (by norm_num [top]))).mpr le_rfl

theorem cap_bound (hn : threshold ≤ N) (he : Even N) :
    ((right N capCut).card:ℝ) + refund N capCut < cap * H N :=
  (right_integral hn he (a:=capCut) (by norm_num [capCut]) (by norm_num [capCut,top])).trans_le
    (mul_le_mul_of_nonneg_right cap_price (P13.hpos (above hn)).le)


theorem extends_A95 (hn : threshold ≤ N) :
    A95N14.right N ⊆ right N cut ∧ right N cut ⊆ right N capCut :=
  ⟨right_mono (b:=0.4) hn (by norm_num [cut]),right_mono hn (by norm_num [cut,capCut])⟩

/-- Right-side bound stated directly at the article threshold. -/
theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (((Square94.rest N).filter fun m ↦ ∀ p : ℕ, p.Prime → p ∣ N-m →
      (N:ℝ)^(0.39641438562609779009098177753528378:ℝ) < (p:ℝ)).card:ℝ)
        < 0.51 * GoldbachBelowTwo.H N := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  change ((right N cut).card:ℝ) < 0.51 * H N
  linarith only [right_bound hn he,refund_nn (a:=cut) hn]

theorem part2_bound (hn : threshold ≤ N) (he : Even N) :
    ((rowTwo N cut).card:ℝ) < 0.51 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (rowTwo_sub N cut))
  linarith only [h,right_bound hn he,refund_nn (a:=cut) hn]

/-- The remaining two-factor row and the overlap already charged in rows 3–6. -/
def remaining (N : ℕ) (a : ℝ) := Square94.part N 2 \ right N a
def overlap (N : ℕ) (a : ℝ) := right N a \ Square94.part N 2

theorem remaining_iff {m : ℕ} :
    m ∈ remaining N a ↔ m ∈ Square94.part N 2 ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ N-m ∧ (p:ℝ) ≤ (N:ℝ)^a := by
  rw [remaining,mem_sdiff,right,mem_filter]
  by_cases hm : m ∈ Square94.part N 2
  · simp only [hm,(mem_filter.mp hm).1,true_and,high]
    push Not
    rfl
  simp [hm]

theorem split (N : ℕ) (a : ℝ) :
    ((Square94.part N 2).card:ℝ) + (overlap N a).card =
      ((right N a).card:ℝ) + (remaining N a).card := by
  have hx := card_sdiff_add_card_inter (Square94.part N 2) (right N a)
  have hy := card_sdiff_add_card_inter (right N a) (Square94.part N 2)
  rw [inter_comm] at hy
  unfold overlap remaining
  exact_mod_cast (show (Square94.part N 2).card + (right N a \ Square94.part N 2).card =
    (right N a).card + (Square94.part N 2 \ right N a).card by omega)

theorem two_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + cap * H N + Composite94.credit N / 2 + A95N10.refund N <
      (D b170 N:ℝ) + (Square94.part N 2).card := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn, show Icc (2:ℕ) 6 = {2,3,4,5,6} by decide] at h
  norm_num [sum_insert,Square94.limit] at h
  unfold cap
  linarith only [h,A95N10.upper hn he,High95.four hn he,High95.five hn he,
    High95.six hn he,P13.hpos (above hn)]

/-- No double counting of higher rows. The overlap is retained on the
same side as both sieve refunds. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0085767457606211852498 * H N +
      Composite94.credit N / 2 + A95N10.refund N + refund N cut + (overlap N cut).card <
      (D b170 N:ℝ) + (remaining N cut).card := by
  have ht := two_margin hn he
  unfold cap at ht
  linarith only [ht,split N cut,right_bound hn he]

theorem cap_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + Composite94.credit N / 2 +
      A95N10.refund N + refund N capCut + (overlap N capCut).card <
      (D b170 N:ℝ) + (remaining N capCut).card := by
  linarith only [two_margin hn he,split N capCut,cap_bound hn he]

#print axioms right_integral
#print axioms price_iff
#print axioms bracket
#print axioms sharp
#print axioms right_bound
#print axioms explicit
#print axioms part2_bound
#print axioms cap_bound
#print axioms margin
#print axioms cap_margin
end Article169.B95N14

