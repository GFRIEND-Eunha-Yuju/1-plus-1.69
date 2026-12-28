import Overlap93

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A94N19
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (weight payment radius level_eq cutPrimes z moduli)
open A88N05 (region survivors PrimeBand)
open A93N11 (outer mid strip shell excess)
open C86N05 (rem)
open private Article169.R70A08.c_lower from R70A08
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ}
open A90N09.Joint
open Product86 (exceptionSet)

/- The same cutoff as the lower weights. The price here retains the actual lower
   Euler sum, with a uniform deduction for the exceptional conductor. -/
open B90N03.Lower (lw)
def lowPrice (N : ℕ) := B90N03.Lower.mass N - 1/10^12 * CN N / log N

theorem factor_min (hn : threshold ≤ N) :
    0.823030216593976960 ≤ Kernel53.factor false N 0.16666666666666666666 (radius N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) /
      log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num
  have hlog : 0.6931471805599453094 ≤ log (3-1) := by
    have h := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 20
    norm_num [sum_range_succ] at h ⊢
    linarith only [h]
  have hc := mul_le_mul Article169.R70A08.c_lower hlog (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num)]
  have herr : 25000 * Mertens52.eps ≤ 1 / 10^24 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 24 ≤ 9995))
  linarith only [herr,hc]

theorem price_floor (hn : threshold ≤ N) (he : Even N) :
    5.54517744442455138 * CN N / log N ≤ lowPrice N := by
  have h := A93N19.base hn he
  have hs := (Sift.positive_density he 0.16666666666666666666).le
  have hx := (mul_le_mul_of_nonneg_left (factor_min hn) hs).trans
    (BL05.lower_density hn he (by norm_num) (radius N)).1
  rw [lowPrice,B90N03.Lower.mass_eq hn,le_sub_iff_add_le]
  unfold cutPrimes at h
  rw [mul_div_assoc] at h
  rw [mul_div_assoc,mul_div_assoc]
  unfold lw cutPrimes
  linarith only [h,hs,hx]

def tilt (N : ℕ) (S T : Finset ℕ) :=
  B90N03.Lower.retained S T N + (1/10^12 * CN N / log N) * (region S T N).card

theorem tilt_nn (hn : threshold ≤ N) (he : Even N) (S T : Finset ℕ) :
    0 ≤ tilt N S T := by
  unfold tilt
  linarith only [(abs_le.mp (B90N03.Lower.exceptional_cost S T hn he)).1]

theorem switched_signed (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    lowPrice N * (region S T N).card + tilt N S T ≤
      (∑ p ∈ region S T N, payment N (lw N) p) + H N / 10^241 := by
  have ho : PrimeBand (outer N) N := A88N05.band_above hn (by norm_num)
  have hr := hs.trans (A88N05.band_ready _ hn ho).range
  have hc : B90N03.Lower.Compatible S T N := fun _ hq ↦
    ⟨fun _ h ↦ B90N03.Lower.units hn le_rfl (hs h) hq,
     fun _ h ↦ B90N03.Lower.units hn le_rfl (ht h) hq⟩
  have h : (∑ q ∈ moduli N, lw N q * A88N05.corrected S T N (exceptionSet N) q) ≤
      (∑ p ∈ region S T N, payment N (lw N) p) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (B90N03.Lower.distribution S T hn hb hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ ≤ ((A88N05.onAP S T N q).card:ℝ) * lw N q + _
    rw [← abs_mul]
    linarith only [neg_le_abs (lw N q * (((A88N05.onAP S T N q).card:ℝ) -
      A88N05.corrected S T N (exceptionSet N) q))]
  rw [B90N03.Lower.collect] at h
  unfold lowPrice tilt
  linarith only [h]

theorem switched (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    lowPrice N * (region S T N).card ≤
      (∑ p ∈ region S T N, payment N (lw N) p) + H N / 10^241 := by
  exact (le_add_of_nonneg_right (tilt_nn hn he S T)).trans (switched_signed hn he hs ht hb)

/- A single analytic estimate may be applied after choosing the profit-making
   first factors. Every subset is dominated by that choice. -/
abbrev Pair := ℕ × ℕ

def row (N : ℕ) (T : Finset ℕ) (f : Pair → ℝ) (r : ℕ) :=
  ∑ x ∈ region {r} T N, f x

def opt (N : ℕ) (S T : Finset ℕ) (f : Pair → ℝ) :=
  ∑ r ∈ S, max 0 (row N T f r)

theorem rows (N : ℕ) (S T : Finset ℕ) (f : Pair → ℝ) :
    ∑ r ∈ S, row N T f r = ∑ x ∈ region S T N, f x := by
  have hm : ∀ x ∈ region S T N, x.1 ∈ S :=
    fun _ hx ↦ (mem_product.mp (mem_filter.mp hx).1).1
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=Prod.fst) hm f)
  refine sum_congr rfl fun r hr ↦ sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp only [region,mem_filter,mem_product,mem_singleton]
  exact ⟨fun ⟨⟨e,h⟩,u⟩ ↦ ⟨⟨⟨e.symm ▸ hr,h⟩,u⟩,e⟩,fun ⟨⟨⟨_,h⟩,u⟩,e⟩ ↦ ⟨⟨e,h⟩,u⟩⟩

theorem optimal {S R : Finset ℕ} (hs : R ⊆ S) (N : ℕ) (T : Finset ℕ) (f : Pair → ℝ) :
    (∑ x ∈ region R T N, f x) ≤ opt N S T f := by
  rw [← rows]
  exact (sum_le_sum fun _ _ ↦ le_max_right 0 _).trans
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ le_max_left _ _)

theorem choice (N : ℕ) (S T : Finset ℕ) (f : Pair → ℝ) :
    ∃ R ⊆ S, opt N S T f = ∑ x ∈ region R T N, f x := by
  refine ⟨S.filter (fun r ↦ 0 ≤ row N T f r),filter_subset _ _,?_⟩
  rw [← rows,sum_filter]
  exact sum_congr rfl fun _ _ ↦ max_def _ _

theorem opt_bound (N : ℕ) (S T : Finset ℕ) (f g : Pair → ℝ) (e : ℝ)
    (h : ∀ R ⊆ S, (∑ x ∈ region R T N, f x) ≤ (∑ x ∈ region R T N, g x) + e)
    (hg : ∀ x ∈ region S T N, 0 ≤ g x) :
    opt N S T f ≤ (∑ x ∈ region S T N, g x) + e := by
  obtain ⟨R,hs,hr⟩ := choice N S T f
  rw [hr]
  exact (h R hs).trans (add_le_add
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (product_subset_product hs (Subset.refl T))) fun x hx _ ↦ hg x hx) le_rfl)

#print axioms price_floor
#print axioms switched
#print axioms opt_bound

/-- Optimize the signed conductor correction on the same chosen set of rows.
    The subset is chosen before the one application of the distribution bound. -/
def bid (N : ℕ) (T : Finset ℕ) (f : Pair → ℝ) (R : Finset ℕ) :=
  (∑ x ∈ region R T N, f x) + tilt N R T

def signedOpt (N : ℕ) (S T : Finset ℕ) (f : Pair → ℝ) :=
  (S.powerset.image (bid N T f)).max'
    ⟨_,mem_image_of_mem _ (mem_powerset.mpr (Subset.refl S))⟩

theorem bid_le {S R : Finset ℕ} (hr : R ⊆ S) (N : ℕ) (T : Finset ℕ) (f : Pair → ℝ) :
    bid N T f R ≤ signedOpt N S T f :=
  le_max' _ _ (mem_image_of_mem _ (mem_powerset.mpr hr))

theorem signed_dominates (hn : threshold ≤ N) (he : Even N) (S T : Finset ℕ) (f : Pair → ℝ) :
    opt N S T f ≤ signedOpt N S T f := by
  obtain ⟨R,hs,hr⟩ := choice N S T f
  rw [hr]
  exact (le_add_of_nonneg_right (tilt_nn hn he R T)).trans (bid_le hs N T f)

/-- Choose independently which factor indexes the rows of each rectangle. -/
def dual (N : ℕ) (S T : Finset ℕ) (f : Pair → ℝ) :=
  max (signedOpt N S T f) (signedOpt N T S f)

theorem swapped (N : ℕ) (S T : Finset ℕ) (g : Pair → ℝ)
    (hg : ∀ x, g x.swap = g x) :
    ∑ x ∈ region T S N, g x = ∑ x ∈ region S T N, g x := by
  have flip {A B : Finset ℕ} {x : Pair} (h : x ∈ region A B N) :
      x.swap ∈ region B A N := by
    obtain ⟨h,u⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,(Nat.mul_comm x.2 x.1).trans_le u⟩
  exact sum_bij' (fun x _ ↦ x.swap) (fun x _ ↦ x.swap) (fun _ hx ↦ flip hx)
    (fun _ hx ↦ flip hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x _ ↦ (hg x).symm)

def screened (N : ℕ) (x : Pair) : Prop :=
  1 < rem N x ∧ ¬ (rem N x).Prime ∧ ∀ p ∈ cutPrimes N, ¬p ∣ rem N x

def tight (N : ℕ) := (shell N).filter (screened N)

theorem tight_sub (hn : threshold ≤ N) : tight N ⊆ excess N := by
  intro x hx
  obtain ⟨hx,hl,hp,hr⟩ := mem_filter.mp hx
  obtain ⟨ho,hi⟩ := mem_sdiff.mp hx
  rw [A93N11.base_eq hn] at ho
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨ho,fun h ↦ hp (mem_filter.mp h).2⟩,hl,fun p h ↦ hr p (U09.small_mono N
      (by norm_num : (0.166666:ℝ) ≤ 0.16666666666666666666) h)⟩,
        fun h ↦ hi (mem_inter.mp h).2⟩

/-- Negative lower-sieve payments are retained as a nonnegative correction. -/
def back (N : ℕ) (x : Pair) := max 0 (-payment N (lw N) x)
def value (N : ℕ) (x : Pair) :=
  lowPrice N + back N x - (if screened N x then 1 else 0)
def live (N : ℕ) (x : Pair) : ℝ :=
  if (rem N x).Prime ∨ rem N x ≤ 1 then 1 else 0

theorem pointwise (hn : threshold ≤ N) {S T : Finset ℕ} {x : Pair}
    (hx : x ∈ region S T N) :
    payment N (lw N) x + back N x - (if screened N x then 1 else 0) ≤ live N x := by
  have h : payment N (lw N) x ≤ siftInd (cutPrimes N) (rem N x) := by
    rw [B90N03.Lower.payment_eq S T hn hx]
    exact B90N03.Lower.lower hn _
  have hu : payment N (lw N) x + back N x ≤ siftInd (cutPrimes N) (rem N x) := by
    rw [back,add_max,max_le_iff,add_zero,add_neg_cancel]
    exact ⟨h,by unfold siftInd; split <;> norm_num⟩
  refine le_trans (sub_le_sub hu le_rfl) ?_
  unfold live
  by_cases h0 : (rem N x).Prime ∨ rem N x ≤ 1
  · rw [ite_eq_left h0]
    refine (sub_le_self _ (by split <;> norm_num)).trans ?_
    unfold siftInd
    split <;> norm_num
  · rw [ite_eq_right h0]
    have ht := not_or.mp h0
    unfold screened
    rw [and_iff_right (lt_of_not_ge ht.2),and_iff_right ht.1]
    unfold siftInd
    split_ifs <;> norm_num

theorem value_bound (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    signedOpt N S T (value N) ≤ (∑ x ∈ region S T N, live N x) + H N / 10^241 := by
  have hm : signedOpt N S T (value N) ∈ S.powerset.image (bid N T (value N)) :=
    max'_mem _ _
  obtain ⟨R,hr,hv⟩ := mem_image.mp hm
  have hR := mem_powerset.mp hr
  have h := switched_signed hn he (hR.trans hs) ht hb
  have h' := sum_le_sum (s:=region R T N) (fun _ hx ↦ pointwise hn hx)
  have hg : (∑ x ∈ region R T N, live N x) ≤ ∑ x ∈ region S T N, live N x :=
    sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (product_subset_product hR (Subset.refl T)))
      fun _ _ _ ↦ by unfold live; split <;> norm_num
  rw [← hv,bid]
  unfold value
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h' ⊢
  linarith only [h,h',hg]

theorem dual_bound (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (ha : PrimeBand S N) (hb : PrimeBand T N) :
    dual N S T (value N) ≤ (∑ x ∈ region S T N, live N x) + H N / 10^241 := by
  refine max_le (value_bound hn he hs ht hb) ?_
  have h := value_bound hn he ht hs ha
  rw [swapped N S T _ (by
    intro x
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2])] at h
  exact h

def best (N : ℕ) :=
  dual N (strip N) (outer N) (value N) + dual N (mid N) (strip N) (value N)

def grouping (N : ℕ) := best N - ∑ x ∈ shell N, value N x
def negativeSaved (N : ℕ) := ∑ x ∈ shell N, back N x
def gain (N : ℕ) := grouping N + negativeSaved N

theorem shell_sum (hn : threshold ≤ N) (f : Pair → ℝ) :
    ∑ x ∈ shell N, f x = (∑ x ∈ region (strip N) (outer N) N, f x) +
      ∑ x ∈ region (mid N) (strip N) N, f x := by
  obtain ⟨hs,hd⟩ := A93N11.split_shell hn
  rw [hs,sum_union hd]

theorem grouping_tilt (hn : threshold ≤ N) :
    tilt N (strip N) (outer N) + tilt N (mid N) (strip N) ≤ grouping N := by
  have h := (bid_le (Subset.refl (strip N)) N (outer N) (value N)).trans
    (le_max_left _ (signedOpt N (outer N) (strip N) (value N)))
  have k := (bid_le (Subset.refl (mid N)) N (strip N) (value N)).trans
    (le_max_left _ (signedOpt N (strip N) (mid N) (value N)))
  rw [grouping,best,shell_sum hn]
  unfold bid at h k
  unfold dual
  linarith only [h,k]

theorem grouping_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ grouping N :=
  (add_nonneg (tilt_nn hn he _ _) (tilt_nn hn he _ _)).trans (grouping_tilt hn)

theorem gain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N :=
  add_nonneg (grouping_nn hn he) (sum_nonneg fun _ _ ↦ le_max_left _ _)

theorem best_eq (N : ℕ) :
    best N = lowPrice N * (shell N).card - (tight N).card + gain N := by
  unfold gain grouping value negativeSaved tight
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  ring

theorem shell_live (hn : threshold ≤ N) (he : Even N) :
    best N ≤ (∑ x ∈ shell N, live N x) + 2 * (H N / 10^241) := by
  have ho : PrimeBand (outer N) N := A88N05.band_above hn (by norm_num)
  have hm : PrimeBand (mid N) N := A88N05.band_above hn (by norm_num)
  have hs := A93N11.band_strip hn
  rw [best,shell_sum hn]
  linarith only [dual_bound hn he (S:=strip N) (T:=outer N) sdiff_subset (Subset.refl _) hs ho,
    dual_bound hn he (T:=strip N) (A93N11.nested hn) sdiff_subset hm hs]

#print axioms tight_sub
#print axioms signed_dominates
#print axioms grouping_tilt
#print axioms gain_nn
#print axioms shell_live

/-- The actual angular count, retaining the good interior prime remainders. -/
theorem live_cap (hn : threshold ≤ N) :
    (∑ x ∈ shell N, live N x) + 2 * (A93N10.hits N).card ≤
      2 * (D b170 N:ℝ) + 2 * A93N10.defect N + H N / 10^99 := by
  let P := survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N
  have hs : (shell N).filter (fun x ↦ (rem N x).Prime ∨ rem N x ≤ 1) ⊆
      P ∪ Product85.tiny N 1 := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨ho,hi⟩ := mem_sdiff.mp hx
    rcases hx' with hp | ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ho,hp⟩,
        fun h ↦ hi (mem_filter.mp h).1⟩)
    rw [A93N11.base_eq hn] at ho
    exact mem_union_right _ (mem_filter.mpr ⟨ho,ht⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (Product85.tiny_le N 1) _)))
  push_cast at hc
  unfold P at hc
  unfold live
  rw [sum_boole]
  linarith only [hc,Shell93.prime_cap hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem angular (hn : threshold ≤ N) (he : Even N) :
    best N + 2 * (A93N10.hits N).card ≤ 2 * (D b170 N:ℝ) + 2 * (H N / 10^99) := by
  linarith only [shell_live hn he,live_cap hn,(A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem low_volume (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760435532 * H N + 2 * (H N / 10^99) <
      lowPrice N * (shell N).card := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (Shell93.volume hn).1
    (by positivity : 0 ≤ 5.54517744442455138 * CN N / log N)
  rw [show 5.54517744442455138 * CN N / log N *
      (0.00011571492796754957585810 * ((N:ℝ)/log N)) =
      5.54517744442455138 * 0.00011571492796754957585810 * H N by unfold H; ring] at h
  exact lt_of_lt_of_le (by linarith only [P13.hpos (above hn)])
    (h.trans (mul_le_mul_of_nonneg_right (price_floor hn he) (Nat.cast_nonneg _)))

theorem shell_lower (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760435532 * H N + 2 * (A93N10.hits N).card + gain N <
      ((tight N).card:ℝ) + 2 * (D b170 N:ℝ) := by
  linarith only [angular hn he,best_eq N,low_volume hn he]

theorem shell_point (hn : threshold ≤ N) (he : Even N)
    (h : ((tight N).card:ℝ) ≤ 0.00063478129254886760435532 * H N +
      2 * (A93N10.hits N).card + gain N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,shell_lower hn he]

theorem old_support (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760435532 * H N + 2 * (A93N10.hits N).card <
      ((excess N).card:ℝ) + 2 * (D b170 N:ℝ) := by
  linarith only [shell_lower hn he,gain_nn hn he,Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (tight_sub hn))]

#print axioms angular
#print axioms shell_lower
#print axioms shell_point
#print axioms old_support

/- Full angular box: actual Euler price, disjoint column bands and row choices.
   Subtract all rough rows and all pre-existing marks before taking a positive part. -/
open A90N09 (edge)
open A90N09.Coupled (band pairWave)
open A92N03 (fringe)
open B90N09 (box good primeMass)
open B90N03 (test failed unused)
open A93N08 (rebate)
open Overlap93 (mark)

def loss (N : ℕ) := 8.000000000000000015 * (1/10^40) * CN N / log N
def upperPrice (N : ℕ) := mass N - loss N
def uplift (N : ℕ) := 9.99e-19 * CN N / log N

theorem price_gain (hn : threshold ≤ N) (he : Even N) :
    A93N19.price N + uplift N ≤ upperPrice N := by
  rw [upperPrice,A93N19.decompose hn,A93N19.price,loss,uplift]
  have h := A93N19.base hn he
  have h' : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  rw [mul_div_assoc] at h
  rw [mul_div_assoc,mul_div_assoc,mul_div_assoc]
  linarith only [h,h']

theorem uplift_pos (hn : threshold ≤ N) : 0 < uplift N :=
  div_pos (mul_pos (by norm_num) (by linarith only [Sector.cn N]))
    (log_pos (by exact_mod_cast above hn))

theorem box_sub {S T : Finset ℕ} (hs : S ⊆ band N) (ht : T ⊆ band N) :
    region S T N ⊆ box N := filter_subset_filter _ (product_subset_product hs ht)

theorem upper_switch (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ band N) (ht : T ⊆ band N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, payment N (weight N) x) - mass N * (region S T N).card| ≤
      loss N * (region S T N).card + H N / 10^241 := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have ho : PrimeBand (band N) N := A88N05.band_above hn (by norm_num [edge])
  have hr := hs.trans (A88N05.band_ready _ hn ho).range
  have hc : Flex.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ A90N09.units hn ha (hs hm) h,fun _ hm ↦ A90N09.units hn ha (ht hm) h⟩
  have h : |(∑ x ∈ region S T N, payment N (weight N) x) -
      ∑ q ∈ moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (Flex.distribution S T hn hb hr hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * weight N q - _| ≤ _
    rw [mul_comm _ (weight N q),← mul_sub,abs_mul]
  rw [Flex.collect] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨s₁,s₂⟩ := abs_le.mp (A93N19.small_cost S T hn he)
  rw [abs_le,loss]
  constructor <;> linarith only [h₁,h₂,s₁,s₂]

def free (N : ℕ) (x : Pair) := payment N (weight N) x - test N x - mark N x
def ask (N : ℕ) (x : Pair) := upperPrice N - test N x - mark N x

theorem no_mark {x : Pair} (hx : x ∈ good N) : mark N x = 0 := by
  have h : x ∉ failed N := fun hk ↦ (mem_sdiff.mp hk).2 hx
  have ht : x ∉ A93N08.triples N := fun ht ↦ h (mem_filter.mp ht).1
  have hq : x ∉ A93N08.quads N := fun hq ↦ h (mem_filter.mp hq).1
  rw [mark,ite_eq_right ht,ite_eq_right hq,mul_zero,add_zero]

theorem free_nn (hn : threshold ≤ N) {x : Pair} (hx : x ∈ box N) : 0 ≤ free N x := by
  by_cases hp : x ∈ good N
  · rw [free,no_mark hp,sub_zero]
    exact sub_nonneg.mpr (Flex.dominates _ _ hn hx)
  exact sub_nonneg.mpr (Overlap93.covered hn (mem_sdiff.mpr ⟨hx,hp⟩))

theorem opt_upper (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ band N) (ht : T ⊆ band N) (hb : PrimeBand T N) :
    opt N S T (ask N) ≤ (∑ x ∈ region S T N, free N x) + H N / 10^241 := by
  refine opt_bound _ _ _ _ _ _ ?_ (fun _ hx ↦ free_nn hn (box_sub hs ht hx))
  intro R hr
  have h := (abs_le.mp (upper_switch hn he (hr.trans hs) ht hb)).1
  unfold ask free upperPrice
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [h]

theorem marks_full (N : ℕ) : ∑ x ∈ box N, mark N x = rebate N := by
  rw [← sum_sdiff (f:=mark N) (show good N ⊆ box N from filter_subset _ _),
    sum_eq_zero (s:=good N) (fun _ hx ↦ no_mark hx),add_zero]
  exact Overlap93.sum_marks N

theorem free_eq (N : ℕ) :
    (∑ x ∈ box N, free N x) =
      (∑ x ∈ box N, payment N (weight N) x) - B90N09.mass N - rebate N := by
  rw [show (∑ x ∈ box N, free N x) = (∑ x ∈ box N, payment N (weight N) x) -
      (∑ x ∈ box N, test N x) - ∑ x ∈ box N, mark N x by
    unfold free; rw [sum_sub_distrib,sum_sub_distrib],marks_full]
  rfl

theorem free_cap (hn : threshold ≤ N) :
    (∑ x ∈ box N, free N x) + rebate N ≤ unused N + 8 * (H N / 10^100) := by
  have ha : PrimeBand (band N) N := A88N05.band_above hn (by norm_num [edge])
  have hsmall := Flex.small_pairs _ _ hn (A88N05.band_ready _ hn ha).range ha
  have hh : (∑ x ∈ good N, free N x) ≤
      2 * ((good N).filter fun x ↦ rem N x ≤ z N).card := by
    rw [← sum_boole,mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    rw [free,no_mark hx,sub_zero]
    split
    · rw [mul_one]
      exact (sub_le_self _ (B90N03.test_nn _ _)).trans (A93N19.prime_two hn hx)
    · rename_i hz
      have hpr := (mem_filter.mp hx).2
      rw [mul_zero,Flex.prime_eq _ _ hn hx (lt_of_not_ge hz),sub_nonpos]
      unfold test siftInd
      refine le_of_eq (ite_eq_left ?_).symm
      intro p hp hd
      apply hz
      rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ p hp) hpr).mp hd]
      exact Nat.le_floor (S10.small_lt_z hn hp).le
  have hf : ∑ x ∈ failed N, free N x = unused N - rebate N := by
    unfold free
    rw [sum_sub_distrib,sum_sub_distrib,Overlap93.sum_marks,unused,B90N03.split_mass]
    rfl
  rw [← sum_sdiff (f:=free N) (show good N ⊆ box N from filter_subset _ _)]
  change (∑ x ∈ failed N, free N x) + _ + _ ≤ _
  linarith only [hh,hf,hsmall]

#print axioms price_gain
#print axioms upper_switch
#print axioms free_cap
#print axioms opt_upper

/-- Either coordinate may carry the prime interval. The other can be any
    subset. Disjointness concerns the actual truncated regions. -/
def patch (N : ℕ) (C : Finset Pair) : Prop :=
  ∃ S T : Finset ℕ, S ⊆ band N ∧ T ⊆ band N ∧ (PrimeBand S N ∨ PrimeBand T N) ∧
    C = region S T N

def packs (N : ℕ) : Finset (Finset (Finset Pair)) :=
  (box N).powerset.powerset.filter fun P ↦
    (↑P : Set (Finset Pair)).PairwiseDisjoint id ∧ ∀ C ∈ P, patch N C

def score (N : ℕ) (P : Finset (Finset Pair)) :=
  (∑ C ∈ P, ∑ x ∈ C, ask N x) - ((P.card - 1 : ℕ) : ℝ) * (H N / 10^241)

theorem empty_pack (N : ℕ) : ∅ ∈ packs N := by simp [packs]

def rest (N : ℕ) := ((packs N).image (score N)).max'
  ⟨_,mem_image_of_mem _ (empty_pack N)⟩

theorem score_le {P : Finset (Finset Pair)} (h : P ∈ packs N) : score N P ≤ rest N :=
  le_max' _ _ (mem_image_of_mem _ h)

theorem rest_realized (N : ℕ) : ∃ P ∈ packs N, score N P = rest N :=
  mem_image.mp (max'_mem _ _)

theorem single_le {C : Finset Pair} (h : patch N C) :
    (∑ x ∈ C, ask N x) ≤ rest N := by
  have hc : C ⊆ box N := by
    obtain ⟨S,T,hs,ht,_,rfl⟩ := h
    exact box_sub hs ht
  have hm : {C} ∈ packs N := by
    rw [packs,mem_filter,mem_powerset,singleton_subset_iff,mem_powerset,coe_singleton]
    exact ⟨hc,Set.pairwiseDisjoint_singleton _ _,fun c h' ↦ (mem_singleton.mp h').symm ▸ h⟩
  simpa [score] using score_le hm

theorem patch_cap (hn : threshold ≤ N) (he : Even N) {C : Finset Pair} (hc : patch N C) :
    (∑ x ∈ C, ask N x) ≤ (∑ x ∈ C, free N x) + H N / 10^241 := by
  obtain ⟨S,T,hs,ht,hb,rfl⟩ := hc
  have h : upperPrice N * (region S T N).card ≤
      (∑ x ∈ region S T N, payment N (weight N) x) + H N / 10^241 := by
    unfold upperPrice
    rcases hb with hb | hb
    · have ha := (abs_le.mp (upper_switch hn he ht hs hb)).1
      have hcard : ((region T S N).card:ℝ) = (region S T N).card := by
        simpa using swapped N S T (fun _ ↦ 1) (fun _ ↦ rfl)
      have hp := swapped N S T (payment N (weight N)) (by
        rintro ⟨r,q⟩
        simp only [payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm q r])
      rw [hcard,hp] at ha
      linarith only [ha]
    linarith only [(abs_le.mp (upper_switch hn he hs ht hb)).1]
  unfold ask free
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [h]

theorem packed (hn : threshold ≤ N) (he : Even N) :
    rest N ≤ (∑ x ∈ box N, free N x) + H N / 10^241 := by
  obtain ⟨P,hp,hv⟩ := rest_realized N
  obtain ⟨hsub,hd,hpatch⟩ := mem_filter.mp hp
  have hs : P.biUnion id ⊆ box N :=
    biUnion_subset.mpr fun _ hc ↦ mem_powerset.mp (mem_powerset.mp hsub hc)
  have hu := sum_le_sum_of_subset_of_nonneg (f:=free N) hs
    (fun _ hx _ ↦ free_nn hn hx)
  rw [sum_biUnion hd] at hu
  have ha := sum_le_sum (s:=P) (fun _ hc ↦ patch_cap hn he (hpatch _ hc))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ha
  change (∑ C ∈ P, ∑ x ∈ C, free N x) ≤ _ at hu
  have hc : (P.card:ℝ) ≤ ((P.card - 1 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show P.card ≤ P.card - 1 + 1 by omega)
  rw [← hv,score]
  linarith only [hu,ha,mul_le_mul_of_nonneg_right hc
    (show 0 ≤ H N / 10^241 from div_nonneg (P13.hpos (above hn)).le (by positivity))]

theorem combine (hn : threshold ≤ N) (he : Even N) :
    rebate N + rest N ≤ unused N + H N / 10^99 := by
  linarith only [packed hn he,free_cap hn,P13.hpos (above hn)]

#print axioms packed
#print axioms single_le
#print axioms combine

/-- The exact rows at which the old positive part was taken. -/
def active (N : ℕ) := (A92N03.strip N).filter fun r ↦
  0 ≤ A93N19.row N r - A93N19.occupied N r - Overlap93.localMark N r

def oldRegion (N : ℕ) := region (active N) (A92N03.strip N) N

theorem strip_sub (hn : threshold ≤ N) : A92N03.strip N ⊆ band N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  intro p hp
  obtain ⟨h,hp,hq⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,hp,(rpow_le_rpow_of_exponent_le hN
    (by norm_num [edge,A92N03.inner] : edge ≤ A92N03.inner)).trans_lt hq⟩

theorem upgrade (hn : threshold ≤ N) (he : Even N) :
    Overlap93.rest N + uplift N * (oldRegion N).card ≤ rest N := by
  let S := active N
  let T := A92N03.strip N
  have hs : S ⊆ T := filter_subset _ _
  have ht : T ⊆ band N := strip_sub hn
  have hb : PrimeBand T N := A88N05.band_above hn (by norm_num [A92N03.inner])
  have hp : patch N (region S T N) := ⟨S,T,hs.trans ht,ht,.inr hb,rfl⟩
  have h : Overlap93.rest N = ∑ r ∈ S,
      (A93N19.row N r - A93N19.occupied N r - Overlap93.localMark N r) := by
    unfold S active Overlap93.rest
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [sum_sub_distrib,sum_sub_distrib,A93N19.rows_eq hs,A93N19.occupied_sum hs,
    Overlap93.local_eq hs,A93N19.debit] at h
  have hgood : survivors S T N ⊆ good N := filter_subset_filter _ (box_sub (hs.trans ht) ht)
  have hsub : survivors S T N ⊆ region S T N := filter_subset _ _
  have htest : (∑ x ∈ survivors S T N, test N x) ≤ ((survivors S T N).card:ℝ) := by
    rw [← mul_one ((survivors S T N).card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ ↦ by unfold test siftInd; split <;> norm_num
  have hm := sum_sdiff (f:=mark N) hsub
  rw [sum_eq_zero (s:=survivors S T N) (fun _ hx ↦ no_mark (hgood hx)),add_zero] at hm
  refine le_trans ?_ (single_le hp)
  unfold ask
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  change Overlap93.rest N + uplift N * ((region S T N).card:ℝ) ≤ _
  linarith only [h,htest,hm,sum_sdiff (f:=test N) hsub,
    mul_le_mul_of_nonneg_right (price_gain hn he) (Nat.cast_nonneg (α:=ℝ) (region S T N).card)]

theorem dominates (hn : threshold ≤ N) (he : Even N) :
    Overlap93.rest N ≤ rest N :=
  (le_add_of_nonneg_right (mul_nonneg (uplift_pos hn).le (Nat.cast_nonneg _))).trans
    (upgrade hn he)

theorem improves (hn : threshold ≤ N) (he : Even N) (h : (oldRegion N).Nonempty) :
    Overlap93.rest N < rest N :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (uplift_pos hn)
    (Nat.cast_pos.mpr (card_pos.mpr h)))) (upgrade hn he)

def recovered (N : ℕ) := B90N03.negative N + B90N03.falsePlus N + rebate N + rest N

theorem comparison (hn : threshold ≤ N) (he : Even N) :
    Overlap93.recovered N + uplift N * (oldRegion N).card ≤ recovered N := by
  unfold recovered Overlap93.recovered
  linarith only [upgrade hn he]

theorem box_band (hn : threshold ≤ N) : PrimeBand (band N) N :=
  A88N05.band_above hn (by norm_num [edge])

theorem loss_bound (hn : threshold ≤ N) :
    loss N * (box N).card + 2 * (H N / 10^241) ≤ 5.71e-40 * H N := by
  have hu : ((box N).card:ℝ) ≤ 0.7134 * ((N:ℝ) / log N) := by
    have ht : 90/log N ≤ 90/10^40 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
    refine (C89N05.region_card hn (a:=edge) (by norm_num [edge]) (by norm_num [edge])).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [ht,A90N09.edge_log]) (by positivity)
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hs := mul_le_mul_of_nonneg_left hu (show 0 ≤ loss N by unfold loss; positivity)
  rw [show loss N * (0.7134 * ((N:ℝ)/log N)) =
    8.000000000000000015 * (1/10^40) * 0.7134 * H N by unfold loss H; ring] at hs
  linarith only [hs,P13.hpos (above hn)]

/-- The optimized certificate recovers the complement of the actual prime mass
    in the Euler main term in both directions. -/
theorem two_sided (hn : threshold ≤ N) (he : Even N) :
    |primeMass N + recovered N - mass N * (box N).card| ≤ 5.71e-40 * H N := by
  have hm : B90N09.mass N = B90N03.negative N + B90N03.falsePlus N + primeMass N :=
    B90N03.rough_eq N
  have hp : patch N (box N) :=
    ⟨band N,band N,Subset.refl _,Subset.refl _,.inr (box_band hn),rfl⟩
  have hlo := single_le hp
  unfold ask at hlo
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,marks_full,upperPrice] at hlo
  change ((box N).card:ℝ) * (mass N - loss N) - B90N09.mass N - rebate N ≤ rest N at hlo
  have hhi := packed hn he
  rw [free_eq] at hhi
  have ht := (abs_le.mp (upper_switch hn he (Subset.refl (band N)) (Subset.refl _)
    (box_band hn))).2
  change (∑ x ∈ box N, payment N (weight N) x) - mass N * (box N).card ≤
    loss N * (box N).card + H N / 10^241 at ht
  rw [abs_le,recovered]
  constructor <;> linarith only [hlo,hhi,hm,ht,loss_bound hn,P13.hpos (above hn)]

#print axioms upgrade
#print axioms improves
#print axioms comparison
#print axioms two_sided

/-- Keep the signed conductor term on the entire box. No absolute-value
    allowance for it is needed in this comparison. -/
def correction (N : ℕ) := Flex.retained (band N) (band N) N
def model (N : ℕ) := mass N * (box N).card + correction N
def exactRest (N : ℕ) := max (rest N) (model N - B90N09.mass N - rebate N)
def charged (N : ℕ) := B90N03.negative N + B90N03.falsePlus N + rebate N + exactRest N

theorem signed_box (hn : threshold ≤ N) (he : Even N) :
    |(∑ x ∈ box N, payment N (weight N) x) - model N| ≤ H N / 10^241 := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := box_band hn
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : Flex.Compatible (band N) (band N) N :=
    fun _ h ↦ ⟨fun _ hm ↦ A90N09.units hn ha hm h,fun _ ht ↦ A90N09.units hn ha ht h⟩
  rw [model,correction,← Flex.collect]
  unfold payment
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (Flex.distribution (band N) (band N) hn hb hr hc he))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change |((A88N05.onAP (band N) (band N) N q).card:ℝ) * weight N q - _| ≤ _
  rw [mul_comm _ (weight N q),← mul_sub,abs_mul]

theorem exact_packed (hn : threshold ≤ N) (he : Even N) :
    exactRest N ≤ (∑ x ∈ box N, free N x) + H N / 10^241 := by
  refine max_le (packed hn he) ?_
  rw [free_eq]
  linarith only [(abs_le.mp (signed_box hn he)).1]

theorem exact_combine (hn : threshold ≤ N) (he : Even N) :
    rebate N + exactRest N ≤ unused N + H N / 10^99 := by
  linarith only [exact_packed hn he,free_cap hn,P13.hpos (above hn)]

theorem exact_compare (hn : threshold ≤ N) (he : Even N) :
    Overlap93.recovered N + uplift N * (oldRegion N).card ≤ charged N :=
  (comparison hn he).trans (add_le_add le_rfl (le_max_left _ _))

theorem signed_segment (hn : threshold ≤ N) (he : Even N) :
    0 ≤ primeMass N + charged N - model N ∧
    primeMass N + charged N - model N ≤ 2 * (H N / 10^241) := by
  have hm : B90N09.mass N = B90N03.negative N + B90N03.falsePlus N + primeMass N :=
    B90N03.rough_eq N
  have h₁ : model N - B90N09.mass N - rebate N ≤ exactRest N := le_max_right _ _
  have h₂ := exact_packed hn he
  rw [free_eq] at h₂
  unfold charged
  constructor <;> linarith only [hm,h₁,h₂,(abs_le.mp (signed_box hn he)).2]

/-- The integer angular count, with the exact multiplicity defect and interior hits. -/
def baseB (N : ℕ) := (model N - charged N) / 2 + A93N10.defect N - (A93N10.hits N).card

theorem angular_segment (hn : threshold ≤ N) (he : Even N) :
    baseB N ≤ (B b170 N:ℝ) ∧ (B b170 N:ℝ) ≤ baseB N + H N / 10^241 := by
  obtain ⟨h,k⟩ := signed_segment hn he
  unfold baseB
  constructor <;> linarith only [h,k,A93N10.bad_exact hn]

/-- New budget, expressed against the same uncorrected Euler mass as Overlap93. -/
def limit (N : ℕ) := 1.53309853345504045394 * H N + 2 * Best93.credit N +
  2 * (A93N10.hits N).card + charged N - correction N - 2 * A93N10.defect N -
  2 * (H N / 10^241)

theorem strict_upgrade (hn : threshold ≤ N) (he : Even N) :
    Overlap93.limit N + uplift N * (oldRegion N).card + 1.94e-38 * H N < limit N := by
  have hc : correction N ≤ loss N * (box N).card :=
    (abs_le.mp (A93N19.small_cost (band N) (band N) hn he)).2
  unfold limit Overlap93.limit
  linarith only [hc,loss_bound hn,(A93N10.defect_bounds hn).2,
    exact_compare hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - mass N * (box N).card)/2 < (D b170 N:ℝ) := by
  have hb := (angular_segment hn he).2
  unfold baseB model at hb
  have h := Best93.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold limit
  linarith only [hb,h]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : mass N * (box N).card ≤ limit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,margin hn he]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + exactRest N < pairWave N 4 + 8 * Close86.gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth Close86.gap
  linarith only [hr,Best93.signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,exact_combine hn he,P13.hpos (above hn)]

#print axioms signed_box
#print axioms exact_combine
#print axioms exact_compare
#print axioms signed_segment
#print axioms angular_segment
#print axioms strict_upgrade
#print axioms margin
#print axioms point
#print axioms wave

/-- Shell cost on the sharper support, net of the two separate local gains. -/
def cost (N : ℕ) := ((tight N).card:ℝ) - 2 * (A93N10.hits N).card - gain N

theorem cost_eq (hn : threshold ≤ N) :
    cost N + ((excess N \ tight N).card:ℝ) + gain N = Close93.cost N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (tight_sub hn))
  rw [Nat.cast_add] at h
  unfold cost Close93.cost
  linarith only [h]

theorem cost_le (hn : threshold ≤ N) (he : Even N) : cost N ≤ Close93.cost N := by
  linarith only [cost_eq hn,gain_nn hn he,Nat.cast_nonneg (α:=ℝ) (excess N \ tight N).card]

theorem shell_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (0.00063478129254886760435532 * H N - cost N)/2 <
      (D b170 N:ℝ) := by
  unfold cost
  linarith only [shell_lower hn he]

/-- Direct entry for a bound on the R93 support. -/
theorem old_point (hn : threshold ≤ N) (he : Even N)
    (h : Close93.cost N ≤ 0.00063478129254886760435532 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [cost_le hn he,h,shell_margin hn he]

/-- These three strict inequalities would have to hold on the same even input. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.00063478129254886760435532 * H N < cost N ∧
    limit N < mass N * (box N).card ∧
    Close93.fourth N + exactRest N < pairWave N 4 := by
  have hg : Close86.gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨by linarith only [hd,shell_margin hn he],by linarith only [hd,margin hn he],
    by linarith only [hg,wave hn he]⟩

def Remaining (N : ℕ) : Prop :=
  cost N ≤ 0.00063478129254886760435532 * H N ∨
  mass N * (box N).card ≤ limit N ∨
  pairWave N 4 ≤ Close93.fourth N + exactRest N ∨ Close93.Remaining N

theorem merged_point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨a,b,c⟩ := obstruction hn he hd
  exact h.elim a.not_ge fun h' ↦ h'.elim b.not_ge fun h'' ↦
    h''.elim c.not_ge fun hc ↦ (Close93.point hn he hc).not_ge hd

theorem includes_overlap (hn : threshold ≤ N) (he : Even N)
    (h : mass N * (box N).card ≤ Overlap93.limit N ∨
      pairWave N 4 ≤ Close93.fourth N + Overlap93.rest N ∨ Close93.Remaining N) :
    Remaining N := by
  rcases h with h|h|h
  · refine .inr (.inl ?_)
    linarith only [h,strict_upgrade hn he,P13.hpos (above hn),
      mul_nonneg (uplift_pos hn).le (Nat.cast_nonneg (α:=ℝ) (oldRegion N).card)]
  · exact .inr (.inr (.inl (h.trans (add_le_add le_rfl
      ((dominates hn he).trans (le_max_left _ _))))))
  exact .inr (.inr (.inr h))

theorem merged (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ merged_point hn he (h N he hn)

#print axioms cost_eq
#print axioms cost_le
#print axioms shell_margin
#print axioms old_point
#print axioms obstruction
#print axioms merged_point
#print axioms includes_overlap
#print axioms merged
end Article169.A94N19
