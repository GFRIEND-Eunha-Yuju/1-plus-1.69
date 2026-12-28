import High100

/-! Integrate the ordered two-prime triangle of A100N02 directly.
The derivative of a finite dilogarithm primitive majorizes the logarithmic
kernel, including the reciprocal-prime error. All three orientations of
each actual high triple retain their original complementary weights. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A101N02
open Finset Real Angle Pricing
open V04 (size)
open C86N05 (strip W)
open A88N05 (region)
open A95N10 (prod logpos term cells count u bill info)
open B95N20 (rate discrepancy)
open A100N02 (modSet triangle cover box core peak actual switched image_peak remainder)
open A99N02 (triples shift label weight)
open private Article169.A94N20.fall Article169.A94N20.eps Article169.A94N20.li
  Article169.A94N20.li_deriv Article169.A94N20.partialLog Article169.A94N20.partial_upper from A94N20
local notation "Li" => Article169.A94N20.li
local notation "L" => Article169.A94N20.partialLog
variable {N : ℕ} {x y : ℝ}

def lo : ℝ := 0.2945
def width : ℝ := 0.7055
def mid : ℝ := 0.35275

def integrand (x : ℝ) := (log ((width-x)/x) + 1/10^36)/x
def primitive (k : ℕ) (x : ℝ) :=
  log (x/width)/10^36 - (log (x/width))^2/2 - Li k (x/width)
def slope (k : ℕ) (x : ℝ) :=
  (1/10^36 - log (x/width) - L k (x/width))/x

private theorem deriv (k : ℕ) (hx : 0 < x) :
    HasDerivAt (primitive k) (slope k x) x := by
  have hw : 0 < width := by norm_num [width]
  have hz := div_pos hx hw
  have g := (hasDerivAt_id' x).div_const width
  have h := g.log hz.ne'
  have hd := ((h.div_const (10^36)).sub ((h.pow 2).div_const 2)).sub
    ((Article169.A94N20.li_deriv k hz).comp x g)
  convert hd using 1
  · rfl
  unfold slope
  field_simp
  ring

private theorem major (k : ℕ) (hx : lo ≤ x) (hu : x ≤ mid) :
    integrand x ≤ slope k x := by
  have hw : 0 < width := by norm_num [width]
  have hp : 0 < x := lt_of_lt_of_le (by norm_num [lo]) hx
  have hz := div_pos hp hw
  have ht : x/width < 1 := (div_lt_one hw).mpr (hu.trans_lt (by norm_num [mid,width]))
  have hr : (width-x)/x = (1-x/width)/(x/width) := by field_simp
  unfold integrand slope
  rw [hr,log_div (sub_pos.mpr ht).ne' hz.ne']
  exact div_le_div_of_nonneg_right
    (by linarith only [Article169.A94N20.partial_upper k hz ht]) hp.le

private theorem ordered_step (k : ℕ) (ha : lo ≤ x) (hab : x ≤ y) (hb : y ≤ mid) :
    integrand y ≤ integrand x ∧ (y-x)*integrand y ≤ primitive k y-primitive k x := by
  have dec {z : ℝ} (hz : lo ≤ z) (hzy : z ≤ y) : integrand y ≤ integrand z := by
    have hp : 0 < z := lt_of_lt_of_le (by norm_num [lo]) hz
    have hq := hp.trans_le hzy
    have hr : 1 ≤ (width-y)/y := by
      rw [le_div_iff₀ hq]
      unfold mid at hb
      unfold width
      linarith
    have hs : (width-y)/y ≤ (width-z)/z := by
      rw [sub_div,sub_div,div_self hq.ne',div_self hp.ne']
      exact sub_le_sub (div_le_div_of_nonneg_left (by norm_num [width]) hp hzy) le_rfl
    unfold integrand
    exact (div_le_div_of_nonneg_left (add_nonneg (log_nonneg hr) (by norm_num)) hp hzy).trans
      (div_le_div_of_nonneg_right (add_le_add (log_le_log (zero_lt_one.trans_le hr) hs) le_rfl) hp.le)
  refine ⟨dec ha hab,?_⟩
  rcases hab.eq_or_lt with rfl|h
  · simp
  have hx : 0 < x := lt_of_lt_of_le (by norm_num [lo]) ha
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (primitive k) (slope k) h
    (fun t ht => (deriv k (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => deriv k (hx.trans ht.1))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((dec (ha.trans ht.1.le) ht.2.le).trans
    ((major k (ha.trans ht.1.le) (ht.2.le.trans hb)).trans hd.le))

private theorem log_lo : 0.6931471805599453094172321214581765680755 ≤ log 2 := by
  have h := Real.sum_range_sub_log_div_le (x:=1/3) (by norm_num) 47
  rw [show (1+(1/3:ℝ))/(1-(1/3:ℝ)) = 2 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1]

private theorem log_hi : log (width/lo) ≤ 0.8736277682012272977868150847342862409302 := by
  have h := Real.sum_range_sub_log_div_le (x:=411/1000) (by norm_num) 56
  rw [show (1+(411/1000:ℝ))/(1-(411/1000:ℝ)) = width/lo by norm_num [width,lo]] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private theorem li_diff : Li 112 (lo/width) - Li 112 (1/2) ≤
    -0.1105427592335653154641010233364962645525 := by
  norm_num [Article169.A94N20.li,lo,width,sum_range_succ]

theorem endpoint :
    primitive 112 mid - primitive 112 lo + Article169.A94N20.eps * integrand lo ≤
      0.03084347249346263924876052849260838908 := by
  have hk : integrand lo ≤ 2 := by
    have h := log_le_sub_one_of_pos (by norm_num [width,lo] : 0 < (width-lo)/lo)
    rw [integrand,div_le_iff₀ (by norm_num [lo] : 0 < lo)]
    exact (add_le_add h le_rfl).trans (by norm_num [width,lo])
  have h₁ := pow_le_pow_left₀ (log_nonneg (by norm_num [width,lo])) log_hi 2
  have h₂ := pow_le_pow_left₀ (by norm_num) log_lo 2
  unfold primitive
  rw [show mid/width = (1:ℝ)/2 by norm_num [mid,width],
    show log (1/2) = -log 2 by rw [one_div,log_inv],
    show log (lo/width) = -log (width/lo) by rw [← log_inv,inv_div]]
  unfold Article169.A94N20.eps
  linarith only [li_diff,hk,h₁,h₂,log_lo,log_hi]

#print axioms endpoint

/-- Reciprocal mass of the original moduli, with the diagonal counted only
on the upper-bound side. The inner endpoint depends on the smaller prime. -/
theorem volume (hn : threshold ≤ N) :
    (∑ s ∈ modSet N, (1:ℝ)/s) ≤ 0.03084347249346263924876052849260838908 := by
  have edge : 0 ≤ integrand mid := by
    rw [integrand,show (width-mid)/mid = 1 by norm_num [width,mid],log_one]
    norm_num [mid]
  have h := Article169.A94N20.fall hn (by norm_num [lo] : 0.087 ≤ lo)
    (by norm_num [lo,mid] : lo ≤ mid) integrand (primitive 112) edge
    (fun _ _ ha hab hb => ordered_step 112 ha hab hb)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (cover hn) (fun _ _ _ => by positivity)) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity)) ?_
  refine le_trans ?_ (h.trans endpoint)
  unfold triangle
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hp
  let T := (strip N 0.2945 0.411).filter fun q =>
    size N p ≤ size N q ∧ size N p + size N q ≤ 0.7055
  have ht : T ⊆ strip N (size N p) (width-size N p) := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,h1,by unfold width; linarith⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) ht
    (fun _ _ _ => by positivity)).trans (B95N20.reciprocal hn
    ((by norm_num [A95N10.d] : A95N10.d ≤ 0.2945).trans ha)
    (by unfold width; linarith))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
  · rw [mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q _ => ?_
    simp [prod,one_div,mul_comm]
  · have hx : 0 < size N p := lt_of_lt_of_le (by norm_num) ha
    unfold W integrand
    field_simp

def rowPrice : ℝ := 0.03084347249346263924876052849260838939

def rows (N : ℕ) := ∑ s ∈ modSet N, u N s * count N s

theorem row_bound (hn : threshold ≤ N) :
    rows N ≤ rowPrice * ((N:ℝ)/log N) := by
  have hl := logpos hn
  have hc := sum_le_sum (s:=modSet N) fun _ hs => A95N10.row hn (mem_filter.mp hs).1
  rw [← mul_sum] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left (volume hn) (by positivity)).trans ?_)
  rw [mul_div_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num [rowPrice]) (by positivity)

/-- Keep both signs. A positive AP discrepancy was charged in full, and
a negative one was dropped. The actual multiplier is in [0,1]. -/
def drift (N : ℕ) :=
  ∑ s ∈ modSet N, (max (discrepancy N s) 0 - u N s * discrepancy N s)

theorem drift_nn (hn : threshold ≤ N) : 0 ≤ drift N := by
  apply sum_nonneg
  intro s hs
  have hi := info hn (mem_filter.mp hs).1
  apply sub_nonneg.mpr
  rcases le_total 0 (discrepancy N s) with h|h
  · exact (mul_le_of_le_one_left h hi.2.2.2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (B95N20.dp.le.trans hi.2.2.1) h).trans (le_max_right _ _)

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, term N x) + drift N ≤ rate N * rows N + H N / 10^241 := by
  have h := B95N20.transfer hn he (T:=(modSet N).filter fun s => 0 ≤ discrepancy N s)
    ((filter_subset _ _).trans (filter_subset _ _))
  have hx : (∑ s ∈ modSet N, max (discrepancy N s) 0) ≤ H N / 10^241 := by
    rw [sum_filter] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) h
    intro s _
    split
    · exact max_eq_left (by assumption)
    · exact max_eq_right (le_of_not_ge (by assumption))
  have hf : ∑ s ∈ modSet N, ∑ x ∈ region {s} (A95N10.P N) N, term N x =
      ∑ x ∈ box N, term N x := by
    simpa [A100N02.box] using Clip94.fibers N (modSet N) (A95N10.P N) (fun _ => True) (term N)
  rw [← hf,drift,rows,mul_sum,← sum_add_distrib]
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl hx)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have heq : ∑ x ∈ region {s} (A95N10.P N) N, term N x = u N s * bill N s := by
    rw [bill,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [A95N10.term,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  rw [heq,discrepancy]
  ring

def reserve (N : ℕ) := drift N + rate N * (rowPrice * ((N:ℝ)/log N) - rows N) +
    rowPrice * A94N20.densitySave N

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reserve N :=
  add_nonneg (add_nonneg (drift_nn hn) (mul_nonneg (B95N20.rate_nn hn he)
    (sub_nonneg.mpr (row_bound hn))))
    (mul_nonneg (by norm_num [rowPrice]) (A94N20.densitySave_nn hn he))

theorem ap (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, term N x) + reserve N ≤
      0.24674777994770111399995413913877516092 * H N := by
  have h : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold A94N20.coeff A94N20.massCap A94N20.excCap at h
  unfold reserve rowPrice
  linarith only [h,transfer hn he,P13.hpos (above hn)]

#print axioms volume
#print axioms ap

/-- The region counts both switched primes and other sifted complements.
Only the image of actual (non-tiny) leading primes is needed. -/
def occupied (N : ℕ) := (peak N \ A97N02.tiny N).image (fun p => N-p)
def rejected (N : ℕ) := core N \ occupied N
def used (N : ℕ) := (core N).biUnion (cells N)
def outside (N : ℕ) := ∑ x ∈ box N \ used N, term N x

theorem used_sub (hn : threshold ≤ N) : used N ⊆ box N := by
  rintro ⟨s,c⟩ hx
  obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hr,e⟩ := mem_filter.mp hx
  obtain ⟨ht,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hc⟩ := mem_product.mp ht
  change s*c = m at e
  subst m
  have low := (mem_filter.mp hm).2
  have pc := (A95N10.pinfo hn hc).1
  have ls : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (info hn hs).1).1
  have h₁ : size N s + size N c ≤ 1 := by
    unfold size
    rw [← add_div,← log_mul (by exact_mod_cast ls.ne') (by exact_mod_cast pc.ne_zero),
      ← Nat.cast_mul,div_le_iff₀ (logpos hn),one_mul]
    exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos ls pc.pos)) (Nat.cast_le.mpr hb)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hs,
    fun p hp hd => low p hp (dvd_mul_of_dvd_left hd c),
    by linarith only [h₁,low c pc (dvd_mul_left c s)]⟩,hc⟩,hb⟩

theorem outside_nn (hn : threshold ≤ N) : 0 ≤ outside N := by
  apply sum_nonneg
  intro x hx
  obtain ⟨h,hx⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  obtain ⟨hs,hc⟩ := mem_product.mp h
  exact A95N10.nn hn (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs).1,hc⟩,hx⟩)

theorem occupied_sub (hn : threshold ≤ N) : occupied N ⊆ core N := by
  intro m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  exact switched hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2

theorem peak_partition (hn : threshold ≤ N) :
    (peak N).card + (rejected N).card =
      (core N).card + (peak N ∩ A97N02.tiny N).card := by
  have hi : Set.InjOn (fun p : ℕ => N-p) ↑(peak N \ A97N02.tiny N) := by
    intro p hp q hq e
    have aux {r : ℕ} (hr : r ∈ peak N \ A97N02.tiny N) : r < N :=
      (A99N05.prime_left (mem_filter.mp (mem_sdiff.mp hr).1).1).2.1
    change N-p = N-q at e
    have := aux hp
    have := aux hq
    omega
  have h := card_sdiff_add_card_eq_card (occupied_sub hn)
  change (rejected N).card + (occupied N).card = (core N).card at h
  rw [occupied,card_image_of_injOn hi] at h
  have h' := card_sdiff_add_card_inter (peak N) (A97N02.tiny N)
  omega

def overcount (N : ℕ) :=
  outside N + B95N20.excess N (core N) + (rejected N).card

theorem overcount_nn (hn : threshold ≤ N) : 0 ≤ overcount N :=
  add_nonneg (add_nonneg (outside_nn hn) (B95N20.excess_nn hn (filter_subset _ _)))
    (Nat.cast_nonneg _)

/-- Interface for a sharper AP estimate on the very same region. -/
theorem switched_count (hn : threshold ≤ N) :
    ((actual N).card:ℝ) + overcount N ≤
      (∑ x ∈ box N, term N x) + H N / 10^150 := by
  have hi : (actual N).card = (peak N).card := by
    rw [← image_peak,card_image_of_injOn (A99N02.unique.mono
      (show (↑(actual N) : Set A99N02.Triple) ⊆ ↑(triples N) from fun _ ht => (mem_filter.mp ht).1))]
  have hc := congrArg (fun a : ℕ => (a:ℝ)) (peak_partition hn)
  simp only [Nat.cast_add] at hc
  have ht : ((peak N ∩ A97N02.tiny N).card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (A97N02.tiny_le hn)
  have hu : ((core N).card:ℝ) + B95N20.excess N (core N) ≤
      ∑ x ∈ used N, term N x := B95N20.subtotal hn (filter_subset _ _)
  have he : outside N + (∑ x ∈ used N, term N x) = ∑ x ∈ box N, term N x :=
    sum_sdiff (used_sub hn)
  rw [hi,overcount]
  linarith only [hc,ht,hu,he]

def credit (N : ℕ) := 18 * (reserve N + overcount N)

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  mul_nonneg (by norm_num) (add_nonneg (reserve_nn hn he) (overcount_nn hn))

theorem triple_count (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + (reserve N + overcount N) ≤
      0.246747779947701113999954139138775161 * H N := by
  linarith only [ap hn he,switched_count hn,P13.hpos (above hn)]

theorem actual_weight (N : ℕ) :
    (∑ t ∈ actual N, weight (label N t)) = (actual N).card * (18:ℝ) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ ht => A100N02.full_price ht

theorem actual_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ actual N, weight (label N t)) + credit N ≤
      4.441460039058620051999174504497952898 * H N := by
  rw [actual_weight,credit]
  linarith only [triple_count hn he]

theorem retained (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 + credit N ≤
      remainder N + 4.441460039058620051999174504497952898 * H N := by
  rw [A100N02.rank_exact,add_assoc]
  exact add_le_add le_rfl (actual_bound hn he)

theorem reduced_bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 ≤
      remainder N + 4.441460039058620051999174504497952898 * H N :=
  (le_add_of_nonneg_right (credit_nn hn he)).trans (retained hn he)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (8.636914845196026155651625495502047102 * H N + Rank100.credits N + credit N -
      A99N13.tailDebt N - remainder N) / 18 < (D b170 N:ℝ) := by
  linarith only [Rank100.rank3 hn he,retained hn he]

#print axioms switched_count
#print axioms actual_bound
#print axioms credit_nn
#print axioms reduced_bound
#print axioms margin

/-! An extra saving from the spacing of the genuine shifted primes.
For each occupied complement m, the possible larger complements are
bounded using primes up to N-m. This removes log N from the denominator
of the unrestricted-integer spacing bound. -/
open private Article169.A93N12.prime_count from A93N12

def stretch : ℝ := 1.000000000000000000000000000000000011

private theorem leading {m : ℕ} (hm : m ∈ occupied N) :
    (N-m).Prime ∧ Sector.tiny N < ((N-m:ℕ):ℝ) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨h,ht⟩ := mem_sdiff.mp hp
  obtain ⟨pp,pl,_⟩ := A99N05.prime_left (mem_filter.mp h).1
  rw [Nat.sub_sub_self pl.le]
  exact ⟨pp,lt_of_not_ge fun hh => ht (mem_Icc.mpr ⟨pp.one_le,Nat.le_floor hh⟩)⟩

private theorem occupied_lt (hn : threshold ≤ N) {m : ℕ} (hm : m ∈ occupied N) :
    1 < m ∧ m < N :=
  mem_Ioo.mp (mem_filter.mp (mem_filter.mp (occupied_sub hn hm)).1).1

theorem local_count (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ occupied N)
    {m : ℕ} (hm : m ∈ T) (hmin : ∀ r ∈ T, m ≤ r) :
    (T.card:ℝ) ≤ stretch * (N:ℝ) * (1-size N m) := by
  let X : ℝ := ((N-m:ℕ):ℝ)
  have hL := logpos hn
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  obtain ⟨h0,hl⟩ := occupied_lt hn (ht hm)
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt h0)
  have hX : 2 ≤ X := by unfold X; exact_mod_cast (leading (ht hm)).1.two_le
  have htiny : 0 < Sector.tiny N := lt_trans (rpow_pos_of_pos hN _) (F05.pow_lt_tiny hn)
  have hx : (1 - 1/10^236) * log N ≤ log X :=
    (D89N06.tiny_log_fine hn).trans (log_le_log htiny (leading (ht hm)).2.le)
  have hlog : 10^38 ≤ log X := by linarith only [hx,Grid80.tall hn]
  have hi : Set.InjOn (fun r : ℕ => N-r) ↑T := by
    intro a ha b hb h
    have := (occupied_lt hn (ht ha)).2
    have := (occupied_lt hn (ht hb)).2
    change N-a = N-b at h
    omega
  have hcount := Article169.A93N12.prime_count hX hlog
    (T.image (fun r => N-r)) (by
      intro p hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      exact ⟨(leading (ht hr)).1,Nat.cast_le.mpr (Nat.sub_le_sub_left (hmin r hr) N)⟩)
  rw [card_image_of_injOn hi] at hcount
  have hb : (T.card:ℝ) * log N ≤ stretch * X := by
    unfold stretch
    linarith only [hcount,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) T.card),hX]
  have h := log_le_sub_one_of_pos (div_pos hp hN)
  rw [log_div hp.ne' hN.ne',le_sub_iff_add_le,le_div_iff₀ hN] at h
  have hdist : X / log N ≤ (N:ℝ) * (1-size N m) := by
    unfold X size
    rw [Nat.cast_sub hl.le]
    field_simp
    linarith only [h]
  rw [mul_assoc]
  refine ((le_div_iff₀ hL).mpr hb).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdist (by norm_num [stretch])

theorem quadratic (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ occupied N) :
    (T.card:ℝ) * ((T.card:ℝ)+1) ≤ stretch * N * B95N20.excess N T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp [B95N20.excess]
    obtain ⟨m,hm,hmin⟩ := T.exists_min_image id hne
    have hc := local_count hn ht hm hmin
    have hi := ih (T.erase m) (erase_ssubset hm) ((erase_subset m T).trans ht)
    rw [← card_erase_add_one hm,Nat.cast_add,Nat.cast_one] at hc ⊢
    unfold B95N20.excess at hi ⊢
    rw [← add_sum_erase _ _ hm]
    linarith only [hi,hc]

theorem occupied_excess (hn : threshold ≤ N) :
    ((occupied N).card:ℝ)^2 ≤ stretch * N * B95N20.excess N (core N) := by
  have h : B95N20.excess N (occupied N) ≤ B95N20.excess N (core N) := by
    have he : B95N20.excess N (rejected N) + B95N20.excess N (occupied N) =
        B95N20.excess N (core N) := sum_sdiff (occupied_sub hn)
    have hs : rejected N ⊆ B95N20.triples N :=
      sdiff_subset.trans (show core N ⊆ B95N20.triples N from filter_subset _ _)
    linarith only [he,B95N20.excess_nn hn hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by unfold stretch; positivity))
  linarith only [quadratic hn (Subset.refl (occupied N)),Nat.cast_nonneg (α:=ℝ) (occupied N).card]

#print axioms quadratic
#print axioms occupied_excess

def cap (N : ℕ) := 0.246747779947701113999954139138775161 * H N
def rest (N : ℕ) := reserve N + outside N + (rejected N).card

/-- The linear estimate retains the observed excess. Its alternative
eliminates the unknown number of occupied rows by a tangent to t².
The two estimates share the same rows and hence are combined by max. -/
def floorGain (N : ℕ) :=
  cap N * (cap N - 2 * (H N / 10^150)) / (stretch * N + 2 * cap N)
def lifted (N : ℕ) :=
  floorGain N + stretch * N * rest N / (stretch * N + 2 * cap N)
def best (N : ℕ) := max (credit N) (18 * lifted N)

theorem floor_pos (hn : threshold ≤ N) : 0 < floorGain N := by
  have h := P13.hpos (above hn)
  have hc : 0 < cap N := by unfold cap; positivity
  have hd : 0 < cap N - 2 * (H N / 10^150) := by unfold cap; linarith only [h]
  exact div_pos (mul_pos hc hd) (by unfold stretch; positivity)

theorem best_lower (hn : threshold ≤ N) (he : Even N) : 18 * floorGain N ≤ best N := by
  have h := P13.hpos (above hn)
  have hr : 0 ≤ rest N := add_nonneg (add_nonneg (reserve_nn hn he) (outside_nn hn))
    (Nat.cast_nonneg _)
  refine le_trans ?_ (le_max_right _ _)
  unfold lifted
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by unfold cap stretch; positivity))
    (by norm_num)

theorem best_pos (hn : threshold ≤ N) (he : Even N) : 0 < best N :=
  (mul_pos (by norm_num) (floor_pos hn)).trans_le (best_lower hn he)

private theorem count_le (hn : threshold ≤ N) :
    ((actual N).card:ℝ) ≤ (occupied N).card + H N / 10^150 := by
  have hi : (actual N).card = (peak N).card := by
    rw [← image_peak,card_image_of_injOn (A99N02.unique.mono
      (show (↑(actual N) : Set A99N02.Triple) ⊆ ↑(triples N) from fun _ ht => (mem_filter.mp ht).1))]
  have hp := peak_partition hn
  have hr : (rejected N).card + (occupied N).card = (core N).card :=
    card_sdiff_add_card_eq_card (occupied_sub hn)
  have hc : (actual N).card = (occupied N).card + (peak N ∩ A97N02.tiny N).card := by omega
  rw [hc,Nat.cast_add]
  exact add_le_add le_rfl ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (A97N02.tiny_le hn))

theorem lifted_bound (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + lifted N ≤ cap N := by
  have hp := P13.hpos (above hn)
  have hc : 0 < cap N := by unfold cap; positivity
  have ht : 0 ≤ stretch * N := by unfold stretch; positivity
  have hu : ((actual N).card:ℝ) + rest N + B95N20.excess N (core N) ≤ cap N := by
    have h := triple_count hn he
    unfold overcount at h
    unfold rest cap
    linarith only [h]
  unfold lifted floorGain
  rw [← add_div,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu ht,occupied_excess hn,
    mul_le_mul_of_nonneg_left (count_le hn) hc.le,sq_nonneg (((occupied N).card:ℝ)-cap N)]

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ actual N, weight (label N t)) + best N ≤
      4.441460039058620051999174504497952898 * H N := by
  rw [best,add_max,max_le_iff]
  refine ⟨actual_bound hn he,?_⟩
  rw [actual_weight]
  have h := lifted_bound hn he
  unfold cap at h
  linarith only [h]

theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 + best N ≤
      remainder N + 4.441460039058620051999174504497952898 * H N := by
  rw [A100N02.rank_exact,add_assoc]
  exact add_le_add le_rfl (sharp hn he)

theorem sharp_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (8.636914845196026155651625495502047102 * H N + Rank100.credits N + best N -
      A99N13.tailDebt N - remainder N) / 18 < (D b170 N:ℝ) := by
  linarith only [Rank100.rank3 hn he,rank3 hn he]

#print axioms best_pos
#print axioms sharp
#print axioms rank3
#print axioms sharp_margin

/-- An explicit saving independent of all observed ranks, discrepancies
and complement sets. Only the lower bound for the singular series enters. -/
theorem explicit_gain (hn : threshold ≤ N) (he : Even N) :
    0.712348262836693844034566661741806629 * (H N / (log N)^2) < best N := by
  have hh := P13.hpos (above hn)
  have hL := logpos hn
  have hc : (65:ℝ)/100 * N ≤ H N * (log N)^2 := by
    rw [H,div_mul_cancel₀ _ (pow_ne_zero 2 hL.ne')]
    exact mul_le_mul_of_nonneg_right (Sector.cn N).le (Nat.cast_nonneg _)
  have hs : (10:ℝ)^80 ≤ (log N)^2 :=
    (show (10:ℝ)^80 ≤ ((10:ℝ)^40)^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (Grid80.tall hn) 2)
  have hd : 0 < stretch * N + 2 * cap N := by unfold stretch cap; positivity
  refine lt_of_lt_of_le ?_ (best_lower hn he)
  rw [floorGain,← mul_div_assoc,← mul_div_assoc,div_lt_div_iff₀ (sq_pos_of_pos hL) hd]
  unfold stretch cap
  linarith only [mul_le_mul_of_nonneg_left hc hh.le,
    mul_le_mul_of_nonneg_left hs (sq_nonneg (H N)),sq_pos_of_pos hh]

theorem explicit_high (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ actual N, weight (label N t)) +
      0.712348262836693844034566661741806629 * (H N / (log N)^2) <
        4.441460039058620051999174504497952898 * H N :=
  lt_of_lt_of_le (add_lt_add_right (explicit_gain hn he) _) (sharp hn he)

#print axioms explicit_gain
#print axioms explicit_high
end Article169.A101N02
