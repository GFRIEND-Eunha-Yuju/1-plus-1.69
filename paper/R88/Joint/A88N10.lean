import Close87

/-! Weighted switching for the triangle between the first and central bands.
Use the Rosser estimate of C86N10 on the positive discrepancies only.
This permits the full two-coordinate price with a single error term. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A88N10
open Real Finset
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open V04 (size)
open A85N11 (adjusted)
open C86N05 (strip W strip_mass)
open C86N10 (Good big partners region largeSurvivors)
open A86N09 (z)
open private Article169.C86N01.good from C86N01
variable {N p r s q m : ℕ} {a b x y : ℝ}

def target (N : ℕ) := (Panel87.remaining N).filter fun p => Base60.b N p = 0
def fee (x y : ℝ) := min (x-0.1165) (x+y-0.411)
def ker (x y : ℝ) := fee x y / (x*y*(1-x-y))
def foot (x : ℝ) := max x (0.45-x)
def top (x : ℝ) := (1-x)/2
def ys (N r : ℕ) := (strip N (foot (size N r)) (top (size N r))).filter
  fun s => r ≤ s ∧ r*s ≤ N
abbrev Idx := (Σ _ : ℕ, ℕ)
def box (N : ℕ) := (strip N 0.16935 0.2945).sigma (ys N)
def prod (i : Idx) := i.1*i.2
def price (N : ℕ) (i : Idx) := fee (size N i.1) (size N i.2)
def events (N m : ℕ) := (partners N m).filter fun t => (N-m*t).Prime ∧ z N < N-m*t
def baseline (N m : ℕ) := 8.001618 * CN N / log N * (partners N m).card
def actual (N m : ℕ) := ((events N m).card:ℝ)

lemma data {i : Idx} (hi : i ∈ box N) :
    i.1.Prime ∧ i.2.Prime ∧ i.1 ≤ i.2 ∧ i.1*i.2 ≤ N ∧
    0.16935 ≤ size N i.1 ∧ size N i.1 ≤ 0.2945 ∧
    foot (size N i.1) ≤ size N i.2 ∧ size N i.2 ≤ top (size N i.1) := by
  obtain ⟨hr,hs⟩ := mem_sigma.mp hi
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
  obtain ⟨hs,h3,h4⟩ := mem_filter.mp hs
  obtain ⟨hs,h5,h6⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp hr).2,(mem_filter.mp hs).2,h3,h4,h1,h2,h5,h6⟩

lemma bounds (ha : 0.16935 ≤ x) (hb : x ≤ 0.2945) (hl : foot x ≤ y) (hu : y ≤ top x) :
    0 ≤ fee x y ∧ fee x y ≤ 1 ∧ 0.33 ≤ 1-x-y ∧ 0 < x ∧ 0 < y := by
  rw [foot,max_le_iff] at hl
  unfold top at hu
  unfold fee
  exact ⟨le_min (by linarith) (by linarith),min_le_of_left_le (by linarith),
    by linarith,by linarith,by linarith⟩

lemma ready (hn : threshold ≤ N) : Good N ((box N).image prod) := by
  intro m hm
  obtain ⟨⟨r,s⟩,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,ps,_,hN,hl,_,hs,_⟩ := data hi
  change 0.16935 ≤ size N r at hl
  change foot (size N r) ≤ size N s at hs
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hr := C86N10.eligible hn pr ((le_div_iff₀ hL).mp
    (show 0.166633 ≤ size N r by linarith only [hl]))
  have hs' := C86N10.eligible hn ps ((le_div_iff₀ hL).mp
    (show 0.166633 ≤ size N s from le_trans (by linarith only [hl] : 0.166633 ≤ size N r)
      ((le_max_left _ _).trans hs)))
  exact ⟨hr.1.trans_le (Nat.le_mul_of_pos_right _ ps.pos),hN,
    fun q hw => (hr.2 q hw).mul_left (hs'.2 q hw)⟩

lemma injective (N : ℕ) : Set.InjOn prod ↑(box N) := by
  rintro ⟨r,s⟩ hi ⟨u,v⟩ hj eq
  obtain ⟨pr,ps,hrs,_⟩ := data hi
  obtain ⟨pu,pv,huv,_⟩ := data hj
  change r*s = u*v at eq
  change r.Prime at pr
  change s.Prime at ps
  change u.Prime at pu
  change v.Prime at pv
  change r ≤ s at hrs
  change u ≤ v at huv
  have hru : u ≤ r := by
    rcases pr.dvd_mul.mp (show r ∣ u*v by rw [←eq]; exact dvd_mul_right _ _) with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq pr pu).mp h).symm.le
    exact huv.trans ((Nat.prime_dvd_prime_iff_eq pr pv).mp h).symm.le
  have h : r ≤ u := by
    rcases pu.dvd_mul.mp (show u ∣ r*s by rw [eq]; exact dvd_mul_right _ _) with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq pu pr).mp h).symm.le
    exact hrs.trans ((Nat.prime_dvd_prime_iff_eq pu ps).mp h).symm.le
  obtain rfl := h.antisymm hru
  obtain rfl := Nat.eq_of_mul_eq_mul_left pr.pos eq
  rfl

lemma excess (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : Good N S) :
    ∑ m ∈ S, (actual N m - baseline N m) ≤ H N / 10^241 := by
  have eq : ((region N S).card:ℝ) = ∑ m ∈ S, ((partners N m).card:ℝ) := by
    rw [C86N10.region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have eq' : ((largeSurvivors N S).card:ℝ) = ∑ m ∈ S, actual N m := by
    simp only [largeSurvivors,C86N10.survivors,C86N10.region,filter_filter]
    rw [← sum_boole,sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_boole,actual,events,partners,filter_filter]
    simp only [and_assoc]
  have h : ((largeSurvivors N S).card:ℝ) ≤ 8.001618 * CN N / log N * (region N S).card +
      H N / 10^241 := by
    have e : ((largeSurvivors N S).card:ℝ) =
        ∑ t ∈ largeSurvivors N S, Product85.payment N (A86N09.weight N) t := by
      unfold largeSurvivors
      rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht =>
        C86N10.prime_eq hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)]
      simp
    rw [e]
    refine (sum_le_sum_of_subset_of_nonneg
      (show largeSurvivors N S ⊆ region N S from fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1)
      ?_).trans (C86N10.switch_bound hn he hs)
    intro t ht _
    refine le_trans ?_ (C86N10.dominates hn ht)
    unfold siftInd
    split <;> norm_num
  unfold baseline
  rw [sum_sub_distrib,←eq',sub_le_iff_le_add',← mul_sum,←eq]
  exact h

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ box N, price N i * actual N (prod i)) ≤
      (∑ i ∈ box N, price N i * baseline N (prod i)) + H N / 10^241 := by
  let d (i : Idx) := actual N (prod i) - baseline N (prod i)
  let S := (box N).filter fun i => 0 < d i
  have hs : S ⊆ box N := filter_subset _ _
  have h := excess hn he (S:=S.image prod)
    (fun m hm => ready hn m (image_mono prod hs hm))
  rw [sum_image ((injective N).mono (show (↑S : Set Idx) ⊆ ↑(box N) from hs))] at h
  apply sub_le_iff_le_add'.mp
  rw [← sum_sub_distrib]
  refine le_trans ?_ h
  unfold S
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,h1,h2,h3,h4⟩ := data hi
  obtain ⟨h0,hp,_⟩ := bounds h1 h2 h3 h4
  rw [← mul_sub]
  change price N i * d i ≤ if 0 < d i then d i else 0
  split
  · exact mul_le_of_le_one_left (by assumption : 0 < d i).le hp
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_gt (by assumption))

#print axioms weighted

/-- The opening (r,s,t) has lower face x+y > 0.45, including the
part where the larger of the first two factors is still below 0.2945. -/
theorem cover (hn : threshold ≤ N) (hp : p ∈ target N) (hz : z N < p) :
    ∃ i ∈ box N, adjusted N p ≤ price N i ∧
      ∃ q ∈ events N (prod i), N-prod i*q = p := by
  obtain ⟨hm,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hu,ho⟩ := Panel87.shape hn hm
  obtain ⟨_,hi,hmin,⟨v,hv,hv'⟩,_⟩ := ho.resolve_right (by omega)
  have ht : p ∈ B86N11.thin N := mem_filter.mpr ⟨hl,by omega⟩
  have hh : p ∈ C86N01.blank N := mem_filter.mpr ⟨ht,hb,hu⟩
  obtain ⟨hc,_,hscore,_⟩ := Article169.C86N01.good hn hh
  obtain ⟨pp,hpN,_,_,hsq⟩ :=
    Exceptions.conditions (mem_inter.mp hc).2 (mem_filter.mp (mem_inter.mp hc).1).2
  have hsort := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup
    hsq.nodup_primeFactorsList).pairwise
  have ht' := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hpN)
  obtain ⟨r,s,t,heq⟩ : ∃ r s t, (N-p).primeFactorsList = [r,s,t] := by
    match h : (N-p).primeFactorsList with
    | [r,s,t] => exact ⟨r,s,t,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [h] at hi
  rw [heq] at hsort ht'
  have hrs := (List.pairwise_cons.mp hsort).1 s (by simp)
  have hst := (List.pairwise_cons.mp hsort.tail).1 t (by simp)
  have hprod : r*s*t = N-p := by simpa [mul_assoc] using ht'
  have hfac (v : ℕ) (hv : v ∈ [r,s,t]) : v ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [heq])
  have hrf := hfac r (by simp)
  have pr := Nat.prime_of_mem_primeFactors hrf
  have ps := Nat.prime_of_mem_primeFactors (hfac s (by simp))
  have pt := Nat.prime_of_mem_primeFactors (hfac t (by simp))
  have mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : size N a ≤ size N b :=
    div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab))
      (log_natCast_nonneg N)
  have hlo := hmin.trans (mono (Nat.minFac_pos _) (Nat.minFac_le_of_dvd pr.one_lt
    (Nat.mem_primeFactors.mp hrf).2.1))
  have hvmin : r ≤ v := by
    have h := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hv
    rw [heq] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have hhi := (mono pr.pos hvmin).trans_lt hv'
  have hr0 : C86N05.lo ≤ size N r := by unfold C86N05.lo; linarith only [hlo]
  have hs0 := mono pr.pos hrs.le
  have hs1 := mono ps.pos hst.le
  have hxy : 0.45 < size N r + size N s := by
    have hno := (Cut87.support hn (mem_sdiff.mp (mem_sdiff.mp hm).1).1).2.2.1
    rw [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at hno
    exact lt_of_not_ge fun h => hno (mem_filter.mpr
      ⟨ht,r,s,t,pr,ps,pt,hrs,hst,hprod.symm,hr0,h⟩)
  have hlt : r*s*t < N := hprod.trans_lt (Nat.sub_lt (pp.pos.trans hpN) pp.pos)
  have htN := (Nat.le_mul_of_pos_left t (Nat.mul_pos pr.pos ps.pos)).trans_lt hlt
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have he : size N (N-p) = size N r + size N s + size N t := by
    rw [← hprod]
    unfold size
    rw [Nat.cast_mul,Nat.cast_mul,log_mul (mul_pos (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr ps.pos)).ne' (Nat.cast_pos.mpr pt.pos).ne',
      log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']
    ring
  have hsum : size N r + size N s + size N t < 1 := by
    rw [← he,size,div_lt_one hL]
    exact log_lt_log (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpN))
      (Nat.cast_lt.mpr (Nat.sub_lt (pp.pos.trans hpN) pp.pos))
  have htbig : t ∈ big N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr htN,pt⟩,
    (lt_div_iff₀ hL).mp (show 0.33333329 < size N t by
      linarith only [hs0,hs1,he,Band59.cut hn hc])⟩
  have hr : r ∈ primes N := mem_filter.mpr ⟨mem_range.mpr (hrs.trans (hst.trans htN)),pr⟩
  have hs : s ∈ primes N := mem_filter.mpr ⟨mem_range.mpr (hst.trans htN),ps⟩
  have hev : N-r*s*t = p := by omega
  refine ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,hlo,hhi.le⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hs,max_le hs0 (by dsimp; linarith only [hxy]),
      by change size N s ≤ (1-size N r)/2; linarith only [hsum,hs1]⟩,hrs.le,
      (Nat.le_mul_of_pos_right _ pt.pos).trans hlt.le⟩⟩,?_,t,
    mem_filter.mpr ⟨mem_filter.mpr ⟨htbig,hlt.le⟩,show (N-r*s*t).Prime by rwa [hev],
      show z N < N-r*s*t by omega⟩,hev⟩
  refine le_min ?_ (C86N05.two_debits hn ht pr ps pt hrs hst hprod.symm hr0)
  have hcost : 0.2945-size N r ≤ Base57.cost N p :=
    (le_max_right _ _).trans (single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _) hrf)
  unfold Base57.score at hscore
  change adjusted N p ≤ size N r - 0.1165
  linarith only [hscore,hcost]

lemma box_nn {i : Idx} (hi : i ∈ box N) : 0 ≤ price N i := by
  obtain ⟨_,_,_,_,h1,h2,h3,h4⟩ := data hi
  exact (bounds h1 h2 h3 h4).1

def out (N : ℕ) (i : Idx) := (events N (prod i)).image (fun q => N-prod i*q)

theorem charge (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (target N) ≤ (z N:ℝ)+1 +
      ((∑ i ∈ box N, price N i * baseline N (prod i)) + H N / 10^241) := by
  let f (i : Idx) (p : ℕ) := if p ∈ out N i then price N i else 0
  have hfn : ∀ i ∈ box N, ∀ p, 0 ≤ f i p :=
    fun _ hi _ => ite_nonneg (box_nn hi) le_rfl
  have h : Cut87.bill N (target N) ≤
      ∑ p ∈ target N, ((if p ∈ range (z N+1) then (1:ℝ) else 0) +
        ∑ i ∈ box N, f i p) := by
    refine sum_le_sum fun p hp => ?_
    by_cases hz : z N < p
    · obtain ⟨i,hi,hp',q,hq,eq⟩ := cover hn hp hz
      refine le_add_of_nonneg_of_le (by split <;> norm_num) (le_trans ?_
        (single_le_sum (f:=fun i => f i p) (fun i hi => hfn i hi p) hi))
      simpa only [f,ite_eq_left (show p ∈ out N i from mem_image.mpr ⟨q,hq,eq⟩)] using hp'
    rw [ite_eq_left (mem_range.mpr (by omega : p < z N+1))]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun i hi => hfn i hi p))
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    obtain ⟨hl,hu,_⟩ := Panel87.shape hn hm
    have hh : p ∈ C86N01.blank N := mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,hu⟩
    have h0 := (Article169.C86N01.good hn hh).2.2.1
    have hn' : 0 ≤ Base57.cost N p := sum_nonneg fun _ _ => le_max_left _ _
    unfold Base57.score at h0
    linarith only [h0,hn']
  refine h.trans ?_
  rw [sum_add_distrib,sum_boole,sum_comm]
  apply add_le_add
  · have h' := card_le_card (show ((target N).filter fun p => p ∈ range (z N+1)) ⊆
        range (z N+1) from fun _ hp => (mem_filter.mp hp).2)
    rw [card_range] at h'; exact_mod_cast h'
  refine le_trans ?_ (weighted hn he)
  refine sum_le_sum fun i hi => ?_
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card
    (show ((target N).filter fun p => p ∈ out N i) ⊆ out N i from
      fun _ hp => (mem_filter.mp hp).2)).trans card_image_le)) (box_nn hi)

#print axioms charge

lemma per_row (hn : threshold ≤ N) {r s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (h0 : 0 < 1-size N r-size N s) :
    ((partners N (r*s)).card:ℝ) ≤
      1.00002 * (N:ℝ) / (r*s:ℕ) / ((1-size N r-size N s) * log N) := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hn0 : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hn0.ne',Nat.cast_mul,log_mul hr0.ne' hs0.ne',size,size,
      sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
    ring
  rcases (partners N (r*s)).eq_empty_or_nonempty with hh|⟨t,ht⟩
  · rw [hh,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hb,hb'⟩ := mem_filter.mp ht
  have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hb).1).2.pos
  have hlog : 0.33333329 * log N < log ((N:ℝ)/(r*s:ℕ)) :=
    (mem_filter.mp hb).2.trans_le (log_le_log ht0
      ((le_div_iff₀ hn0).mpr (by rw [mul_comm]; exact_mod_cast hb')))
  have hlt := Grid80.tall hn
  rw [le_div_iff₀ (mul_pos h0 hL),eq,mul_div_assoc]
  apply A86N16.prime_count
    (by linarith only [hlt,hlog,log_le_sub_one_of_pos (div_pos hN hn0)])
    (by linarith only [hlt,hlog])
  intro i hi
  obtain ⟨hi,hri⟩ := mem_filter.mp hi
  refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(le_div_iff₀ hn0).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hri

lemma W_nn (N r : ℕ) : 0 ≤ W N r :=
  div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)

lemma pointwise (hn : threshold ≤ N) {i : Idx} (hi : i ∈ box N) :
    price N i * baseline N (prod i) ≤
      (8.001618 * 1.00002) * H N * (W N i.1 * (W N i.2 * ker (size N i.1) (size N i.2))) := by
  obtain ⟨pr,ps,_,_,h1,h2,h3,h4⟩ := data hi
  obtain ⟨_,_,h0,hx,hy⟩ := bounds h1 h2 h3 h4
  have hz : 0 < 1-size N i.1-size N i.2 := by linarith only [h0]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (per_row hn pr ps hz)
    (show 0 ≤ 8.001618 * CN N / log N by positivity)) (box_nn hi)).trans_eq ?_
  rw [price,ker,H,W,W,Nat.cast_mul]
  have hr : 0 < (i.1:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs : 0 < (i.2:ℝ) := Nat.cast_pos.mpr ps.pos
  field_simp

def inner (N : ℕ) (x : ℝ) :=
  ∑ s ∈ strip N (foot x) (top x), W N s * ker x (size N s)

def volume (N : ℕ) :=
  ∑ r ∈ strip N 0.16935 0.2945, W N r * inner N (size N r)

theorem reduction (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (target N) ≤ (8.001618 * 1.00002) * H N * volume N + H N / 10^98 := by
  have hp := P13.hpos (above hn)
  have h := sum_le_sum (s:=box N) (fun _ h => pointwise hn h)
  rw [← mul_sum] at h
  conv_rhs at h => rw [box,sum_sigma]
  have hi : (∑ r ∈ strip N 0.16935 0.2945, ∑ s ∈ ys N r,
      W N r * (W N s * ker (size N r) (size N s))) ≤ volume N := by
    refine sum_le_sum fun r hr => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (W_nn _ _)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro s hs _
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
    obtain ⟨hf,_,hz,hx,hy⟩ := bounds ha hb hl hu
    exact mul_nonneg (W_nn _ _) (div_nonneg hf (mul_nonneg (mul_pos hx hy).le (by linarith)))
  have hm := h.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  linarith only [hp,hm,charge hn he,Product86.cutoff_small hn]

#print axioms reduction

def eps : ℝ := 1/10^14
lemma mass (hn : threshold ≤ N) {S : Finset ℕ} (ha : 0.10 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) : ∑ r ∈ S, W N r ≤ b-a+eps :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => W_nn _ _)).trans (strip_mass hn ha hab)

lemma rise (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b)
    (f F : ℝ → ℝ) (h0 : 0 ≤ f a)
    (ht : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      f u ≤ f v ∧ (v-u)*f u ≤ F v-F u) :
    (∑ r ∈ strip N a b, W N r * f (size N r)) ≤ F b-F a+eps*f b := by
  suffices ∀ S : Finset ℕ, ∀ l, a ≤ l → l ≤ b → S ⊆ strip N l b →
      (∑ r ∈ S, W N r * f (size N r)) + (b-l+eps-∑ r ∈ S, W N r)*f l ≤ F b-F l+eps*f b by
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (mass hn ha hab (Subset.refl _))) h0)).trans
      (this _ a le_rfl hab (Subset.refl _))
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro l hl hb hs
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hh := ht l b hl hb le_rfl
      linarith only [hh.2,mul_le_mul_of_nonneg_left hh.1 (by norm_num [eps] : 0 ≤ eps)]
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image (size N) hne
    obtain ⟨_,hlp,hpb⟩ := mem_filter.mp (hs hp)
    have sub : S ⊆ strip N (size N p) b := by
      intro r hr
      obtain ⟨hm,_,hu⟩ := mem_filter.mp (hs hr)
      exact mem_filter.mpr ⟨hm,hmin r hr,hu⟩
    have hi := ih (S.erase p) (erase_ssubset hp) _ (hl.trans hlp) hpb ((erase_subset p S).trans sub)
    have hh := ht l (size N p) hl hlp hpb
    have hd := mul_nonneg (sub_nonneg.mpr (mass hn ((ha.trans hl).trans hlp) hpb sub))
      (sub_nonneg.mpr hh.1)
    rw [← add_sum_erase S (W N) hp] at hd ⊢
    rw [← add_sum_erase S (fun r => W N r * f (size N r)) hp]
    linarith only [hd,hi,hh.2]

lemma fall (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b)
    (f F : ℝ → ℝ) (h0 : 0 ≤ f b)
    (ht : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      f v ≤ f u ∧ (v-u)*f v ≤ F v-F u) :
    (∑ r ∈ strip N a b, W N r * f (size N r)) ≤ F b-F a+eps*f a := by
  suffices ∀ S : Finset ℕ, ∀ l, a ≤ l → l ≤ b → S ⊆ strip N a l →
      (∑ r ∈ S, W N r * f (size N r)) + (l-a+eps-∑ r ∈ S, W N r)*f l ≤ F l-F a+eps*f a by
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (mass hn ha hab (Subset.refl _))) h0)).trans
      (this _ b hab le_rfl (Subset.refl _))
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro l hl hb hs
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hh := ht a l le_rfl hl hb
      linarith only [hh.2,mul_le_mul_of_nonneg_left hh.1 (by norm_num [eps] : 0 ≤ eps)]
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (size N) hne
    obtain ⟨_,hlp,hpb⟩ := mem_filter.mp (hs hp)
    have sub : S ⊆ strip N a (size N p) := by
      intro r hr
      obtain ⟨hm,hu,_⟩ := mem_filter.mp (hs hr)
      exact mem_filter.mpr ⟨hm,hu,hmax r hr⟩
    have hi := ih (S.erase p) (erase_ssubset hp) _ hlp (hpb.trans hb) ((erase_subset p S).trans sub)
    have hh := ht (size N p) l hlp hpb hb
    have hd := mul_nonneg (sub_nonneg.mpr (mass hn ha hlp sub)) (sub_nonneg.mpr hh.1)
    rw [← add_sum_erase S (W N) hp] at hd ⊢
    rw [← add_sum_erase S (fun r => W N r * f (size N r)) hp]
    linarith only [hd,hi,hh.2]

def c : ℝ := 0.2945
def mid (l : ℝ) := (l+c)/2
def lowerLine (x l y : ℝ) :=
  (0.589 * ((1-x-l-c+y)/((1-x-l)*(1-x-c))) -
    (0.411-x)*((2*mid l-y)/(mid l)^2)) / (x*(1-x))
def lowerArea (x l : ℝ) := (c-l) * lowerLine x l (mid l)
def factor (x : ℝ) := (x-0.1165)/(x*(top x)^2)
def floorD (x : ℝ) := c*(1-x-c)
def upperCurve (x y : ℝ) := factor x * (1 + (top x-y)^2 / floorD x)
def upperArea (x : ℝ) :=
  factor x * ((top x-c) + (top x-c)^3/(3*floorD x))

variable {l : ℝ}

lemma domain (ha : 0.16935 ≤ x) (hb : x ≤ c) :
    0.225 ≤ foot x ∧ foot x ≤ c ∧ c ≤ top x := by
  unfold c at *
  unfold top foot
  exact ⟨by rcases le_total x 0.225 with h|h
            · exact le_max_of_le_right (by linarith)
            · exact le_max_of_le_left h,
    max_le hb (by linarith),by linarith⟩

lemma low_point (ha : 0.16935 ≤ x) (hb : x ≤ c)
    (hl : 0.225 ≤ l) (hu : l ≤ y) (hy : y ≤ c) :
    ker x y ≤ lowerLine x l y := by
  have hxy : 0 < 1-x-y := by unfold c at *; linarith
  have hxl : 0 < 1-x-l := by linarith
  have hxc : 0 < 1-x-c := by unfold c at *; linarith
  have hx : 0 < x := by linarith
  have hx' : 0 < 1-x := by unfold c at *; linarith
  have hy' : 0 < y := by linarith
  have hm : 0 < mid l := by unfold mid c; linarith
  have h1 : 1/(1-x-y) ≤ (1-x-l-c+y)/((1-x-l)*(1-x-c)) := by
    rw [div_le_div_iff₀ hxy (mul_pos hxl hxc)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)]
  have h2 : (2*mid l-y)/(mid l)^2 ≤ 1/y := by
    rw [div_le_div_iff₀ (by positivity) hy']
    linarith only [sq_nonneg (mid l-y)]
  have eq : ker x y = (0.589*(1/(1-x-y)) - (0.411-x)*(1/y))/(x*(1-x)) := by
    rw [ker,fee,min_eq_right (by unfold c at hy; linarith)]
    field_simp
    ring
  rw [eq,lowerLine]
  exact div_le_div_of_nonneg_right (sub_le_sub
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by unfold c at hb; linarith))) (by positivity)

lemma low_integral (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c)
    (hl : l = foot x) :
    (∑ s ∈ strip N l c, W N s * ker x (size N s)) ≤ lowerArea x l + eps*100 := by
  obtain ⟨hl0,hlc,hc⟩ := domain ha hb
  rw [← hl] at hl0 hlc
  have hx : 0 < x := by linarith
  have hx' : 0 < 1-x := by unfold c at hb; linarith
  have hxc : 0 < 1-x-c := by unfold c at *; linarith
  have hxl : 0 < 1-x-l := by linarith
  have hm : 0 < mid l := by unfold mid c; linarith
  have hnn : 0 ≤ lowerLine x l l := by
    refine le_trans ?_ (low_point ha hb hl0 le_rfl hlc)
    have hf := (bounds ha hb hl.ge (hlc.trans hc)).1
    exact div_nonneg hf (mul_nonneg (mul_nonneg hx.le (by linarith)) hxl.le)
  have hmax : lowerLine x l c ≤ 100 := by
    rw [lowerLine,div_le_iff₀ (mul_pos hx hx')]
    have hyy : 0 ≤ (0.411-x)*((2*mid l-c)/(mid l)^2) := by
      apply mul_nonneg
      · unfold c at hb; linarith
      exact div_nonneg (by unfold mid; linarith) (sq_nonneg _)
    have h1 : (1-x-l-c+c)/((1-x-l)*(1-x-c)) ≤ 3 := by
      rw [sub_add_cancel,div_le_iff₀ (mul_pos hxl hxc)]
      have he : 0 ≤ 3*(1-x-c)-1 := by unfold c at *; linarith
      linarith only [mul_nonneg hxl.le he]
    linarith only [hyy,h1,mul_le_mul ha (show 0.7 ≤ 1-x by unfold c at hb; linarith)
      (by norm_num) hx.le]
  let F (y : ℝ) := (y-l) * (lowerLine x l y + lowerLine x l l)/2
  have h := rise hn (by linarith only [hl0] : 0.10 ≤ l) hlc (lowerLine x l) F hnn (by
    intro u v hu huv hv
    have hmono : lowerLine x l u ≤ lowerLine x l v := by
      unfold lowerLine
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
          (by norm_num)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
        (by unfold c at hb; linarith)
    refine ⟨hmono,?_⟩
    have he : F v-F u = (v-u)*(lowerLine x l v + lowerLine x l u)/2 := by
      unfold F lowerLine
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr huv)])
  refine (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (low_point ha hb hl0 (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2) (W_nn _ _)).trans
      (h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hmax (by norm_num [eps]))))
  apply le_of_eq
  unfold F lowerArea lowerLine mid
  ring

lemma high_point (ha : 0.16935 ≤ x) (hb : x ≤ c)
    (hl : c ≤ y) (hy : y ≤ top x) :
    ker x y ≤ upperCurve x y := by
  have hx : 0 < x := by linarith
  have ht : 0 < top x := by unfold c at hl; linarith
  have hd : 0 < floorD x := by
    unfold floorD c
    exact mul_pos (by norm_num) (by unfold c at hb; linarith)
  have hf : 0 ≤ factor x := div_nonneg (by linarith) (by positivity)
  have hD : floorD x ≤ y*(1-x-y) := by
    unfold floorD
    unfold top at hy
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ 1-x-y-c)]
  have hp := hd.trans_le hD
  have eq : ker x y = factor x * (1 + (top x-y)^2/(y*(1-x-y))) := by
    rw [ker,fee,min_eq_left (by unfold c at hl; linarith),factor]
    have hy' : 0 < y := by unfold c at hl; linarith
    have hz : 0 < 1-x-y := by unfold top at hy; linarith
    field_simp
    unfold top
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_left (sq_nonneg _) hd hD)) hf

lemma high_integral (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c) :
    (∑ s ∈ strip N c (top x), W N s * ker x (size N s)) ≤ upperArea x + eps*100 := by
  have hc := (domain ha hb).2.2
  have hx : 0 < x := by linarith
  have ht : 0.35 ≤ top x := by unfold top; unfold c at hb; linarith
  have ht' : 0 < top x := by linarith
  have hd : 0.1 ≤ floorD x := by unfold floorD c; unfold c at hb; linarith
  have hd' : 0 < floorD x := by linarith
  have hf : 0 ≤ factor x := div_nonneg (by linarith) (by positivity)
  have hnn : 0 ≤ upperCurve x (top x) := mul_nonneg hf (by positivity)
  have hmax : upperCurve x c ≤ 100 := by
    have h1 : factor x ≤ 10 := by
      rw [factor,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 2) hx.le,hx]
    have h2 : (top x-c)^2 / floorD x ≤ 1 := by
      rw [div_le_iff₀ hd']
      have hh : top x-c ≤ 0.2 := by unfold top c; linarith
      linarith only [hd,pow_le_pow_left₀ (sub_nonneg.mpr hc) hh 2]
    exact (mul_le_mul h1 (add_le_add le_rfl h2) (by positivity) (by norm_num)).trans (by norm_num)
  let F (y : ℝ) := factor x * (y - (top x-y)^3 / (3*floorD x))
  have h := fall hn (by norm_num [c] : 0.10 ≤ c) hc (upperCurve x) F hnn (by
    intro u v hu huv hv
    have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hv) (sub_le_sub_left huv (top x)) 2
    refine ⟨mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right h2 hd'.le)) hf,?_⟩
    unfold F upperCurve
    rw [← mul_sub,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hf
    field_simp
    linarith only [mul_nonneg (sq_nonneg (v-u)) (by linarith : 0 ≤ 3*top x-u-2*v)])
  refine (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (high_point ha hb (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2) (W_nn _ _)).trans
      (h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hmax (by norm_num [eps]))))
  exact le_of_eq (by unfold F upperArea; ring)

def row (x : ℝ) := lowerArea x (foot x) + upperArea x + eps*200

lemma cut_sum (N : ℕ) {a b c : ℝ} (f : ℕ → ℝ) (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ∀ r ∈ strip N a b, 0 ≤ f r) :
    ∑ r ∈ strip N a b, f r ≤ (∑ r ∈ strip N a c, f r) + (∑ r ∈ strip N c b, f r) := by
  have hu : strip N a b = strip N a c ∪ strip N c b := by
    ext r
    simp only [strip,mem_filter,mem_union]
    constructor
    · rintro ⟨h,h1,h2⟩
      rcases le_total (size N r) c with h' | h'
      · exact Or.inl ⟨h,h1,h'⟩
      · exact Or.inr ⟨h,h',h2⟩
    rintro (⟨h,h1,h2⟩ | ⟨h,h1,h2⟩)
    · exact ⟨h,h1,h2.trans hcb⟩
    · exact ⟨h,hac.trans h1,h2⟩
  rw [hu,←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun r hr => hf r
    (by rw [hu]; exact mem_union_left _ (mem_inter.mp hr).1))

lemma inner_nn (N : ℕ) (ha : 0.16935 ≤ x) (hb : x ≤ c) {s : ℕ}
    (hs : s ∈ strip N (foot x) (top x)) : 0 ≤ W N s * ker x (size N s) := by
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
  obtain ⟨hf,_,hz,hx,hy⟩ := bounds ha hb hl hu
  exact mul_nonneg (W_nn _ _) (div_nonneg hf (mul_nonneg (mul_pos hx hy).le (by linarith)))

theorem row_bound (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c) :
    inner N x ≤ row x := by
  obtain ⟨_,hl,hr⟩ := domain ha hb
  refine (cut_sum N _ hl hr (fun _ hs => inner_nn N ha hb hs)).trans ?_
  exact (add_le_add (low_integral hn ha hb rfl) (high_integral hn ha hb)).trans_eq (by unfold row; ring)

def quad (a u v w x : ℝ) := u + v*(x-a) - w*(x-a)^2
def integral (a b u v w : ℝ) :=
  u*(b-a) + v*(b-a)^2/2 - w*(b-a)^3/3 + eps*(u+v*(b-a))

lemma quad_integral (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b)
    {u v w : ℝ} (hu : w*(b-a)^2 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (∑ r ∈ strip N a b, W N r * quad a u v w (size N r)) ≤ integral a b u v w := by
  let f (t : ℝ) := u-w*(b-a)^2+v*(t-a)
  let g (t : ℝ) := w*((b-a)^2-(t-a)^2)
  have hr := rise hn ha hab f (fun t => (u-w*(b-a)^2)*(t-a)+v*(t-a)^2/2)
    (by unfold f; linarith only [hu]) (by
      intro i j _ hij _
      unfold f
      constructor
      · linarith only [mul_nonneg hv (sub_nonneg.mpr hij)]
      · linarith only [mul_nonneg hv (sq_nonneg (j-i))])
  have hf := fall hn ha hab g (fun t => w*((b-a)^2*(t-a)-(t-a)^3/3))
    (by unfold g; simp) (by
      intro i j hi hij _
      unfold g
      constructor
      · linarith only [mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hij)
          (show 0 ≤ j+i-2*a by linarith))]
      · linarith only [mul_nonneg hw (mul_nonneg (sq_nonneg (j-i))
          (show 0 ≤ i+2*j-3*a by linarith))])
  have eq : ∀ x, quad a u v w x = f x + g x := by intro t; unfold quad f g; ring
  simp only [eq,mul_add,sum_add_distrib]
  exact (add_le_add hr hf).trans_eq (by unfold integral f g; ring)

lemma panel (hn : threshold ≤ N) (ha : 0.16935 ≤ a) (hab : a ≤ b) (hb : b ≤ c)
    {u v w : ℝ} (hu : w*(b-a)^2 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ x, a ≤ x → x ≤ b → row x ≤ quad a u v w x) :
    (∑ r ∈ strip N a b, W N r * inner N (size N r)) ≤ integral a b u v w := by
  refine le_trans ?_ (quad_integral hn (by linarith) hab hu hv hw)
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hr
  exact mul_le_mul_of_nonneg_left
    ((row_bound hn (ha.trans hl) (hr.trans hb)).trans (h _ hl hr)) (W_nn _ _)

/-- Common denominator of the two slice areas after centering the secant. -/
def den (x l : ℝ) := x*(1-x)^2*(1-x-l)*(1-x-c)*mid l
def num (x l : ℝ) :=
  (c-l)*(1-x)*(0.589*(1-x-mid l)*mid l - (0.411-x)*(1-x-l)*(1-x-c)) +
  4*(x-0.1165)*(1-x-l)*mid l*((top x-c)*(1-x-c)+(top x-c)^3/(3*c)) +
  eps*200*den x l

lemma clear (ha : 0.16935 ≤ x) (hb : x ≤ c) (hl : foot x = l) (R : ℝ)
    (h : 0 ≤ den x l * R - num x l) : row x ≤ R := by
  obtain ⟨hl0,hlc,_⟩ := domain ha hb
  rw [hl] at hl0 hlc
  have hx : 0 < x := by linarith
  have hx' : 0 < 1-x := by unfold c at hb; linarith
  have hxc : 0 < 1-x-c := by unfold c at *; linarith
  have hxl : 0 < 1-x-l := by linarith
  have hm : 0 < mid l := by unfold mid c; linarith
  have hc : 0 < c := by norm_num [c]
  apply le_of_mul_le_mul_left _ (show 0 < den x l by unfold den; positivity)
  refine le_trans (le_of_eq ?_) (sub_nonneg.mp h)
  have h1 : den x l * lowerArea x l =
      (c-l)*(1-x)*(0.589*(1-x-mid l)*mid l - (0.411-x)*(1-x-l)*(1-x-c)) := by
    unfold den lowerArea lowerLine
    rw [show 1-x-l-c+mid l = 1-x-mid l by unfold mid; ring]
    field_simp
    ring
  have h2 : den x l * upperArea x =
      4*(x-0.1165)*(1-x-l)*mid l*((top x-c)*(1-x-c)+(top x-c)^3/(3*c)) := by
    unfold den upperArea factor floorD top
    field_simp
    ring
  rw [row,hl,mul_add,mul_add,h1,h2]
  unfold num
  ring

#print axioms row_bound
#print axioms quad_integral

/- Nonnegative Bernstein expansion on [0.16935,0.225]. -/
set_option maxHeartbeats 9000000 in
lemma certificate1 (x : ℝ) (ha : 0.16935 ≤ x) (hb : x ≤ 0.225) :
    row x ≤ quad 0.16935 0.2513508 4.2214739 2.9803575 x := by
  apply clear (by linarith) (by unfold c; linarith)
    (show foot x = (0.45-x) from max_eq_right (by linarith))
  have eq : den x (0.45-x) * (quad 0.16935 0.2513508 4.2214739 2.9803575 x) - num x (0.45-x) =
      (162032828497479870635562413189566/770555818842118346124771705)*(x-0.16935)^0*(0.225-x)^8 +
      (56922601606920274906939161922841/121666708238229212546016585)*(x-0.16935)^1*(0.225-x)^7 +
      (38176940810088225698789192292389/52838113292030972305698631200)*(x-0.16935)^2*(0.225-x)^6 +
      (25362070296900507358090054089803/17612704430676990768566210400)*(x-0.16935)^3*(0.225-x)^5 +
      (534764773999901468692058866835141/264190566460154861528493156)*(x-0.16935)^4*(0.225-x)^4 +
      (59111988516128426151621446925049/17044552674848700743773752)*(x-0.16935)^5*(0.225-x)^3 +
      (3126324673035864238423596715375/1420379389570725061981146)*(x-0.16935)^6*(0.225-x)^2 +
      (7439928942955365806828120031250/14913983590492613150802033)*(x-0.16935)^7*(0.225-x)^1 +
      (365976761709940797953125000/14913983590492613150802033)*(x-0.16935)^8*(0.225-x)^0 := by
    unfold num den mid top c eps quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma part1 (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.16935 0.225, W N r * inner N (size N r)) ≤ 10176623/500000000 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [c])
    (by norm_num) (by norm_num) (by norm_num) certificate1).trans (by norm_num [integral,eps])


/- Nonnegative Bernstein expansion on [0.225,0.2945]. -/
set_option maxHeartbeats 9000000 in
lemma certificate2 (x : ℝ) (ha : 0.225 ≤ x) (hb : x ≤ 0.2945) :
    row x ≤ quad 0.225 0.4824038 0.4421142 47.1083692 x := by
  apply clear (by linarith) (by unfold c; linarith)
    (show foot x = x from max_eq_left (by linarith))
  have eq : den x x * (quad 0.225 0.4824038 0.4421142 47.1083692 x) - num x x =
      (241772310539009126098050/2647719677021989939)*(x-0.225)^0*(0.2945-x)^8 +
      (480522326592396924340424/2647719677021989939)*(x-0.225)^1*(0.2945-x)^7 +
      (12500482560787468565781/132385983851099496950)*(x-0.225)^2*(0.2945-x)^6 +
      (916589737862641308219388/4964474394416231135625)*(x-0.225)^3*(0.2945-x)^5 +
      (5189504986292767719981063659021/10259913748460211013625000)*(x-0.225)^4*(0.2945-x)^4 +
      (144717927889837327834314967384/202498297666977848953125)*(x-0.225)^5*(0.2945-x)^3 +
      (74052587147651839799295374866453/205198274969204220272500000)*(x-0.225)^6*(0.2945-x)^2 +
      (9512841806335836175948497177409/153898706226903165204375000)*(x-0.225)^7*(0.2945-x)^1 +
      (242832150233508062455817/87096042007302300625000)*(x-0.225)^8*(0.2945-x)^0 := by
    unfold num den mid top c eps quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma part2 (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.225 0.2945, W N r * inner N (size N r)) ≤ 14661681/500000000 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [c])
    (by norm_num) (by norm_num) (by norm_num) certificate2).trans (by norm_num [integral,eps])

theorem volume_bound (hn : threshold ≤ N) : volume N ≤ 0.0496766080000000 := by
  refine (cut_sum N (fun r => W N r * inner N (size N r))
    (by norm_num : (0.16935:ℝ) ≤ 0.225) (by norm_num : (0.225:ℝ) ≤ 0.2945) ?_).trans
      ((add_le_add (part1 hn) (part2 hn)).trans (by norm_num))
  intro r hr
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
  exact mul_nonneg (W_nn _ _) (sum_nonneg fun _ hs => inner_nn N ha hb hs)

theorem zero_bill (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (target N) ≤ 0.3975012 * H N := by
  have hp := P13.hpos (above hn)
  refine (reduction hn he).trans ?_
  linarith only [hp,mul_le_mul_of_nonneg_left (volume_bound hn) hp.le]

def one (N : ℕ) := (Panel87.remaining N).filter fun p => Base60.b N p = 1

theorem split (hn : threshold ≤ N) :
    Cut87.bill N (Panel87.remaining N) = Cut87.bill N (target N) + Cut87.bill N (one N) := by
  have h : Panel87.remaining N = target N ∪ one N := by
    ext p
    simp only [target,one,mem_union,mem_filter]
    constructor
    · intro hp
      rcases (Panel87.shape hn hp).2.2 with hz|ho
      · exact Or.inl ⟨hp,hz.1⟩
      · exact Or.inr ⟨hp,ho.1⟩
    exact fun h => h.elim And.left And.left
  have hd : Disjoint (target N) (one N) := disjoint_left.mpr fun p hp hi =>
    Nat.zero_ne_one ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hi).2)
  unfold Cut87.bill
  rw [h,sum_union hd]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N ≤ 0.3975012 * H N + Cut87.bill N (one N) - Panel87.credit N := by
  rw [Close87.net,split hn]
  exact sub_le_sub (add_le_add (zero_bill hn he) le_rfl) le_rfl

#print axioms volume_bound
#print axioms zero_bill
#print axioms net

open private Article169.A81N07.mid_cnt Article169.A81N07.facts
  Article169.A81N07.cnt from A81N07

/-- Reinsert only the previously swept small-product region. -/
lemma all_cover (hn : threshold ≤ N) :
    C86N10.core N 0.16935 \ C86N10.core N 0.2945 ⊆
      target N ∪ C86N05.part N 0.45 := by
  intro p hp
  obtain ⟨hcore,hnot⟩ := mem_sdiff.mp hp
  by_cases h : p ∈ C86N05.part N 0.45
  · exact mem_union_right _ h
  obtain ⟨ht,hb,hsize⟩ := mem_filter.mp hcore
  have hl := (mem_filter.mp ht).1
  have hf := (mem_filter.mp hl).1
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hm := (mem_filter.mp hs).2.1
  have hu : A81N07.u N p = 0 := by
    rw [← Article169.A81N07.mid_cnt hn p,Article169.A81N07.cnt,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hm',hd⟩ := mem_filter.mp hq
    obtain ⟨pr,_,_,hs'⟩ := Article169.A81N07.facts hn hm'
    have hh := hsize q (Nat.mem_primeFactors.mpr ⟨pr,hd,(zero_lt_one.trans hm).ne'⟩)
    linarith only [hh,hs']
  have hmin := hsize _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm.ne',
    Nat.minFac_dvd _,(zero_lt_one.trans hm).ne'⟩)
  have h1 : p ∈ Cut87.plain N := mem_sdiff.mpr ⟨ht,fun he =>
    Nat.zero_ne_one (hu.symm.trans (mem_filter.mp he).2.2)⟩
  have h2 : p ∈ Cut87.strip N 39000 := by
    unfold Cut87.strip
    rw [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]]
    exact mem_sdiff.mpr ⟨h1,h⟩
  have h3 : p ∈ Cut87.tailRows N 39000 := mem_sdiff.mpr ⟨h2,fun he =>
    Nat.zero_ne_one (hb.symm.trans (mem_filter.mp (mem_filter.mp he).1).2.1)⟩
  have h4 : p ∈ Panel87.middle N := mem_sdiff.mpr ⟨h3,fun he =>
    hmin.not_gt (mem_filter.mp he).2.2⟩
  exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h4,hnot⟩,hb⟩)

theorem band (hn : threshold ≤ N) (he : Even N) :
    C86N10.bill N 0.16935 - C86N10.bill N 0.2945 ≤ 0.4100440218864 * H N := by
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have ht : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  let T := C86N10.core N 0.16935 \ C86N10.core N 0.2945
  have sub : T \ C86N05.part N 0.45 ⊆ target N := by
    intro i hi
    exact (mem_union.mp (all_cover hn (mem_sdiff.mp hi).1)).resolve_right (mem_sdiff.mp hi).2
  have hu : Cut87.bill N (T \ C86N05.part N 0.45) ≤ Cut87.bill N (target N) :=
    sum_le_sum_of_subset_of_nonneg sub fun i hi _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hi).1).1).2.le
  rw [C86N10.bill,C86N10.bill,←sum_sdiff_eq_sub (C86N10.core_mono N (by norm_num))]
  refine (Cut87.cut N T (C86N05.part N 0.45) (filter_subset _ _)).trans ?_
  change _ + C86N05.total N 0.45 ≤ _
  linarith only [hu,ht,zero_bill hn he]

#print axioms band

/- Central triangle. The two square deficits are integrated separately. -/
open C86N10 (block leftSet)
open Next75A03 (interval)
open private Article169.A85N10.pos_interval from A85N10

def centerK (x y : ℝ) := 27 + 198*(1/3-x)^2 + 254*(top x-y)^2
def centerRow (x : ℝ) := 40.5*(1/3-x) + 583*(1/3-x)^3 + 30*eps

lemma center_bound (ha : c ≤ x) (hb : x ≤ 1/3) (hl : x ≤ y) (hu : y ≤ top x) :
    1 / (x*y*(1-x-y)) ≤ centerK x y := by
  have ha' : 0 ≤ 1/3-x := by linarith
  have hb' : 1/3-x ≤ 0.039 := by unfold c at ha; linarith
  have hx : 0 ≤ x := by unfold c at ha; linarith
  have hv := mul_nonneg hx (mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 1-x-y-x by unfold top at hu; linarith))
  have h0 : 0.0355 ≤ x*y*(1-x-y) := by
    linarith only [hv,pow_le_pow_left₀ ha' hb' 2,pow_nonneg ha' 3]
  have h1 : 1/27 - x*y*(1-x-y) ≤ 0.26*(1/3-x)^2 + (1/3)*(top x-y)^2 := by
    have h := mul_le_mul_of_nonneg_right hb' (sq_nonneg (1/3-x))
    have h' := mul_le_mul_of_nonneg_right hb (sq_nonneg (top x-y))
    unfold top at h' ⊢
    linarith only [h,h',sq_nonneg (1/3-x)]
  rw [div_le_iff₀ (by linarith only [h0] : 0 < x*y*(1-x-y)),centerK]
  linarith only [h1,mul_le_mul_of_nonneg_left h0 (sq_nonneg (1/3-x)),
    mul_le_mul_of_nonneg_left h0 (sq_nonneg (top x-y)),sq_nonneg (1/3-x),sq_nonneg (top x-y)]

lemma center_inner (hn : threshold ≤ N) (ha : c ≤ x) (hb : x ≤ 1/3) :
    (∑ s ∈ strip N x (top x), W N s * centerK x (size N s)) ≤ centerRow x := by
  have ht : x ≤ top x := by unfold top; linarith
  have hh := fall hn (by unfold c at ha; linarith : 0.10 ≤ x) ht (centerK x)
    (fun y => (27 + 198*(1/3-x)^2)*y - 254*(top x-y)^3/3)
    (by unfold centerK; positivity) (by
      intro u v hu huv hv
      unfold centerK
      constructor
      · linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hv) (sub_le_sub_left huv (top x)) 2]
      linarith only [mul_nonneg (sq_nonneg (v-u)) (by linarith : 0 ≤ 3*top x-u-2*v)])
  have he : centerK x x ≤ 30 := by
    have hw : 1/3-x ≤ 0.039 := by unfold c at ha; linarith
    unfold centerK top
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 1/3-x) hw 2]
  refine hh.trans ?_
  unfold centerRow
  have h := mul_le_mul_of_nonneg_left he (by norm_num [eps] : 0 ≤ eps)
  unfold top at *
  linarith only [h,pow_nonneg (by linarith : 0 ≤ 1/3-x) 3]

lemma center_integral (hn : threshold ≤ N) :
    (∑ r ∈ strip N c (1/3), W N r * centerRow (size N r)) ≤ 0.03086902 := by
  have h := fall hn (by norm_num [c] : 0.10 ≤ c) (by norm_num [c] : c ≤ 1/3) centerRow
    (fun x => -(40.5/2)*(1/3-x)^2 - (583/4)*(1/3-x)^4 + 30*eps*x)
    (by norm_num [centerRow,eps]) (by
      intro u v hu huv hv
      have h0 : 0 ≤ 1/3-v := by linarith
      have h1 : 0 ≤ 1/3-u := by linarith
      unfold centerRow
      constructor
      · linarith only [huv,pow_le_pow_left₀ h0 (sub_le_sub_left huv (1/3)) 3]
      have hq := mul_nonneg (sq_nonneg (v-u)) (show 0 ≤
        (1/3-u)^2+2*(1/3-u)*(1/3-v)+3*(1/3-v)^2 by positivity)
      linarith only [hq,sq_nonneg (v-u)])
  exact h.trans (by norm_num [c,centerRow,eps])

lemma embed (hn : threshold ≤ N) (hb : b ≤ 1) :
    interval N a b ⊆ strip N a b := by
  intro r hr
  obtain ⟨pr,hl,hu⟩ := Article169.A85N10.pos_interval hn hr
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hlt : log r < log N := by simpa using (div_lt_iff₀ hL).mp (hu.trans_le hb)
  have h : r < N := Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr pr.pos) hN).mp hlt)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h,pr⟩,hl,hu.le⟩

lemma base_nn (N m : ℕ) : 0 ≤ baseline N m := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  unfold baseline
  positivity

lemma union_base (S : Finset ℕ) (N : ℕ) :
    ∑ m ∈ S.biUnion (block N), baseline N m ≤ ∑ r ∈ S, ∑ m ∈ block N r, baseline N m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    rw [biUnion_insert,sum_insert hr]
    have h := sum_union_inter (s₁:=block N r) (s₂:=S.biUnion (block N)) (f:=baseline N)
    exact (le_add_of_nonneg_right (sum_nonneg (s:=block N r ∩ S.biUnion (block N))
      (f:=baseline N) fun _ _ => base_nn _ _)).trans (h.le.trans (add_le_add le_rfl ih))

lemma center_point (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (ha : c ≤ size N r) (hb : size N r ≤ 1/3)
    (hl : size N r ≤ size N s) (hu : size N s ≤ top (size N r)) :
    baseline N (r*s) ≤ (8.001618 * 1.00002) * H N *
      (W N r * (W N s * centerK (size N r) (size N s))) := by
  have hx : 0 < size N r := by unfold c at ha; linarith
  have hy : 0 < size N s := by linarith
  have hz : 0 < 1-size N r-size N s := by unfold top at hu; linarith
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hp := P13.hpos (above hn)
  refine (mul_le_mul_of_nonneg_left (per_row hn pr ps hz)
    (show 0 ≤ 8.001618 * CN N / log N by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (center_bound ha hb hl hu)
      (W_nn N s)) (W_nn N r)) (by positivity))
  rw [H,W,W,Nat.cast_mul]
  field_simp

lemma central_mass (hn : threshold ≤ N) :
    ∑ m ∈ leftSet N c (1/3), baseline N m ≤
      (8.001618 * 1.00002) * H N * 0.03086902 := by
  have hp := P13.hpos (above hn)
  have hnon : 0 ≤ 8.001618 * 1.00002 * H N := by positivity
  refine (sum_le_sum_of_subset_of_nonneg (show leftSet N c (1/3) ⊆
    (interval N c (1/3)).biUnion (block N) from filter_subset _ _)
      (fun _ _ _ => base_nn _ _)).trans ((union_base _ _).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg (embed hn (by norm_num : (1:ℝ)/3 ≤ 1))
    (fun _ _ _ => sum_nonneg fun _ _ => base_nn _ _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (center_integral hn) hnon)
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,ha,hb⟩ := mem_filter.mp hr
  have pr := (mem_filter.mp hr).2
  rw [block,sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left pr.pos h)]
  have ht : (1-size N r)/2 ≤ 1 := by unfold c at ha; linarith
  refine (sum_le_sum_of_subset_of_nonneg (embed hn ht) (fun _ _ _ => base_nn _ _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (center_inner hn ha hb) (W_nn _ _)) hnon)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hl,hu⟩ := mem_filter.mp hs
  exact center_point hn pr (mem_filter.mp hs).2 ha hb hl hu

#print axioms central_mass

theorem central (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (C86N10.core N 0.2945) ≤ 0.04396726 * H N := by
  let S := leftSet N c (1/3)
  have h0 : C86N10.core N (1/3) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,_,_,_,_,_,hr,hrs,hsq,_,hu,_⟩ := C86N10.triple hn hi
    linarith only [hr,hrs,hsq,hu]
  have hs : Good N S := C86N10.good_left hn (by norm_num [c])
  have hc := C86N10.cover hn c (1/3)
  rw [h0,sdiff_empty] at hc
  have hcard := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hc).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_range _).le card_image_le)))
  push_cast at hcard
  have eq : ((largeSurvivors N S).card:ℝ) = ∑ m ∈ S, actual N m := by
    simp only [largeSurvivors,C86N10.survivors,C86N10.region,filter_filter]
    rw [← sum_boole,sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_boole,actual,events,partners,filter_filter]
    simp only [and_assoc]
  change ((C86N10.core N c).card:ℝ) ≤ (z N:ℝ) + 1 + (largeSurvivors N S).card at hcard
  rw [eq] at hcard
  have hx := excess hn he hs
  rw [sum_sub_distrib] at hx
  have hmain : ∑ m ∈ S, baseline N m ≤ (8.001618 * 1.00002) * H N * 0.03086902 :=
    central_mass hn
  have hw : Cut87.bill N (C86N10.core N c) ≤ ((C86N10.core N c).card:ℝ) * 0.178 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => (C86N10.facts hn hp).2.2.2.2.2
  change Cut87.bill N (C86N10.core N c) ≤ _
  linarith only [hw,hcard,hx,hmain,Product86.cutoff_small hn,P13.hpos (above hn)]

/-- Improvement of the R87 threshold without moving or duplicating any credit. -/
theorem budget (hn : threshold ≤ N) (he : Even N) :
    0.232575499868324178 * H N < Close87.net N + 0.178 * Close86.gap N := by
  have hs : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h1 : Cut87.bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have hx : Cut87.bill N (Cut87.tailRows N 39000) ≤ Cut87.bill N (Panel87.middle N) +
      Cut87.bill N (C86N01.first N 0.16675 0.16935) := Cut87.cut N _ _ hs
  unfold Close87.net Panel87.remaining
  linarith only [Panel87.trimmed hn he,h1,central hn he,hx,
    Cut87.cut N (Panel87.middle N) (C86N10.core N 0.2945) (filter_subset _ _)]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (500/89) *
      (0.232575499868324178 * H N - Close87.net N) < (Article169.D b170 N : ℝ) := by
  have h := budget hn he
  unfold Close86.gap at h
  linarith only [h]

#print axioms central
#print axioms budget
#print axioms direct

end Article169.A88N10
