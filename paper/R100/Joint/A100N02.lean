import Article169.F05
import A97N02
import Gap99
import A99N02
import B95N20
import Article169.V20

/-! Restricted switched sieve for the full-price sector of the actual third rank. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A100N02
open Finset Real Tables Angle Pricing
open V04 (size)
open C86N05 (strip)
open A88N05 (region)
open A95N10 (d prod logpos term cells count u bill info)
open B95N20 (rate discrepancy)
variable {N m : ℕ}

def modSet (N : ℕ) := (A95N10.S N).filter fun s =>
  (∀ p : ℕ, p.Prime → p ∣ s → 0.2945 ≤ size N p) ∧ size N s ≤ 0.7055

open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
def triangle (N : ℕ) := ((strip N 0.2945 0.35275) ×ˢ (strip N 0.2945 0.411)).filter fun x =>
  size N x.1 ≤ size N x.2 ∧ size N x.1 + size N x.2 ≤ 0.7055

theorem cover (_hn : threshold ≤ N) :
    modSet N ⊆ (triangle N).image prod := by
  intro s hs
  obtain ⟨h,hl,hu⟩ := mem_filter.mp hs
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp (B95N20.cover N h)
  obtain ⟨hp,hle,_⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have pa := (mem_filter.mp ha).1
  have pb := (mem_filter.mp hb).1
  have qa := (mem_filter.mp pa).2
  have qb := (mem_filter.mp pb).2
  have xa := hl a qa (dvd_mul_right a b)
  have xb := hl b qb (dvd_mul_left b a)
  change size N a ≤ size N b at hle
  have e : size N (prod (a,b)) = size N a + size N b := by
    change log ((↑(a*b):ℝ)) / log N = _
    rw [Nat.cast_mul,log_mul (by exact_mod_cast qa.ne_zero) (by exact_mod_cast qb.ne_zero),add_div]
    rfl
  rw [e] at hu
  exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨pa,xa,by linarith⟩,mem_filter.mpr ⟨pb,xb,by linarith⟩⟩,hle,hu⟩,rfl⟩

def f (x : ℝ) := 11.54 * (0.7055 - 2*x) + 1/10^30
def F (x : ℝ) := 11.54 * (0.7055*x-x^2) + x/10^30

theorem slope {x : ℝ} (ha : 0.2945 ≤ x) (hb : x ≤ 0.35275) :
    log ((0.7055-x)/x) + 1/10^36 ≤ x * f x := by
  have hp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (div_pos (by linarith : 0 < 0.7055-x) hp)
  refine le_trans (add_le_add h le_rfl) ?_
  rw [sub_add_eq_add_sub,sub_le_iff_le_add,← le_sub_iff_add_le,div_le_iff₀ hp]
  have h1 : 1 ≤ 11.54*x^2 := by nlinarith
  unfold f
  linarith only [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 0.7055-2*x),h1,hb]

theorem volume (hn : threshold ≤ N) : (∑ s ∈ modSet N, (1:ℝ)/s) ≤ 0.03917 := by
  have h := Article169.A94N20.fall hn (by norm_num : (0.087:ℝ) ≤ 0.2945)
    (by norm_num : (0.2945:ℝ) ≤ 0.35275) f F (by norm_num [f]) (by
      intro x y _ hxy _
      unfold f F
      constructor
      · linarith
      · linarith only [sq_nonneg (y-x)])
  refine le_trans (sum_le_sum_of_subset_of_nonneg (cover hn) (fun _ _ _ => by positivity)) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity)) ?_
  refine le_trans ?_ (h.trans (by norm_num [f,F,Article169.A94N20.eps]))
  unfold triangle
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hp
  let T := (strip N 0.2945 0.411).filter fun q =>
    size N p ≤ size N q ∧ size N p + size N q ≤ 0.7055
  have ht : T ⊆ strip N (size N p) (0.7055-size N p) := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,h1,by linarith⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) ht
    (fun _ _ _ => by positivity)).trans ((B95N20.reciprocal hn
    ((by norm_num [d] : d ≤ 0.2945).trans ha) (by linarith)).trans (slope ha hb))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
  · rw [mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q _ => ?_
    simp [prod,one_div,mul_comm]
  · unfold C86N05.W
    ring

def box (N : ℕ) := region (modSet N) (A95N10.P N) N

theorem ap (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, term N x) ≤ 0.31337 * H N := by
  have sub : modSet N ⊆ A95N10.S N := filter_subset _ _
  let T := (modSet N).filter fun s => 0 ≤ discrepancy N s
  have h : (∑ s ∈ modSet N, u N s * discrepancy N s) ≤ ∑ s ∈ T, discrepancy N s := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun s hs => ?_
    have hi := info hn (sub hs)
    split
    · exact mul_le_of_le_one_left (by assumption) hi.2.2.2
    · exact mul_nonpos_of_nonneg_of_nonpos (B95N20.dp.le.trans hi.2.2.1)
        (le_of_not_ge (by assumption))
  have ht := h.trans (B95N20.transfer hn he ((filter_subset _ _).trans sub))
  unfold discrepancy at ht
  simp only [mul_sub,mul_left_comm (u N _) (rate N),sum_sub_distrib,← mul_sum] at ht
  have eq : (∑ x ∈ box N, term N x) = ∑ s ∈ modSet N, u N s * bill N s := by
    have hf : ∑ s ∈ modSet N, ∑ x ∈ region {s} (A95N10.P N) N, term N x =
        ∑ x ∈ box N, term N x := by
      simpa [box] using Clip94.fibers N (modSet N) (A95N10.P N) (fun _ => True) (term N)
    rw [← hf]
    refine sum_congr rfl fun s _ => ?_
    rw [bill,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [A95N10.term,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  have hl := logpos hn
  have hc := sum_le_sum (s:=modSet N) fun _ hs => A95N10.row hn (sub hs)
  rw [← mul_sum] at hc
  have hv : (∑ s ∈ modSet N, u N s * count N s) ≤ 0.039171 * ((N:ℝ)/log N) := by
    refine hc.trans ((mul_le_mul_of_nonneg_left (volume hn) (by positivity)).trans ?_)
    rw [mul_div_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hm : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold A94N20.coeff A94N20.massCap A94N20.excCap at hm
  rw [eq]
  linarith only [ht,hm,mul_le_mul_of_nonneg_left hv (B95N20.rate_nn hn he),
    A94N20.densitySave_nn hn he,P13.hpos (above hn)]

def core (N : ℕ) := (B95N20.triples N).filter fun m =>
  ∀ p : ℕ, p.Prime → p ∣ m → 0.2945 ≤ size N p

theorem core_bound (hn : threshold ≤ N) (he : Even N) :
    ((core N).card:ℝ) + B95N20.excess N (core N) ≤ 0.31337 * H N := by
  have sub : core N ⊆ B95N20.triples N := filter_subset _ _
  have hb : (core N).biUnion (cells N) ⊆ box N := by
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
  refine (B95N20.subtotal hn sub).trans ((sum_le_sum_of_subset_of_nonneg hb ?_).trans (ap hn he))
  intro x hx _
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hs,hc⟩ := mem_product.mp h
  exact A95N10.nn hn (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs).1,hc⟩,hx⟩)

open A99N02 (rank3 triples shift label weight)

def peak (N : ℕ) := (rank3 N).filter fun p => Sift.cut 0.2945 N (N-p)
def actual (N : ℕ) := (triples N).filter fun t => shift N t ∈ peak N

theorem switched (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ peak N)
    (ht : p ∉ A97N02.tiny N) : N-p ∈ core N := by
  obtain ⟨hr,hcut⟩ := mem_filter.mp hp
  obtain ⟨hl,h3⟩ := mem_filter.mp hr
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  obtain ⟨pp,pl,_,_,hs⟩ := Exceptions.conditions hc hr
  have hpos : N-p ≠ 0 := by omega
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have high : Sector.tiny N < (p:ℝ) := by
    by_contra! h
    exact ht (mem_Icc.mpr ⟨pp.one_le,Nat.le_floor h⟩)
  have low (q : ℕ) (hq : q ∈ (N-p).primeFactors) : d ≤ size N q :=
    (by norm_num [d] : d ≤ 0.2945).trans (hcut.2 q hq)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hr.1,Nat.sub_lt
    (zero_lt_one.trans hN |> Nat.cast_pos.mp) pp.pos⟩,hs,h3,?_,?_⟩,
    fun q hq hd => hcut.2 q (hq.mem_primeFactors hd hpos)⟩
  · intro q hq
    have pr := Nat.prime_of_mem_primeFactorsList hq
    have h := (le_div_iff₀ (logpos hn)).mp (low q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq))
    refine (log_le_log_iff (rpow_pos_of_pos (zero_lt_one.trans hN) d)
      (Nat.cast_pos.mpr pr.pos)).mp ?_
    rwa [log_rpow (zero_lt_one.trans hN)]
  · intro t ht hd
    rw [Nat.sub_sub_self pl.le] at hd
    obtain ⟨ha,hb,_⟩ := mem_filter.mp ht
    have e := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp ha).2 pp).mp hd
    subst t
    have h := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _)
      ((F05.pow_lt_tiny hn).trans high)
    rw [log_rpow (zero_lt_one.trans hN)] at h
    exact (not_lt_of_ge ((by norm_num : (0.16666666666666666666:ℝ) ≤ 0.589).trans
      ((lt_div_iff₀ (logpos hn)).mpr h).le)) hb

theorem peak_count (hn : threshold ≤ N) (he : Even N) :
    ((peak N).card:ℝ) ≤ 0.313371 * H N := by
  have h : (peak N \ A97N02.tiny N).card ≤ (core N).card := by
    refine card_le_card_of_injOn (fun p => N-p)
      (fun _ hp => switched hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2) ?_
    intro p hp q hq e
    have aux {r : ℕ} (hr : r ∈ peak N \ A97N02.tiny N) : r < N := by
      obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hr).1).1).1
      exact (Exceptions.conditions hc hr).2.1
    change N-p = N-q at e
    have := aux hp
    have := aux hq
    omega
  have hc : (peak N).card ≤ (core N).card + (A97N02.tiny N).card :=
    (card_le_card (show peak N ⊆ (peak N \ A97N02.tiny N) ∪ A97N02.tiny N by
      intro p hp
      by_cases ht : p ∈ A97N02.tiny N
      · exact mem_union_right _ ht
      exact mem_union_left _ (mem_sdiff.mpr ⟨hp,ht⟩))).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right h _))
  have hc' : ((peak N).card:ℝ) ≤ (core N).card + (A97N02.tiny N).card := by exact_mod_cast hc
  have hx : 0 ≤ B95N20.excess N (core N) := B95N20.excess_nn hn (filter_subset _ _)
  linarith only [hc',core_bound hn he,A97N02.tiny_le hn,hx,P13.hpos (above hn)]

theorem image_peak (N : ℕ) : (actual N).image (shift N) = peak N := by
  ext p
  constructor
  · intro hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp ht).2
  intro hp
  obtain ⟨t,ht,rfl⟩ := A99N02.ordered (mem_filter.mp hp).1
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hp⟩,rfl⟩

theorem triple_count (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) ≤ 0.313371 * H N := by
  have h := peak_count hn he
  rw [← image_peak,card_image_of_injOn (A99N02.unique.mono
    (show (↑(actual N) : Set A99N02.Triple) ⊆ ↑(triples N) from fun _ ht => (mem_filter.mp ht).1))] at h
  exact h

def remainder (N : ℕ) :=
  ∑ t ∈ triples N \ actual N, weight (label N t)

theorem rank_exact (N : ℕ) :
    reduced N (charge N) 3 = remainder N + ∑ t ∈ actual N, weight (label N t) := by
  change (∑ p ∈ rank3 N, U20.residual N (N-p)) = _
  unfold remainder
  rw [sum_sdiff (show actual N ⊆ triples N from filter_subset _ _),
    ← A99N02.image_eq,sum_image A99N02.unique]
  refine sum_congr rfl ?_
  rintro ⟨a,b,c⟩ ht
  rw [(A99N02.recover ht).2.2,A99N02.exact_weight ht]

theorem full_price {t : A99N02.Triple} (ht : t ∈ actual N) :
    weight (label N t) = 18 := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ht,hp⟩ := mem_filter.mp ht
  have hcut := (mem_filter.mp hp).2
  rw [(A99N02.recover ht).2.2] at hcut
  have hpay : pay (charge N) (a*b*c) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hb : ∀ j ∈ range 20, Pricing.cuts.getD (j+1) 0 ≤ 515872275 := by decide +kernel
    have hh : (Pricing.cuts.getD (i+1) 0:ℝ) ≤ 515872275 := by exact_mod_cast hb i hi
    have hz : ((a*b*c).primeFactors.filter (A99N02.inside N i)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨h,_,hu⟩ := mem_filter.mp hq
      linarith only [hcut.2 q h,hh,hu]
    change (((a*b*c).primeFactors.filter (A99N02.inside N i)).card:ℝ) *
      (penalties.getD i 0:ℝ) / 10^7 = 0
    simp [hz]
  rw [← A99N02.exact_weight ht,U20.residual,V20.W_of_cut hcut,hpay]
  norm_num

theorem rank_identity (N : ℕ) :
    reduced N (charge N) 3 = remainder N + (actual N).card * (18:ℝ) := by
  rw [rank_exact,← nsmul_eq_mul,← sum_const]
  exact congrArg (remainder N + ·) (sum_congr rfl fun _ ht => full_price ht)

theorem actual_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ actual N, weight (label N t)) ≤ 5.640678 * H N := by
  have h : (∑ t ∈ actual N, weight (label N t)) ≤ ∑ _t ∈ actual N, (18:ℝ) := by
    refine sum_le_sum ?_
    rintro ⟨a,b,c⟩ ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    have hw := V20.W_of_cut (mem_filter.mp hp).2
    rw [(A99N02.recover ht).2.2] at hw
    rw [← A99N02.exact_weight ht,U20.residual,hw]
    exact max_le (sub_le_self _ (sum_nonneg fun i _ => charge_nonneg N i _)) (by norm_num)
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h,triple_count hn he]

theorem rank_bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 ≤ remainder N + 5.640678 * H N := by
  rw [rank_exact]
  exact add_le_add le_rfl (actual_bound hn he)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (7.437692235976527824715195143899014414248 * H N + A98N14.credit N +
      A99N13.gain N - A99N13.tailDebt N - remainder N) / 18 < (D b170 N:ℝ) := by
  linarith only [Gap99.rank3 hn he,rank_bound hn he]

theorem transfer_bound (hn : threshold ≤ N) (he : Even N) :
    A99N02.transfer N ≤ remainder N + 5.640678 * H N := by
  have h := rank_bound hn he
  rw [A99N02.rank3_weighted] at h
  simp_rw [A99N02.cell_price] at h
  exact h

#print axioms rank_identity
#print axioms transfer_bound
#print axioms actual_bound
#print axioms margin
end Article169.A100N02
