import Close88
import Volume88
import A88N10
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.B89N10
open Real Finset
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open V04 (size)
open C86N05 (strip W)
open C86N10 (Good big partners region)
open A86N09 (z cutPrimes weight)
open Product85 (payment)
open A88N10
open private Article169.C86N01.good from C86N01
variable {N p r s q m : ℕ}

/-- The parity oscillation is taken over the entire rough sequence, with
positive sign on odd Ω. Multiplicities are retained. -/
def rough (N n : ℕ) := siftInd (cutPrimes N) n
def osc (N n : ℕ) : ℝ := rough N n * (-1:ℝ)^(n.primeFactorsList.length+1)
def back (N : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n.primeFactorsList.length then rough N n + c * osc N n else 0

lemma rough_prime (hn : threshold ≤ N) (hp : p.Prime) (hz : z N < p) :
    rough N p = 1 := by
  unfold rough siftInd
  refine ite_eq_left fun d hd h => ?_
  have e := (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N 0.166633 d hd) hp).mp h
  subst d
  exact hz.not_ge (Nat.le_floor (S10.small_lt_z hn hd).le)

lemma plus_nn (N n : ℕ) {c : ℝ} (hc : |c| ≤ 1) : 0 ≤ rough N n + c * osc N n := by
  have h : |c * osc N n| ≤ rough N n := by
    have h0 : 0 ≤ rough N n := by unfold rough siftInd; split <;> norm_num
    rw [osc,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg h0]
    exact mul_le_of_le_one_left h0 hc
  linarith only [neg_le_abs (c * osc N n),h]

lemma back_nn (N n : ℕ) {c : ℝ} (hc : |c| ≤ 1) : 0 ≤ back N c n := by
  unfold back
  split
  · exact plus_nn N n hc
  exact le_rfl

lemma tilt (hn : threshold ≤ N) (n : ℕ) {c : ℝ} (hc : |c| ≤ 1) :
    (1+c) * (if n.Prime ∧ z N < n then (1:ℝ) else 0) + back N c n ≤
      rough N n + c * osc N n := by
  split
  · rename_i h
    norm_num [back,osc,rough_prime hn h.1 h.2,Nat.primeFactorsList_prime h.1]
  rw [mul_zero,zero_add,back]
  split
  · exact le_rfl
  exact plus_nn N n hc

def pool (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ box N, price N i * ∑ q ∈ partners N (prod i), f (N-prod i*q)

def full (N m : ℕ) := ∑ q ∈ partners N m, rough N (N-m*q)

lemma gross_excess (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : Good N S) :
    ∑ m ∈ S, (full N m - baseline N m) ≤ H N / 10^241 := by
  have h := C86N10.switch_bound hn he hs
  have eq : ((region N S).card:ℝ) = ∑ m ∈ S, ((partners N m).card:ℝ) := by
    rw [C86N10.region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have eq' : (∑ t ∈ region N S, rough N (N-t.1*t.2)) = ∑ m ∈ S, full N m := by
    rw [C86N10.region,sum_filter,sum_product]
    exact sum_congr rfl fun m _ => by simp only; rw [← sum_filter]; rfl
  unfold baseline
  rw [sum_sub_distrib,←eq',sub_le_iff_le_add',← mul_sum,←eq]
  exact (sum_le_sum fun t ht => C86N10.dominates hn ht).trans h

private lemma full_weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ box N, price N i * full N (prod i)) ≤
      (∑ i ∈ box N, price N i * baseline N (prod i)) + H N / 10^241 := by
  let d (i : Idx) := full N (prod i) - baseline N (prod i)
  let S := (box N).filter fun i => 0 < d i
  have hs : S ⊆ box N := filter_subset _ _
  have h := gross_excess hn he (S:=S.image prod)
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

private lemma actual_charge (hn : threshold ≤ N) :
    Cut87.bill N (target N) ≤ (z N:ℝ)+1 +
      (∑ i ∈ box N, price N i * actual N (prod i)) := by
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
  refine sum_le_sum fun i hi => ?_
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card
    (show ((target N).filter fun p => p ∈ out N i) ⊆ out N i from
      fun _ hp => (mem_filter.mp hp).2)).trans card_image_le)) (box_nn hi)

theorem gross (hn : threshold ≤ N) (he : Even N) :
    3 * ((z N:ℝ)+1) + H N / 10^90 + pool N (rough N) ≤ 0.397501190616559035 * H N := by
  have hp := P13.hpos (above hn)
  have h := sum_le_sum (s:=box N) (fun _ h => pointwise hn h)
  rw [← mul_sum] at h
  conv_rhs at h => rw [A88N10.box,sum_sigma]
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
  have hw := full_weighted hn he
  change pool N (rough N) ≤ _ at hw
  linarith only [hp,hm,hw,Product86.cutoff_small hn,
    mul_le_mul_of_nonneg_left (volume_bound hn) hp.le]

theorem triangle (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : |c| ≤ 1) :
    (1+c) * Cut87.bill N (target N) + pool N (back N c) + ((z N:ℝ)+1) + H N / 10^90 ≤
      0.397501190616559035 * H N + c * pool N (osc N) := by
  have h0 : 0 ≤ 1+c := by linarith only [(abs_le.mp hc).1]
  have h : (1+c) * (∑ i ∈ box N, price N i * actual N (prod i)) +
      pool N (back N c) ≤ pool N (rough N) + c * pool N (osc N) := by
    unfold pool
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm (1+c),mul_left_comm c,←mul_add,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (box_nn hi)
    rw [actual,events,←sum_boole,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun q _ => tilt hn _ hc
  linarith only [h,gross hn he,mul_le_mul_of_nonneg_left (actual_charge hn) h0,
    mul_le_mul_of_nonneg_right (abs_le.mp hc).2 (show 0 ≤ (z N:ℝ)+1 by positivity)]

#print axioms triangle

def exterior (N : ℕ) (f : ℕ → ℝ) := ∑ v ∈ Product85.region N, f (N-v.1*v.2)

theorem outside (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : |c| ≤ 1) :
    (1+c) * (OffDiagonal.count N:ℝ) + exterior N (back N c) / 2 ≤
      2.854462295816931 * H N + c * (exterior N (osc N)/2 + ((z N:ℝ)+1)) := by
  have h0 : 0 ≤ 1+c := by linarith only [(abs_le.mp hc).1]
  have h : (1+c) * ((Product85.survivors N).card:ℝ) + exterior N (back N c) ≤
      (1+c) * (Product85.tiny N (z N)).card +
      ∑ v ∈ Product85.region N, payment N (weight N) v + c * exterior N (osc N) := by
    unfold Product85.survivors Product85.tiny exterior
    rw [← sum_boole,← sum_boole,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    let n := N-v.1*v.2
    have ha : (if n.Prime then (1:ℝ) else 0) ≤
        (if n ≤ z N then 1 else 0) + (if n.Prime ∧ z N < n then 1 else 0) := by
      by_cases hh : n ≤ z N
      · split_ifs <;> norm_num
      simp [hh,not_le.mp hh]
    have hb : rough N n ≤ payment N (weight N) v := A86N09.dominates hn hv
    change (1+c) * (if n.Prime then (1:ℝ) else 0) + back N c n ≤
      (1+c) * (if n ≤ z N then 1 else 0) + payment N (weight N) v + c * osc N n
    linarith only [mul_le_mul_of_nonneg_left ha h0,tilt hn n hc,hb]
  have ht : ((Product85.tiny N (z N)).card:ℝ) ≤ 2 * ((z N:ℝ)+1) := by
    exact_mod_cast Product85.tiny_le N (z N)
  have hd : 2 * (OffDiagonal.count N:ℝ) ≤ (Product85.survivors N).card := by
    exact_mod_cast Product85.twice N
  have hb := Product86.cost hn he
  unfold Product85.price at hb
  linarith only [h,mul_le_mul_of_nonneg_left ht h0,mul_le_mul_of_nonneg_left hd h0,hb,
    Product85.weighted hn he (A86N09.upper hn).unit]

#print axioms outside

/-- One representative per unordered exterior pair. The box witness need
not be unique. In particular no ordering of the last two factors is assumed. -/
abbrev Triple := (Σ _ : Idx, ℕ)
def rows (N : ℕ) := (box N).sigma fun i => partners N (prod i)
def value (a : Triple) := prod a.1 * a.2
def cross (N : ℕ) := (Product85.region N).filter fun v =>
  v.1 < v.2 ∧ ∃ a ∈ rows N, value a = N - v.1*v.2

lemma rough_factor (hn : threshold ≤ N) (hp : p.Prime)
    (hl : 0.166633 * log N ≤ log p) : ∀ d ∈ cutPrimes N, ¬ d ∣ p := by
  intro d hd hdv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N 0.166633 d hd) hp).mp hdv
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  exact ((div_lt_iff₀ hL).mp (mem_filter.mp hd).2.1).not_ge hl

lemma row_facts (hn : threshold ≤ N) {a : Triple} (ha : a ∈ rows N) :
    rough N (value a) = 1 ∧ (value a).primeFactorsList.length = 3 ∧
    0.039 ≤ price N a.1 := by
  obtain ⟨hi,hq⟩ := mem_sigma.mp ha
  obtain ⟨hr,hs,_,_,h1,_,h2,_⟩ := data hi
  obtain ⟨hq',hl⟩ := mem_filter.mp (mem_filter.mp hq).1
  have hq0 := (mem_filter.mp hq').2
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  rw [foot,max_le_iff] at h2
  have hx : 0.166633 ≤ size N a.1.1 := by linarith only [h1]
  have hy := hx.trans h2.1
  have hd1 := rough_factor hn hr ((le_div_iff₀ hL).mp hx)
  have hd2 := rough_factor hn hs ((le_div_iff₀ hL).mp hy)
  have hd3 := rough_factor hn hq0 (by linarith only [hl,hL])
  refine ⟨?_,?_,?_⟩
  · unfold rough siftInd value A88N10.prod
    refine ite_eq_left fun d hd => ?_
    have hd' := Sift.is_prime N 0.166633 d hd
    rw [hd'.dvd_mul,hd'.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨hd1 d hd,hd2 d hd⟩,hd3 d hd⟩
  · rw [value,A88N10.prod,(Nat.perm_primeFactorsList_mul
      (Nat.mul_ne_zero hr.ne_zero hs.ne_zero) hq0.ne_zero).length_eq,
      List.length_append,(Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hs,
      Nat.primeFactorsList_prime hq0]
  unfold A88N10.price A88N10.fee
  exact le_min (by linarith only [h1]) (by linarith only [h2.2])

lemma pair_facts (hn : threshold ≤ N) {v : ℕ × ℕ} (hv : v ∈ Product85.region N) :
    rough N (v.1*v.2) = 1 ∧ (v.1*v.2).primeFactorsList.length = 2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hv).1
  obtain ⟨hx,h1⟩ := mem_filter.mp hx
  obtain ⟨hy,h2⟩ := mem_filter.mp hy
  have hr := (mem_filter.mp hx).2
  have hs := (mem_filter.mp hy).2
  have hL := log_natCast_nonneg N
  constructor
  · unfold rough siftInd
    refine ite_eq_left fun d hd => ?_
    rw [(Sift.is_prime N 0.166633 d hd).dvd_mul]
    exact not_or.mpr ⟨rough_factor hn hr (by linarith only [hL,h1]) d hd,
      rough_factor hn hs (by linarith only [hL,h2]) d hd⟩
  rw [(Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq]
  simp [Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hs]

lemma reflected_inj (N : ℕ) :
    Set.InjOn (fun v : ℕ × ℕ => N-v.1*v.2) (↑(cross N)) := by
  rintro ⟨r,q⟩ hx ⟨s,t⟩ hy he
  simp only [cross,mem_coe,Product85.region,mem_filter,mem_product,OffDiagonal.outer,primes] at hx hy
  obtain ⟨⟨⟨⟨⟨_,hr⟩,_⟩,⟨⟨_,hq⟩,_⟩⟩,hxN⟩,hrq,_⟩ := hx
  obtain ⟨⟨⟨⟨⟨_,hs⟩,_⟩,⟨⟨_,ht⟩,_⟩⟩,hyN⟩,hst,_⟩ := hy
  change N - r * q = N - s * t at he
  have hprod : r * q = s * t := by omega
  have upper {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
      (hbc : b < c) (hd : a ∣ b * c) : a ≤ c := by
    rcases ha.dvd_mul.mp hd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq ha hb).mp h).le.trans hbc.le
    exact ((Nat.prime_dvd_prime_iff_eq ha hc).mp h).le
  have hqt : q = t := le_antisymm
    (upper hq hs ht hst (hprod ▸ dvd_mul_left q r : q ∣ s * t))
    (upper ht hr hq hrq (hprod.symm ▸ dvd_mul_left t s : t ∣ r * q))
  subst t
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq.pos hprod) rfl

/-- Actual two-dimensional prices of all openings over a given exterior
pair. They are added even if two openings represent the same integer. -/
def angles (N : ℕ) (v : ℕ × ℕ) :=
  ∑ a ∈ rows N, if value a = N-v.1*v.2 then price N a.1 else 0

def angular (N : ℕ) := ∑ v ∈ cross N, angles N v

theorem angular_floor (hn : threshold ≤ N) :
    0.039 * (cross N).card ≤ angular N := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨a,ha,he⟩ := (mem_filter.mp hv).2.2
  unfold angles
  refine le_trans ?_ (single_le_sum (f:=fun a =>
    if value a = N-v.1*v.2 then price N a.1 else 0)
    (fun b hb => ite_nonneg (box_nn (mem_sigma.mp hb).1) le_rfl) ha)
  rw [ite_eq_left he]
  exact (row_facts hn ha).2.2

theorem angular_refund (hn : threshold ≤ N) {c : ℝ} (hc : |c| ≤ 1) :
    (1-c) * angular N ≤ pool N (back N c) := by
  have eq : pool N (back N c) =
      ∑ a ∈ rows N, price N a.1 * back N c (N-value a) := by
    rw [rows,sum_sigma]
    simp only [pool,value,mul_sum]
  rw [eq,angular]
  unfold angles
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a ha => ?_
  by_cases h : ∃ v ∈ cross N, value a = N-v.1*v.2
  · obtain ⟨v,hv,he⟩ := h
    rw [sum_eq_single_of_mem v hv,ite_eq_left he]
    · have hx := (mem_filter.mp hv).1
      obtain ⟨hr,hl⟩ := pair_facts hn hx
      rw [he,Nat.sub_sub_self (mem_filter.mp hx).2]
      have e : back N c (v.1*v.2) = 1-c := by
        norm_num [back,osc,hl,hr]; ring
      rw [e,mul_comm]
    intro u hu huv
    exact ite_eq_right (fun he' => huv (reflected_inj N hu hv (he'.symm.trans he)))
  have hz : (∑ v ∈ cross N, if value a = N-v.1*v.2 then price N a.1 else 0) = 0 :=
    sum_eq_zero fun v hv => ite_eq_right fun e => h ⟨v,hv,e⟩
  rw [hz,mul_zero]
  exact mul_nonneg (box_nn (mem_sigma.mp ha).1) (back_nn _ _ hc)

theorem cross_triangle (hn : threshold ≤ N) {c : ℝ} (hc : |c| ≤ 1) :
    0.039 * (1-c) * (cross N).card ≤ pool N (back N c) := by
  linarith only [angular_refund hn hc,mul_le_mul_of_nonneg_left (angular_floor hn)
    (sub_nonneg.mpr (abs_le.mp hc).2)]

theorem cross_exterior (hn : threshold ≤ N) {c : ℝ} (hc : |c| ≤ 1) :
    (1+c) * (cross N).card ≤ exterior N (back N c) / 2 := by
  let S := cross N
  let T := S.image Prod.swap
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hv).2.1.not_ge (mem_filter.mp hu).2.1.le
  have ht : T ⊆ Product85.region N := by
    intro v hv
    obtain ⟨⟨r,s⟩,hw,rfl⟩ := mem_image.mp hv
    have h := (mem_filter.mp hw).1
    simp only [Product85.region,mem_filter,mem_product,Prod.swap] at h ⊢
    rw [Nat.mul_comm s r]
    exact ⟨h.1.symm,h.2⟩
  let g := fun v : ℕ × ℕ => back N c (N-v.1*v.2)
  have h : ∑ v ∈ S ∪ T, g v ≤ exterior N (back N c) :=
    sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) ht)
      (fun v _ _ => back_nn _ _ hc)
  have eq : (∑ v ∈ T, g v) = ∑ v ∈ S, g v := by
    rw [show T = S.image Prod.swap by rfl,sum_image (Prod.swap_injective.injOn)]
    exact sum_congr rfl fun v _ => by simp only [g,Prod.fst_swap,Prod.snd_swap,mul_comm]
  have e : (∑ v ∈ S, g v) = ((cross N).card:ℝ) * (1+c) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨a,ha,hv'⟩ := (mem_filter.mp hv).2.2
    obtain ⟨hr,hl,_⟩ := row_facts hn ha
    unfold g
    rw [← hv']
    norm_num [back,osc,hl,hr]
  rw [sum_union hd,eq,e] at h
  linarith only [h]

#print axioms cross_triangle
#print axioms cross_exterior

/-- A second switch, for the one-short-factor rows. -/
def flank (N : ℕ) (f : ℕ → ℝ) :=
  ∑ v ∈ C86N05.region (Volume88.high N) N, A88N15.unit N v.1 * f (C86N05.rem N v)

lemma rough_le (hn : threshold ≤ N) (n : ℕ) :
    rough N n ≤ A86N16.divisorSum N (weight N) n := by
  unfold A86N16.divisorSum
  rw [A86N09.transfer hn _ (fun q h => by simp [h]), ← sum_filter]
  change siftInd (cutPrimes N) n ≤ wSum (cutPrimes N) (weight N) n
  have hD : 1 < Kernel53.level N 0.166633 (A86N09.radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166633) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem flank_gross (hn : threshold ≤ N) (he : Even N) :
    flank N (rough N) ≤ Volume88.charge N + H N / 10^125 := by
  have hs := Band88.admissible hn (show Volume88.high N ⊆ Volume88.window N from sdiff_subset)
  have hu : ∀ m ∈ Volume88.high N, 0 ≤ A88N15.unit N m ∧ A88N15.unit N m ≤ 1 :=
    fun m _ => ⟨A88N15.unit_nonneg N m, (min_le_left _ _).trans (by norm_num)⟩
  exact (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (rough_le hn (C86N05.rem N v))
    (A88N15.unit_nonneg N v.1)).trans (Switch88.weighted hn he hs _ hu)

open A88N15 (key kept portion key_facts triples)
open A85N11 (adjusted)
open Cut87 (bill)
open Volume88 (sideRows)
open Reduce88 (survivor)

lemma flank_input (hn : threshold ≤ N) :
    bill N (sideRows N) ≤
      flank N (fun p => if p.Prime ∧ z N < p then 1 else 0) + H N / 10^100 := by
  let T := kept N (Volume88.high N)
  have hside : bill N (sideRows N) ≤ bill N (portion N (Volume88.high N)) := by
    refine sum_le_sum_of_subset_of_nonneg (Volume88.side_cover hn) fun p hp _ => ?_
    have hh : p ∈ B86N11.thin N := (mem_filter.mp (mem_filter.mp hp).1).1
    exact (mem_filter.mp (mem_filter.mp hh).1).2.le
  refine hside.trans ((A88N15.discard hn _).trans (add_le_add ?_ le_rfl))
  have ht : ∀ p ∈ T, key N p ∈ C86N05.region (Volume88.high N) N ∧
      C86N05.rem N (key N p) = p ∧ p.Prime ∧ z N < p ∧
      adjusted N p = A88N15.unit N (key N p).1 :=
    fun p hp => key_facts hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hinj : Set.InjOn (key N) (↑T) := by
    intro p hp q hq he
    exact (ht p hp).2.1.symm.trans ((congrArg (C86N05.rem N) he).trans (ht q hq).2.1)
  refine sum_le_sum_of_injOn (key N) hinj ?_ ?_ ?_
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  · intro p hp
    obtain ⟨_,he,hp',hz,hu⟩ := ht p hp
    simp [he,hp',hz,hu]
  exact fun v _ _ => mul_nonneg (A88N15.unit_nonneg N _) (ite_nonneg zero_le_one le_rfl)

theorem flank_bound (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : |c| ≤ 1) :
    (1+c) * bill N (sideRows N) + flank N (back N c) ≤
      Volume88.charge N + c * flank N (osc N) + H N / 10^99 := by
  have h0 : 0 ≤ 1+c := by linarith only [(abs_le.mp hc).1]
  have h : (1+c) * flank N (fun p => if p.Prime ∧ z N < p then 1 else 0) +
      flank N (back N c) ≤ flank N (rough N) + c * flank N (osc N) := by
    unfold flank
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm (1+c),mul_left_comm c,←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (tilt hn _ hc) (A88N15.unit_nonneg _ _)
  have hp := P13.hpos (above hn)
  linarith only [h,flank_gross hn he,mul_le_mul_of_nonneg_left (flank_input hn) h0,hp,
    mul_le_mul_of_nonneg_right (abs_le.mp hc).2 hp.le]

#print axioms flank_bound

def spare (N : ℕ) := Bill88.reserve N - 0.0003075 * H N -
  0.178 * Balance87.productSlack N

theorem spare_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ spare N := by
  have h := Bill88.floor hn he
  unfold Balance87.credit at h
  unfold spare
  linarith only [h,C86N18.retained_nn hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]

/-- Independent tilts for the two orientations of the crossing. -/
theorem paired (hn : threshold ≤ N) (he : Even N) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (1+a) * bill N (target N) + 0.178 * (1+b) * (OffDiagonal.count N:ℝ) +
      (0.039 * (1-a) + 0.178 * (1+b)) * (cross N).card ≤
    0.905595479271972753 * H N + a * pool N (osc N) +
      0.089 * b * exterior N (osc N) := by
  linarith only [triangle hn he ha,outside hn he hb,cross_triangle hn ha,cross_exterior hn hb,
    mul_le_mul_of_nonneg_right (abs_le.mp hb).2 (show 0 ≤ (z N:ℝ)+1 by positivity),
    Nat.cast_nonneg (α:=ℝ) (z N),P13.hpos (above hn)]

theorem zero_refund (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + pool N (back N 0) ≤ 0.397501190616559035 * H N := by
  linarith only [triangle hn he (c:=0) (by norm_num),Nat.cast_nonneg (α:=ℝ) (z N),P13.hpos (above hn)]

theorem zero_signed (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + pool N (back N 1) / 2 ≤
      0.1987505953082795175 * H N + pool N (osc N)/2 := by
  linarith only [triangle hn he (c:=1) (by norm_num),Nat.cast_nonneg (α:=ℝ) (z N),P13.hpos (above hn)]

/-- Each unordered crossing saves at least 0.039 on the triple side
and 0.178 on the product side. The product slack is taken out of
the reserve before using this estimate. -/
theorem paired_net (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + spare N + 0.217 * (cross N).card ≤
      0.397193690616559035 * H N + bill N (sideRows N) := by
  rw [Bill88.net,Volume88.split hn,spare,Balance87.productSlack]
  linarith only [paired hn he (a:=0) (b:=0) (by norm_num) (by norm_num)]

theorem all_refunds (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + spare N + pool N (back N 0) +
      0.089 * exterior N (back N 0) + flank N (back N 0) ≤
    0.397193690616559035 * H N + Volume88.charge N + H N / 10^99 := by
  rw [Bill88.net,Volume88.split hn,spare,Balance87.productSlack]
  linarith only [zero_refund hn he,outside hn he (c:=0) (by norm_num),
    flank_bound hn he (c:=0) (by norm_num)]

#print axioms zero_refund
#print axioms zero_signed
#print axioms paired
#print axioms paired_net
#print axioms all_refunds

/-- Combined signed correlation. Only Ω, the roughness test and
the three switch domains occur here. No primality test on the output. -/
def correlation (N : ℕ) := pool N (osc N) + flank N (osc N) + 0.089 * exterior N (osc N)

def recovery (N : ℕ) :=
  pool N (back N 1) + flank N (back N 1) + 0.089 * exterior N (back N 1)

theorem recovery_lower (hn : threshold ≤ N) :
    0.356 * (cross N).card ≤ recovery N := by
  have hc : |(1:ℝ)| ≤ 1 := by norm_num
  have hl : 0 ≤ flank N (back N 1) := sum_nonneg fun v _ =>
    mul_nonneg (A88N15.unit_nonneg _ _) (back_nn _ _ hc)
  unfold recovery
  linarith only [cross_triangle hn hc,cross_exterior hn hc,hl]

theorem signed_net (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + spare N + recovery N / 2 ≤
      (Volume88.charge N + correlation N) / 2 - 0.0556040490194273415 * H N := by
  rw [Bill88.net,Volume88.split hn,spare,Balance87.productSlack,correlation,recovery]
  have hc : |(1:ℝ)| ≤ 1 := by norm_num
  linarith only [triangle hn he hc, outside hn he hc, flank_bound hn he hc,
    Nat.cast_nonneg (α:=ℝ) (z N),P13.hpos (above hn)]

/-- A failure must force a positive excess of the signed sum plus
the one-side switch volume over the intersection credit. -/
theorem barrier (hn : threshold ≤ N) (he : Even N) :
    0.293790594011060933 * H N + 2 * spare N + 0.356 * (cross N).card <
      Volume88.charge N + correlation N + 0.356 * Close86.gap N := by
  linarith only [signed_net hn he,Bill88.residual hn he,recovery_lower hn]

open Charge55 in
theorem point (hn : threshold ≤ N) (he : Even N)
    (hc : Volume88.charge N + correlation N ≤
      0.293790594011060933 * H N + 2 * spare N + recovery N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  refine Close88.point hn he (Or.inl ?_)
  linarith only [signed_net hn he,hc]

#print axioms signed_net
#print axioms barrier
#print axioms point

/-- The complementary parity classes can be retained at the same time.
These include the two triple inputs opposite rough odd composites and
the exterior pairs opposite rough even composites. -/
lemma back_split (N n : ℕ) :
    back N 1 n + back N (-1) n = 2 * back N 0 n := by
  unfold back
  split <;> ring

theorem even_odd (hn : threshold ≤ N) :
    angular N + pool N (back N 1)/2 ≤ pool N (back N 0) ∧
    2 * (cross N).card + exterior N (back N (-1))/2 ≤ exterior N (back N 0) := by
  have h : pool N (back N 1) + pool N (back N (-1)) = 2 * pool N (back N 0) := by
    unfold pool
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [←mul_add,←sum_add_distrib,mul_left_comm (2:ℝ)]
    refine congrArg (price N i * ·) ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => back_split N _
  have k : exterior N (back N 1) + exterior N (back N (-1)) =
      2 * exterior N (back N 0) := by
    unfold exterior
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun v _ => back_split N _
  constructor
  · linarith only [h,angular_refund hn (c:=-1) (by norm_num)]
  linarith only [k,cross_exterior hn (c:=1) (by norm_num)]

def overlap (N : ℕ) := angular N + 0.178 * (cross N).card +
  pool N (back N 1)/2 + 0.0445 * exterior N (back N (-1))

theorem overlap_floor (hn : threshold ≤ N) : 0.217 * (cross N).card ≤ overlap N := by
  have h : 0 ≤ pool N (back N 1) :=
    sum_nonneg fun i hi => mul_nonneg (box_nn hi) (sum_nonneg fun q _ =>
      back_nn _ _ (by norm_num))
  have k : 0 ≤ exterior N (back N (-1)) :=
    sum_nonneg fun v _ => back_nn _ _ (by norm_num)
  unfold overlap
  linarith only [angular_floor hn,h,k]

theorem overlap_net (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + spare N + overlap N ≤
      0.397193690616559035 * H N + bill N (sideRows N) := by
  rw [Bill88.net,Volume88.split hn,spare,Balance87.productSlack,overlap]
  obtain ⟨h,k⟩ := even_odd hn
  linarith only [zero_refund hn he,outside hn he (c:=0) (by norm_num),h,k]

theorem overlap_zero (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + angular N + pool N (back N 1)/2 ≤
      0.397501190616559035 * H N := by
  linarith only [zero_refund hn he,(even_odd hn).1]

#print axioms angular_refund
#print axioms overlap_zero
#print axioms overlap_net
#print axioms overlap_floor

/-- All counts below count openings, except cross which counts sorted
exterior pairs. The predicates refer to the opposite side of N. -/
def threeThree (N : ℕ) := (rows N).filter fun a =>
  rough N (N-value a) = 1 ∧ (N-value a).primeFactorsList.length = 3
def twoTwo (N : ℕ) := (Product85.region N).filter fun v =>
  rough N (N-v.1*v.2) = 1 ∧ (N-v.1*v.2).primeFactorsList.length = 2
def sideHits (N : ℕ) := (C86N05.region (Volume88.high N) N).filter fun v =>
  rough N (C86N05.rem N v) = 1 ∧ 2 ≤ (C86N05.rem N v).primeFactorsList.length

theorem high_unit {m : ℕ} (hm : m ∈ Volume88.high N) : 0.099 ≤ A88N15.unit N m := by
  obtain ⟨hw,hx⟩ := mem_sdiff.mp hm
  obtain ⟨r,s,hr,hs,h1,h2,h3,h4,_,hN,rfl⟩ := A88N15.mem_products.mp hw
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! he
    have h : size N s ≤ size N r := div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_le.mpr he)) (log_natCast_nonneg N)
    linarith only [h,h2,h3]
  have hlow : 0.35 ≤ size N r + size N s := by
    by_contra! h
    apply hx
    refine mem_filter.mpr ⟨A88N15.mem_products.mpr
      ⟨r,s,hr,hs,h1,h2,h3,h4,by linarith only [h],hN,rfl⟩,?_⟩
    rw [size,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne'
      (Nat.cast_pos.mpr ps.pos).ne',add_div]
    unfold size at h
    norm_num
    linarith only [h]
  rw [A88N15.unit_eq pr ps hrs]
  exact le_min (by norm_num) (le_max_of_le_right (by linarith only [hlow,h2]))

theorem side_return (N : ℕ) :
    0.099 * (sideHits N).card ≤ flank N (back N 0) := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  unfold flank
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show sideHits N ⊆ _ from filter_subset _ _) (fun v _ _ =>
      mul_nonneg (A88N15.unit_nonneg _ _) (back_nn _ _ (by norm_num))))
  refine sum_le_sum fun v hv => ?_
  obtain ⟨h,hr,hl⟩ := mem_filter.mp hv
  simpa [back,hr,hl] using high_unit (mem_product.mp (mem_filter.mp h).1).1

theorem self_returns (hn : threshold ≤ N) :
    0.078 * (threeThree N).card ≤ pool N (back N 1) ∧
    2 * ((twoTwo N).card:ℝ) ≤ exterior N (back N (-1)) := by
  constructor
  · have eq : pool N (back N 1) =
        ∑ a ∈ rows N, price N a.1 * back N 1 (N-value a) := by
      rw [rows,sum_sigma]
      simp only [pool,value,mul_sum]
    rw [eq,mul_comm,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show threeThree N ⊆ rows N from filter_subset _ _) (fun a ha _ =>
        mul_nonneg (box_nn (mem_sigma.mp ha).1) (back_nn _ _ (by norm_num))))
    refine sum_le_sum fun a ha => ?_
    obtain ⟨h,hr,hl⟩ := mem_filter.mp ha
    have h2 : back N 1 (N-value a) = 2 := by norm_num [back,osc,hr,hl]
    rw [h2]
    linarith only [(row_facts hn h).2.2]
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  unfold exterior
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show twoTwo N ⊆ Product85.region N from filter_subset _ _)
    (fun v _ _ => back_nn _ _ (by norm_num)))
  refine sum_le_sum fun v hv => ?_
  obtain ⟨_,hr,hl⟩ := mem_filter.mp hv
  norm_num [back,osc,hr,hl]

/-- The mixed count and the two self interactions debit disjoint
parity classes in each sieve. The last count uses the short-factor switch. -/
theorem bands (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + spare N + angular N + 0.178 * (cross N).card +
      0.039 * (threeThree N).card + 0.089 * (twoTwo N).card + 0.099 * (sideHits N).card ≤
      0.397193690616559035 * H N + Volume88.charge N := by
  rw [Bill88.net,Volume88.split hn,spare,Balance87.productSlack]
  obtain ⟨h,k⟩ := even_odd hn
  obtain ⟨hh,kk⟩ := self_returns hn
  have hc : |(0:ℝ)| ≤ 1 := by norm_num
  linarith only [triangle hn he hc,outside hn he hc,flank_bound hn he hc,h,k,hh,kk,
    side_return N,P13.hpos (above hn),Nat.cast_nonneg (α:=ℝ) (z N)]

#print axioms high_unit
#print axioms side_return
#print axioms self_returns
#print axioms bands

def sideThree (N : ℕ) := (C86N05.region (Volume88.high N) N).filter fun v =>
  rough N (C86N05.rem N v) = 1 ∧ (C86N05.rem N v).primeFactorsList.length = 3

/-- A criterion using only Ω=3 on the returned side. In particular it
does not require the full odd composite mass in recovery. -/
def returned (N : ℕ) : ℝ := 0.356 * (cross N).card +
  0.078 * (threeThree N).card + 0.198 * (sideThree N).card

theorem returned_le (hn : threshold ≤ N) : returned N ≤ recovery N := by
  have h : 0.198 * (sideThree N).card ≤ flank N (back N 1) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    unfold flank
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show sideThree N ⊆ _ from filter_subset _ _) (fun v _ _ =>
        mul_nonneg (A88N15.unit_nonneg _ _) (back_nn _ _ (by norm_num))))
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hx,hr,hl⟩ := mem_filter.mp hv
    have e : back N 1 (C86N05.rem N v) = 2 := by norm_num [back,osc,hr,hl]
    rw [e]
    linarith only [high_unit (mem_product.mp (mem_filter.mp hx).1).1]
  unfold returned recovery
  linarith only [h,(self_returns hn).1,cross_exterior hn (c:=1) (by norm_num)]

theorem signed_bands (hn : threshold ≤ N) (he : Even N) :
    0.293790594011060933 * H N + 2 * spare N + returned N <
      Volume88.charge N + correlation N + 0.356 * Close86.gap N := by
  linarith only [signed_net hn he,Bill88.residual hn he,returned_le hn]

/-- Quantitative alternative on the original zero sector. -/
theorem zero_bands (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + 0.039 * (threeThree N).card ≤
      min (0.397501190616559035 * H N - angular N)
        (0.1987505953082795175 * H N + pool N (osc N)/2) := by
  exact le_min (by linarith only [overlap_zero hn he,(self_returns hn).1])
    (by linarith only [zero_signed hn he,(self_returns hn).1])

#print axioms spare_nn
#print axioms angular_floor
#print axioms returned_le
#print axioms signed_bands
#print axioms zero_bands
end Article169.B89N10
