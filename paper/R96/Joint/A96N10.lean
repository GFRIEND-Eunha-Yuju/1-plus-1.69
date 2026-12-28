import Pair95
import A93N08

/-! Retain the entire three-orientation charge on rejected products.
The Rosser sums on rejected complements are nonnegative. Some are 1 or 3
even though the complementary integer has a divisor among the cut primes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A96N10
open Finset Real
open V04 (size)
open Square94 (part)
open A95N10 (d top prod logpos term refund cells used count u bill info pinfo reindex)
open A88N05 (region)
open A90N09.Joint (mass payment weight cutPrimes radius level_eq)
open Annulus94 (epsilon)
open A94N20 (densitySave)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open B95N20 (V room rate discrepancy returned saving credit triples outside excess
  scale scale_pos inside dp)
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N m a b c : ℕ}

def shapes (N : ℕ) := (Ioo 1 N).filter fun m ↦ Squarefree m ∧
  m.primeFactorsList.length = 3 ∧
  ∀ p : ℕ, p ∈ m.primeFactorsList → (N:ℝ)^d ≤ (p:ℝ)
def rejected (N : ℕ) := shapes N \ triples N
def pay (N m : ℕ) := wSum (cutPrimes N) (weight N) (N-m)
def tariff (N m : ℕ) := (1 + 2 * (1-size N m)) * pay N m
def lost (N : ℕ) := ∑ m ∈ rejected N, tariff N m

theorem pay_nn (hn : threshold ≤ N) (hm : m ∈ shapes N) : 0 ≤ pay N m := by
  have hx : (m,1) ∈ region {m} {1} N :=
    mem_filter.mpr ⟨by simp,by simpa using (mem_Ioo.mp (mem_filter.mp hm).1).2.le⟩
  have h := A90N09.Joint.Flex.dominates _ _ hn hx
  rw [A90N09.Joint.Flex.payment_eq _ _ hn hx] at h
  change siftInd (cutPrimes N) (N-m*1) ≤ wSum _ _ _ at h
  simp only [mul_one] at h
  refine le_trans ?_ h
  unfold siftInd
  split <;> norm_num

theorem tariff_ge (hn : threshold ≤ N) (hm : m ∈ shapes N) :
    pay N m ≤ tariff N m := by
  obtain ⟨h0,hl⟩ := mem_Ioo.mp (mem_filter.mp hm).1
  have hu : size N m ≤ 1 := by
    rw [size,div_le_iff₀ (logpos hn),one_mul]
    exact log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hl.le)
  exact le_mul_of_one_le_left (pay_nn hn hm) (by linarith only [hu])

/- Use the three cells of B95N20.charge with their common, actual
payment. The complementary sieve need not have accepted the product. -/
theorem split_one (hn : threshold ≤ N) (hm : m ∈ shapes N)
    (ha : a ∈ A95N10.P N) (hb : b ∈ A95N10.P N) (hc : c ∈ A95N10.P N) (hab : a ≠ b)
    (e : a*b*c = m) (hs : size N a + size N b + size N c ≤ 1) :
    (a*b,c) ∈ cells N m ∧ (1 - (size N a + size N b)) * pay N m = term N (a*b,c) := by
  have he : a*b ∈ A95N10.S N := mem_image.mpr ⟨(a,b),mem_filter.mpr
    ⟨mem_product.mpr ⟨ha,hb⟩,hab,show size N a + size N b ≤ 1-d by
      linarith only [hs,(mem_filter.mp hc).2.1]⟩,rfl⟩
  have hr : (a*b,c) ∈ region (A95N10.S N) (A95N10.P N) N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨he,hc⟩,e.trans_le (mem_Ioo.mp (mem_filter.mp hm).1).2.le⟩
  have hp : payment N (weight N) (a*b,c) = pay N m := by
    rw [A90N09.Joint.Flex.payment_eq _ _ hn hr]
    change wSum _ _ (N-a*b*c) = _
    rw [e]
    rfl
  have hu : 1 - (size N a + size N b) = u N (a*b) := by
    have pa := (pinfo hn ha).1
    have pb := (pinfo hn hb).1
    unfold u size
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pa.ne_zero) (by exact_mod_cast pb.ne_zero),add_div]
  refine ⟨mem_filter.mpr ⟨hr,e⟩,?_⟩
  change _ = u N (a*b) * payment N (weight N) (a*b,c)
  rw [hu,hp]

theorem charge (hn : threshold ≤ N) (hm : m ∈ shapes N) :
    tariff N m ≤ ∑ x ∈ cells N m, term N x := by
  obtain ⟨hr,hs,h3,hz⟩ := mem_filter.mp hm
  obtain ⟨h0,hl⟩ := mem_Ioo.mp hr
  have hn0 : m ≠ 0 := by omega
  obtain ⟨a,b,c,e⟩ := List.length_eq_three.mp h3
  have he := Nat.prod_primeFactorsList hn0
  rw [e] at he
  simp only [List.prod_cons,List.prod_nil,mul_one,← mul_assoc] at he
  rw [Nat.squarefree_iff_nodup_primeFactorsList hn0,e] at hs
  simp at hs
  have hab : a ≠ b := by tauto
  have hac : a ≠ c := by tauto
  have hbc : b ≠ c := by tauto
  have entry (t : ℕ) (ht : t ∈ m.primeFactorsList) :
      t ∈ primes N ∧ d ≤ size N t := by
    have pr := Nat.prime_of_mem_primeFactorsList ht
    have hd := ((Nat.mem_primeFactorsList hn0).mp ht).2
    have hlog := log_le_log (rpow_pos_of_pos
      (zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)) _) (hz t ht)
    rw [log_rpow (zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn))] at hlog
    exact ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (by omega) hd).trans_lt hl),pr⟩,
      (le_div_iff₀ (logpos hn)).mpr hlog⟩
  obtain ⟨pa,xa⟩ := entry a (by simp [e])
  obtain ⟨pb,xb⟩ := entry b (by simp [e])
  obtain ⟨pc,xc⟩ := entry c (by simp [e])
  have hpa : (a:ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp pa).2.ne_zero
  have hpb : (b:ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp pb).2.ne_zero
  have hpc : (c:ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp pc).2.ne_zero
  have eq : size N m = size N a + size N b + size N c := by
    unfold size
    rw [← he,Nat.cast_mul,Nat.cast_mul,log_mul (mul_ne_zero hpa hpb) hpc,
      log_mul hpa hpb,add_div,add_div]
  have hu : size N a + size N b + size N c ≤ 1 := by
    rw [← eq,size,div_le_iff₀ (logpos hn),one_mul]
    exact log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hl.le)
  have ha' : a ∈ A95N10.P N := mem_filter.mpr ⟨pa,xa,by unfold top; linarith only [hu,xb,xc]⟩
  have hb' : b ∈ A95N10.P N := mem_filter.mpr ⟨pb,xb,by unfold top; linarith only [hu,xa,xc]⟩
  have hc' : c ∈ A95N10.P N := mem_filter.mpr ⟨pc,xc,by unfold top; linarith only [hu,xa,xb]⟩
  obtain ⟨h₁,k₁⟩ := split_one hn hm ha' hb' hc' hab he hu
  obtain ⟨h₂,k₂⟩ := split_one hn hm ha' hc' hb' hac
    (by rw [← he]; ring) (by linarith only [hu])
  obtain ⟨h₃,k₃⟩ := split_one hn hm hb' hc' ha' hbc
    (by rw [← he]; ring) (by linarith only [hu])
  have hsub : {(a*b,c),(a*c,b),(b*c,a)} ⊆ cells N m :=
    insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ h _ ↦ A95N10.nn hn (mem_filter.mp h).1))
  rw [sum_insert (by simp [Ne.symm hac,Ne.symm hbc]),
    sum_insert (by simp [Ne.symm hab]),sum_singleton]
  rw [← k₁,← k₂,← k₃,tariff,eq]
  exact le_of_eq (by ring)

theorem subtotal (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ shapes N) :
    (∑ m ∈ T, tariff N m) ≤ ∑ x ∈ T.biUnion (cells N), term N x := by
  have hd : (↑T : Set ℕ).PairwiseDisjoint (cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have h := sum_le_sum (s:=T) fun _ hm ↦ charge hn (ht hm)
  rw [← sum_biUnion hd] at h
  exact h


theorem refund_lower (hn : threshold ≤ N) :
    ((outside N).card:ℝ) + excess N (outside N) + lost N ≤ refund N := by
  let A := (outside N).biUnion (cells N)
  let B := (rejected N).biUnion (cells N)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
    obtain ⟨n,hn',hy⟩ := mem_biUnion.mp hy
    have e : m = n := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    exact (mem_sdiff.mp hn').2 (e ▸ (mem_sdiff.mp hm).1)
  have hs : A ∪ B ⊆ region (A95N10.S N) (A95N10.P N) N \ used N := by
    intro x hx
    have h : ∃ m, x ∈ cells N m ∧ m ∉ part N 3 := by
      rcases mem_union.mp hx with ha|hb
      · obtain ⟨m,hm,hx⟩ := mem_biUnion.mp ha
        exact ⟨m,hx,(mem_sdiff.mp hm).2⟩
      obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hb
      exact ⟨m,hx,fun hp ↦ (mem_sdiff.mp hm).2 (inside hn hp)⟩
    obtain ⟨m,hx,hm⟩ := h
    refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1,?_⟩
    intro hu
    obtain ⟨r,hr,hy⟩ := mem_biUnion.mp hu
    have e : r = m := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2
    exact hm (e ▸ hr)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ h _ ↦ A95N10.nn hn (mem_sdiff.mp h).1))
  rw [sum_union hd]
  exact add_le_add (B95N20.subtotal hn sdiff_subset) (subtotal hn sdiff_subset)

#print axioms refund_lower

def support (N m : ℕ) := (Nat.gcd (N-m) (∏ p ∈ cutPrimes N, p)).primeFactors

/- The expansion in A93N08 depends only on the complementary integer.
Here there is no restriction to the original two-prime box. -/
theorem expand (hn : threshold ≤ N)
    (hpre : ∀ p ∈ support N m, Mertens52.start ≤ p) :
    pay N m =
      ∑ T ∈ (support N m).powerset with DPlus (radius N) T, (-1:ℝ)^T.card := by
  let g := Nat.gcd (N-m) (∏ p ∈ cutPrimes N, p)
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have hz : g ≠ 0 := Nat.gcd_ne_zero_right (Bridge.prodP_ne_zero hP)
  have hs : support N m ⊆ cutPrimes N := by
    have h := Nat.primeFactors_mono (Nat.gcd_dvd_right (N-m) (∏ p ∈ cutPrimes N, p))
      (Bridge.prodP_ne_zero hP)
    rw [Nat.primeFactors_prod hP] at h
    exact h
  · rw [pay,Bridge.wSum_eq_sum_divisors_gcd hP]
    change (∑ q ∈ g.divisors, riLam
      ((cutPrimes N).filter (· < Mertens52.start))
      ((cutPrimes N).filter (fun p ↦ ¬p < Mertens52.start))
      (DPlus (Kernel53.level N 0.16666666666666666666 (radius N))) q) = _
    have h0 : (cutPrimes N).filter (· < Mertens52.start) ∩ g.primeFactors = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (hpre p (mem_inter.mp hp).2).not_gt (mem_filter.mp (mem_inter.mp hp).1).2
    have h1 : (cutPrimes N).filter (fun p ↦ ¬p < Mertens52.start) ∩ g.primeFactors =
        support N m := inter_eq_right.mpr fun p hp ↦
          mem_filter.mpr ⟨hs hp,(hpre p hp).not_gt⟩
    rw [riLam_divSum (primeSplit_filter hP Mertens52.start) hz,
      sum_powerset_neg_one_real,h0,ite_eq_left rfl,one_mul,h1,level_eq hn]

def bad3 (N : ℕ) := (rejected N).filter fun m ↦
  ∃ a b c : ℕ, support N m = {a,b,c} ∧ c < b ∧ b < a ∧ Mertens52.start ≤ c ∧
    (a:ℝ)^3 < radius N ∧ radius N ≤ (a:ℝ)*b*c^3

theorem triple_pay (hn : threshold ≤ N) (hx : m ∈ bad3 N) :
    pay N m = 1 := by
  obtain ⟨_,a,b,c,hf,hcb,hba,hw,ha,hd⟩ := mem_filter.mp hx
  have hp : ∀ p ∈ support N m, Mertens52.start ≤ p := by
    rw [hf]
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> omega
  rw [expand hn hp,hf]
  exact A93N08.three_sum hcb hba ha hd

def bad4 (N : ℕ) := (rejected N).filter fun m ↦
  ∃ a b c d : ℕ, support N m = {a,b,c,d} ∧ d < c ∧ c < b ∧ b < a ∧ Mertens52.start ≤ d ∧
    (a:ℝ)^3 < radius N ∧ radius N ≤ (b:ℝ)*c*d^3

theorem quad_pay (hn : threshold ≤ N) (hx : m ∈ bad4 N) :
    pay N m = 3 := by
  obtain ⟨_,a,b,c,d,hf,hdc,hcb,hba,hw,ha,hd⟩ := mem_filter.mp hx
  have hp : ∀ p ∈ support N m, Mertens52.start ≤ p := by
    rw [hf]
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) <;> omega
  rw [expand hn hp,hf]
  exact A93N08.four_sum hdc hcb hba ha hd



def rebate (N : ℕ) : ℝ := (bad3 N).card + 3 * ((bad4 N).card:ℝ)
theorem rebate_le (hn : threshold ≤ N) : rebate N ≤ lost N := by
  have ht : bad3 N ⊆ rejected N := filter_subset _ _
  have hq : bad4 N ⊆ rejected N := filter_subset _ _
  unfold rebate lost
  have t := sum_boole (R:=ℝ) (fun x ↦ x ∈ bad3 N) (rejected N)
  have q := sum_boole (R:=ℝ) (fun x ↦ x ∈ bad4 N) (rejected N)
  rw [filter_mem_eq_inter,inter_eq_right.mpr ht] at t
  rw [filter_mem_eq_inter,inter_eq_right.mpr hq] at q
  rw [← t,← q,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (tariff_ge hn (mem_sdiff.mp hx).1)
  by_cases h : x ∈ bad3 N
  · have hk : x ∉ bad4 N := fun k ↦ by linarith only [triple_pay hn h,quad_pay hn k]
    rw [ite_eq_left h,ite_eq_right hk,triple_pay hn h]
    norm_num
  rw [ite_eq_right h]
  by_cases k : x ∈ bad4 N
  · rw [ite_eq_left k,quad_pay hn k]
    norm_num
  rw [ite_eq_right k,mul_zero,add_zero]
  exact pay_nn hn (mem_sdiff.mp hx).1

#print axioms rebate_le

/- Endpoint concentration. Every complement has the form r*q with
d ≤ log_N r ≤ edge. Count the primes q up to X/r, not up to N/r. -/
open A90N09 (edge)
open C86N05 (strip rem W)
open A86N05 (kernel primitive)
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
open private Article169.Wide94.decreasing Article169.Wide94.tangent from Wide94
open private Article169.A93N12.prime_count from A93N12
variable {X : ℕ}

def column (N X r : ℕ) := (range (N+1)).filter fun q ↦ q.Prime ∧ r*q ≤ X

theorem represent (hn : threshold ≤ N) (hm : m ∈ part N 3) (hx : N-m ≤ X) :
    m ∈ (strip N (1/6) edge).biUnion (fun r ↦ (column N X r).image (fun q ↦ N-r*q)) := by
  obtain ⟨ha,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1
  obtain ⟨x,hmem,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  obtain ⟨r,q,pr,pq,_,hu,e,hb⟩ := Distinct94.ordered hn hmem
  have hx' : x ∈ region (Annulus94.support N) (Annulus94.support N) N := by
    rcases mem_union.mp hmem with h|h
    · exact Composite94.wide_sub hn (Distinct94.W_sub N h)
    exact Composite94.shell_sub hn (Distinct94.T_sub N h)
  obtain ⟨ha,hc⟩ := mem_product.mp (mem_filter.mp hx').1
  have hr : r ∈ Annulus94.support N := by
    have hv : r ∣ x.1*x.2 := e.symm ▸ dvd_mul_right r q
    rcases pr.dvd_mul.mp hv with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq pr (mem_filter.mp ha).2.1).mp h).symm ▸ ha
    exact ((Nat.prime_dvd_prime_iff_eq pr (mem_filter.mp hc).2.1).mp h).symm ▸ hc
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have hl := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hr).2.2
  have hh := log_le_log (Nat.cast_pos.mpr pr.pos) hb
  rw [log_rpow hN] at hl hh
  have hrN : r < N := (show r < r*q by simpa using Nat.mul_lt_mul_of_pos_left pq.one_lt pr.pos).trans_le hu
  have hqN := (Nat.le_mul_of_pos_left q pr.pos).trans hu
  unfold rem at hx ⊢
  rw [e,Nat.sub_sub_self hu] at hx
  rw [e]
  refine mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hrN,pr⟩,
    (le_div_iff₀ (logpos hn)).mpr ?_,(div_le_iff₀ (logpos hn)).mpr hh⟩,
    mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqN),pq,hx⟩,rfl⟩⟩
  exact hl.le

theorem column_bound (hn : threshold ≤ N) (hx : Sector.tiny N ≤ (X:ℝ))
    {r : ℕ} (hr : r ∈ strip N (1/6) edge) :
    ((column N X r).card:ℝ) * log N ≤ (1.000000000001 * (X:ℝ)) * (W N r * kernel (size N r)) := by
  have hl := logpos hn
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    have := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
    positivity
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (mem_filter.mp (mem_filter.mp hr).1).2.pos
  have ha := (div_le_iff₀ hl).mp (mem_filter.mp hr).2.2
  have hb := (D89N06.tiny_log_fine hn).trans (log_le_log ht hx)
  have hc : 0.5882359 * log N ≤ log ((X:ℝ)/r) := by
    rw [log_div (ht.trans_le hx).ne' hp.ne']
    unfold edge at ha
    linarith only [ha,hb,hl]
  have hd : 10^38 ≤ log ((X:ℝ)/r) := by linarith only [Grid80.tall hn,hc]
  have hv := Article169.A93N12.prime_count
    (by linarith only [hd,log_le_sub_one_of_pos (div_pos (ht.trans_le hx) hp)]) hd
    (column N X r) (by
      intro q hq
      obtain ⟨_,hq,h⟩ := mem_filter.mp hq
      refine ⟨hq,(le_div_iff₀ hp).mpr ?_⟩
      rw [mul_comm]
      exact_mod_cast h)
  have hf : log N - log r ≤ 1.0000000000001 * log ((X:ℝ)/r) := by
    rw [log_div (ht.trans_le hx).ne' hp.ne']
    unfold edge at ha
    linarith only [ha,hb,hl]
  have hg := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (column N X r).card)
  have hh : ((column N X r).card:ℝ) * (log N - log r) ≤
      1.000000000001 * ((X:ℝ)/r) := by
    linarith only [hv,hg,div_pos (ht.trans_le hx) hp]
  have h0 : 0 < log N - log r := by unfold edge at ha; linarith only [hl,ha]
  have hr0 : 0 < log r := log_pos (by exact_mod_cast (mem_filter.mp (mem_filter.mp hr).1).2.one_lt)
  refine le_trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ h0).mpr hh) hl.le) (le_of_eq ?_)
  unfold W kernel size
  rw [show 1 - log r / log N = (log N - log r)/log N by field_simp]
  field_simp

theorem integral (hn : threshold ≤ N) :
    (∑ r ∈ strip N (1/6) edge, W N r * kernel (size N r)) ≤ 1.252761 := by
  have ht := Article169.A94N20.fall hn (by norm_num : (0.087:ℝ) ≤ 1/6)
    (by norm_num [edge] : 1/6 ≤ edge) kernel primitive (by norm_num [edge,kernel])
    (fun u v hu huv hv ↦ by
      have hv' := hv.trans (by norm_num [edge] : edge ≤ 0.5)
      rw [mul_comm]
      exact ⟨Article169.Wide94.decreasing hu huv hv',(Article169.Wide94.tangent hu huv hv').1⟩)
  refine ht.trans ?_
  have he : primitive edge - primitive (1/6) = log (edge*(1-1/6)/((1-edge)*(1/6))) := by
    have he : 0 < edge := by norm_num [edge]
    have hf : 0 < 1-edge := by norm_num [edge]
    unfold primitive
    rw [log_div (show edge*(1-1/6) ≠ 0 by norm_num [edge]) (show (1-edge)*(1/6) ≠ 0 by norm_num [edge]),log_mul he.ne' (by norm_num),
       log_mul hf.ne' (by norm_num)]
    ring
  rw [he]
  let y := edge*(1-1/6)/((1-edge)*(1/6))
  have ha := Real.sum_range_sub_log_div_le (x:=(y-1)/(y+1)) (by norm_num [y,edge]) 15
  rw [show (1+(y-1)/(y+1))/(1-(y-1)/(y+1)) = y by norm_num [y,edge]] at ha
  norm_num [sum_range_succ,edge,y,Article169.A94N20.eps,kernel] at ha ⊢
  linarith only [(abs_le.mp ha).2]

theorem concentration (hn : threshold ≤ N) (hx : Sector.tiny N ≤ (X:ℝ))
    {T : Finset ℕ} (ht : T ⊆ part N 3) (h : ∀ m ∈ T, N-m ≤ X) :
    (T.card:ℝ) * log N ≤ 1.252762 * X := by
  have hs : T ⊆ (strip N (1/6) edge).biUnion (fun r ↦ (column N X r).image (fun q ↦ N-r*q)) :=
    fun m hm ↦ represent hn (ht hm) (h m hm)
  have hk : T.card ≤ ∑ r ∈ strip N (1/6) edge, (column N X r).card :=
    ((card_le_card hs).trans card_biUnion_le).trans (sum_le_sum fun _ _ ↦ card_image_le)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hk
  rw [Nat.cast_sum] at hu
  refine (mul_le_mul_of_nonneg_right hu (logpos hn).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun _ hr ↦ column_bound hn hx hr).trans ?_
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (integral hn) (Nat.cast_nonneg (α:=ℝ) X),
    Nat.cast_nonneg (α:=ℝ) X]

#print axioms concentration

/-- The same endpoint estimate without a restriction on X. -/
theorem endpoint (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ part N 3)
    (hm : m ∈ T) (hmin : ∀ r ∈ T, m ≤ r) :
    (T.card:ℝ) ≤ 1.252762 * (N:ℝ) * (1-size N m) + H N / 10^150 := by
  obtain ⟨h0,hl,_⟩ := A95N10.clean hn (ht hm)
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have hL := logpos hn
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt h0)
  have h := log_le_sub_one_of_pos (div_pos hp hN)
  rw [log_div hp.ne' hN.ne',le_sub_iff_add_le,le_div_iff₀ hN] at h
  have hh : ((N-m:ℕ):ℝ) / log N ≤ (N:ℝ) * (1-size N m) := by
    rw [Nat.cast_sub hl.le,size]
    field_simp
    linarith only [h]
  have hb : ∀ r ∈ T, N-r ≤ N-m := fun r hr ↦ Nat.sub_le_sub_left (hmin r hr) N
  by_cases hx : Sector.tiny N ≤ ((N-m:ℕ):ℝ)
  · have hv := (le_div_iff₀ hL).mpr (concentration hn hx ht hb)
    rw [mul_div_assoc] at hv
    have := P13.hpos (above hn)
    linarith only [hv,hh,this]
  have hs : T ⊆ Ico m N := fun r hr ↦ mem_Ico.mpr ⟨hmin r hr,(A95N10.clean hn (ht hr)).2.1⟩
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  have hk := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ((le_of_not_ge hx).trans (Sector.tiny_bound hn))
  linarith only [hk,hh,div_nonneg (Nat.cast_nonneg (α:=ℝ) (N-m)) hL.le]

theorem quadratic (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ part N 3) :
    (T.card:ℝ) * ((T.card:ℝ)+1 - 2 * (H N / 10^150)) ≤
      1.252762 * N * excess N T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp [excess]
    obtain ⟨m,hm,hmin⟩ := T.exists_min_image id hne
    have hc := endpoint hn ht hm hmin
    have hi := ih (T.erase m) (erase_ssubset hm) ((erase_subset m T).trans ht)
    rw [← card_erase_add_one hm,Nat.cast_add,Nat.cast_one] at hc ⊢
    unfold excess at hi ⊢
    rw [← add_sum_erase _ _ hm]
    linarith only [hi,hc]

#print axioms quadratic

/-- Positive row discrepancies were paid at unit weight. Recover the
difference between that and the true weight, keeping the negative part. -/
def extra (N : ℕ) :=
  ∑ s ∈ A95N10.S N, (1-u N s) * max 0 (discrepancy N s)

theorem extra_nn (hn : threshold ≤ N) : 0 ≤ extra N :=
  sum_nonneg fun _ hs ↦ mul_nonneg (sub_nonneg.mpr (info hn hs).2.2.2) (le_max_left _ _)

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (A95N10.S N) (A95N10.P N) N, term N x) + returned N + extra N ≤
      rate N * (∑ s ∈ A95N10.S N, u N s * count N s) + H N / 10^241 := by
  let T := (A95N10.S N).filter fun s ↦ 0 ≤ discrepancy N s
  have h : (∑ s ∈ A95N10.S N, u N s * discrepancy N s) + returned N + extra N =
      ∑ s ∈ T, discrepancy N s := by
    unfold T returned extra
    rw [← sum_add_distrib,← sum_add_distrib,sum_filter]
    refine sum_congr rfl fun s _ ↦ ?_
    split
    · rename_i hp
      rw [max_eq_left (neg_nonpos.mpr hp),max_eq_right hp]
      ring
    · rename_i hp
      rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge hp)),max_eq_left (le_of_not_ge hp)]
      ring
  have hh := h.trans_le (B95N20.transfer hn he (filter_subset _ _))
  unfold discrepancy at hh
  simp only [mul_sub,mul_left_comm (u N _) (rate N),sum_sub_distrib,← mul_sum] at hh
  rw [reindex]
  linarith only [hh]

theorem cost (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (A95N10.S N) (A95N10.P N) N, term N x) + saving N + extra N <
      5.469455512045672216557322221 * H N := by
  have hid : V * densitySave N + rate N * (V * ((N:ℝ) / log N)) = A94N20.coeff * V * H N := by
    unfold densitySave rate epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold saving room
  unfold A94N20.coeff A94N20.massCap A94N20.excCap V at hid
  unfold V
  linarith only [hid,weighted hn he,P13.hpos (above hn)]

theorem three (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + credit N + extra N <
      5.469455512045672216557322221 * H N := by
  have hs : used N ⊆ region (A95N10.S N) (A95N10.P N) N := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have hh : refund N + (∑ x ∈ used N, term N x) =
      ∑ x ∈ region (A95N10.S N) (A95N10.P N) N, term N x := sum_sdiff hs
  have h : ((part N 3).card:ℝ) + excess N (part N 3) ≤
      ∑ x ∈ used N, term N x := B95N20.subtotal hn (inside hn)
  unfold credit
  linarith only [h,hh,cost hn he]

#print axioms three

/-- A disjoint lower certificate for the unspent part of the invoice.
The counts of rejected complements are not added to the refund twice. -/
def base (N : ℕ) := refund N + saving N + extra N
def certificate (N : ℕ) := ((outside N).card:ℝ) + excess N (outside N) +
    rebate N + saving N + extra N

theorem base_lower (hn : threshold ≤ N) : certificate N ≤ base N := by
  unfold certificate base
  linarith only [refund_lower hn,rebate_le hn]

theorem base_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ base N :=
  add_nonneg (add_nonneg (A95N10.refund_nn hn) (B95N20.saving_nn hn he)) (extra_nn hn)

theorem credit_lower (hn : threshold ≤ N) :
    excess N (part N 3) + ((outside N).card:ℝ) + excess N (outside N) +
      ((bad3 N).card:ℝ) + 3 * (bad4 N).card + saving N ≤ credit N := by
  have hb := rebate_le hn
  unfold rebate at hb
  unfold credit
  linarith only [refund_lower hn,hb]

/-- Linearize the quadratic bound at (5.469 + 10^(-150)) H.
The floor term is of order H²/N instead of H²/(N log N). -/
def lift (N : ℕ) (z : ℝ) :=
  (29.914943 * (H N)^2 + 1.252762 * N * z) / (1.252762 * N + 10.938 * H N)
def gain (N : ℕ) := max (credit N + extra N) (lift N (base N))

theorem lift_mono (hn : threshold ≤ N) {z w : ℝ} (h : z ≤ w) : lift N z ≤ lift N w := by
  have := P13.hpos (above hn)
  unfold lift
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))) (by positivity)

theorem gain_credit (hn : threshold ≤ N) : credit N ≤ gain N :=
  (le_add_of_nonneg_right (extra_nn hn)).trans (le_max_left _ _)

theorem gain_floor (hn : threshold ≤ N) (he : Even N) :
    29.914943 * (H N)^2 / (1.252762 * N + 10.938 * H N) ≤ gain N := by
  have h := (lift_mono hn (base_nn hn he)).trans (le_max_right (credit N + extra N) _)
  simpa only [gain,lift,mul_zero,add_zero] using h

theorem gain_cert (hn : threshold ≤ N) : lift N (certificate N) ≤ gain N :=
  (lift_mono hn (base_lower hn)).trans (le_max_right _ _)

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + gain N < 5.469455512045672216557322221 * H N := by
  rw [gain,add_max,max_lt_iff]
  refine ⟨by rw [← add_assoc]; exact three hn he,?_⟩
  have hp := P13.hpos (above hn)
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have h := three hn he
  unfold credit at h
  have ht := mul_lt_mul_of_pos_left h (by positivity : 0 < 1.252762 * (N:ℝ))
  have hq := quadratic hn (Subset.refl (part N 3))
  have hs := sq_nonneg (((part N 3).card:ℝ) - (5.469 * H N + H N / 10^150))
  rw [lift,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  unfold base
  linarith only [ht,hq,hs,sq_nonneg (H N),Nat.cast_nonneg (α:=ℝ) (part N 3).card]

theorem numeric (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + 29.914943 * (H N)^2 / (1.252762 * N + 10.938 * H N) <
      5.469455512045672216557322221 * H N :=
  lt_of_le_of_lt (add_le_add le_rfl (gain_floor hn he)) (upper hn he)

/-- The replacement for Pair95.high, with the original 4, 5, 6 bounds. -/
theorem high (hn : threshold ≤ N) (he : Even N) :
    ((Square94.rest N).card:ℝ) - (part N 2).card + gain N <
      6.074962120756955346557322222 * H N := by
  linarith only [Pair95.split hn,upper hn he,B95N04.four hn he,B95N05.five hn he,
    High95.six hn he,P13.hpos (above hn)]

def bonus (N : ℕ) := gain N - credit N + 17778 / 10^27 * H N

theorem bonus_pos (hn : threshold ≤ N) : 0 < bonus N :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr (gain_credit hn))
    (mul_pos (by norm_num) (P13.hpos (above hn)))

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Pair95.limit N + bonus N - (part N 2).card) < (D b170 N:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h
  unfold Pair95.limit Pair95.retained bonus
  linarith only [h,high hn he,B95N11.count hn he]

theorem quadMargin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Pair95.quadLimit N + bonus N - (B95N17.actual N).card) < (D b170 N:ℝ) := by
  have h := margin hn he
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  unfold Pair95.quadLimit
  linarith only [h,B95N17.bad_tiny hn]

#print axioms credit_lower
#print axioms gain_cert
#print axioms upper
#print axioms numeric
#print axioms high
#print axioms bonus_pos
#print axioms margin
#print axioms quadMargin
end Article169.A96N10
