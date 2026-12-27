import Positive76
import A76N01
import Route57.G11

/-! Weighted triples in the positive-score count. The cutoff is on the
smallest prime factor. Marks above it in rows below the cutoff still
contribute to the very same progression estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.B76N01
open Real Finset Filter Sift Base57 Charge55
open BG11 (active)
open private Article169.BG11.shape Article169.BG11.pool_mem from Route57.G11
variable {N p q : ℕ} {a d k c : ℚ} {n i : ℕ}

private def edge (a d : ℚ) (i : ℕ) := a + d*i
private def rate (a d k : ℚ) (i : ℕ) :=
  max 0 (min ((0.178+k)/3 - k*edge a d i)
    ((0.178+k)/3 - 0.2945 + (1-k)*edge a d i + max 0 (1-k)*d))
private def bill (a d k : ℚ) (i : ℕ) :=
  rate a d k i * (4.002/(0.4998-edge a d (i+1)) * (d/edge a d i + 1/10^12))
private def valid (a d k : ℚ) (n : ℕ) (c : ℚ) : Prop :=
  (∑ i ∈ range n, bill a d k i) ≤ c ∧ ∀ i ∈ range n, rate a d k i ≤ 0.12

set_option maxHeartbeats 150000000 in
private theorem fullCert : valid 0.151 0.00052 0.461 600 0.899301 := by
  unfold valid
  decide +kernel
set_option maxHeartbeats 150000000 in
private theorem highCert : valid 0.28 0.000406 1.233 250 0.43667 := by
  unfold valid
  decide +kernel

def ticket (k x : ℝ) := max 0 ((0.178+k)/3 - k*x - max 0 (y-x))
def paid (N p : ℕ) (a k : ℝ) := ∑ q ∈ (N-p).primeFactors,
  if a ≤ V04.size N q then ticket k (V04.size N q) else 0
def cluster (N : ℕ) (a : ℝ) := (trios N).filter fun p => a ≤ V04.size N (N-p).minFac
def upperCost (N : ℕ) (a : ℝ) := ∑ p ∈ cluster N a, max (score N p) 0
def rest (N : ℕ) (a k : ℝ) := ∑ p ∈ active N with V04.size N (N-p).minFac < a,
  max 0 (score N p - paid N p a k)

private theorem distribute (hp : p ∈ active N) {r : ℝ} (hr : 0 ≤ r) :
    score N p ≤ ∑ q ∈ (N-p).primeFactors, ticket r (V04.size N q) := by
  refine le_trans (b := ∑ q ∈ (N-p).primeFactors,
    ((0.178+r)/3 - r * V04.size N q - Base57.pay N q)) ?_
      (sum_le_sum fun _ _ => le_max_right _ _)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    (Article169.BG11.shape hp).1,Nat.cast_ofNat,← mul_sum]
  unfold score cost
  linarith only [mul_le_mul_of_nonneg_left (Article169.BG11.shape hp).2.le hr]

private theorem minimum (hn : threshold ≤ N) (hq : q ∈ (N-p).primeFactors) :
    V04.size N (N-p).minFac ≤ V04.size N q := by
  have h := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
    (Nat.dvd_of_mem_primeFactors hq)
  exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast Nat.minFac_pos _)
    (by exact_mod_cast h)) (log_nonneg (by exact_mod_cast (show 1 < N from above hn).le))

private theorem paid_nn (N p : ℕ) (t r : ℝ) : 0 ≤ paid N p t r := by
  refine sum_nonneg fun q _ => ?_
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem above_cut (hn : threshold ≤ N) (hp : p ∈ active N) {t r : ℝ} (hr : 0 ≤ r)
    (hl : t ≤ V04.size N (N-p).minFac) : score N p ≤ paid N p t r := by
  refine (distribute hp hr).trans_eq (sum_congr rfl fun q hq => ?_)
  exact (ite_eq_left (hl.trans (minimum hn hq))).symm

private theorem due_eq (N : ℕ) : due N = ∑ p ∈ active N, score N p := by
  rw [due,BG11.active,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

private theorem balance (hn : threshold ≤ N) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    due N ≤ (∑ p ∈ active N, paid N p t r) + rest N t r := by
  rw [due_eq,rest,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  · linarith only [le_max_right (0:ℝ) (score N p - paid N p t r)]
  · rename_i h
    rw [add_zero]
    exact above_cut hn hp hr (le_of_not_gt h)

theorem rest_only (N : ℕ) (t r : ℝ) : upperCost N t + rest N t r ≤ due N := by
  have eq : upperCost N t = ∑ p ∈ active N with ¬ V04.size N (N-p).minFac < t, score N p := by
    simp only [upperCost,cluster,BG11.active,filter_filter,sum_filter,not_lt]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : 0 < score N p
    · simp [h,max_eq_left h.le]
    · simp [h,max_eq_right (le_of_not_gt h)]
  rw [eq,due_eq,← sum_filter_add_sum_filter_not (active N) (fun p => V04.size N (N-p).minFac < t),
    add_comm]
  refine add_le_add (sum_le_sum fun p hp => ?_) le_rfl
  exact max_le (mem_filter.mp (mem_filter.mp hp).1).2.le (sub_le_self _ (paid_nn N p t r))

private theorem rate_nn (a d k : ℚ) (i : ℕ) : 0 ≤ (rate a d k i:ℝ) := by
  exact_mod_cast (show 0 ≤ rate a d k i from le_max_left _ _)

private theorem edge_step (a d : ℚ) (i : ℕ) :
    (edge a d (i+1):ℝ) = edge a d i + (d:ℝ) := by
  unfold edge
  push_cast
  ring

private theorem cover (hp : p ∈ active N) (hq : q ∈ (N-p).primeFactors)
    (hk : 0 ≤ (k:ℝ)) (hu : (0.178+(k:ℝ))/3 ≤ (k:ℝ)*edge a d n) :
    (if (a:ℝ) ≤ V04.size N q then ticket k (V04.size N q) else 0) ≤
      ∑ i ∈ range n, if q ∈ V04.band N (edge a d i) (edge a d (i+1))
        then (rate a d k i:ℝ) else 0 := by
  have hnon (i : ℕ) (_ : i ∈ range n) :
      0 ≤ if q ∈ V04.band N (edge a d i) (edge a d (i+1)) then (rate a d k i:ℝ) else 0 := by
    split
    · exact rate_nn _ _ _ _
    · exact le_rfl
  split
  case isFalse => exact sum_nonneg hnon
  rename_i hl
  by_cases ht : V04.size N q < edge a d n
  · have hq1 := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hpool := Article169.BG11.pool_mem hp
    have hq2 : q ∈ primes N := by
      have hm := mem_filter.mp hpool
      have hpr := (mem_filter.mp hm.1).2
      have hlt := mem_range.mp (mem_filter.mp hm.1).1
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),hq1⟩
    have key (j : ℕ) (hj : V04.size N q < edge a d j) :
        ∃ i ∈ range j, q ∈ V04.band N (edge a d i) (edge a d (i+1)) := by
      induction j with
      | zero => simp [edge] at hj; exact False.elim (hl.not_gt hj)
      | succ j ih =>
        rcases lt_or_ge (V04.size N q) (edge a d j:ℝ) with lt|ge
        · obtain ⟨i,hi,hb⟩ := ih lt
          exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hb⟩
        exact ⟨j,mem_range.mpr (Nat.lt_succ_self j),V04.mem_band.mpr
          ⟨hq2,F11.not_dvd_of_hit hpool hq1 hd,ge,hj⟩⟩
    obtain ⟨j,hj,hm⟩ := key n ht
    refine le_trans ?_ (single_le_sum hnon hj)
    rw [ite_eq_left hm]
    obtain ⟨_,_,hx,hz⟩ := V04.mem_band.mp hm
    rw [edge_step] at hz
    have he : (1-(k:ℝ)) * (V04.size N q - edge a d j) ≤ max 0 (1-(k:ℝ)) * d :=
      mul_le_mul (le_max_right _ _) (by linarith only [hz]) (sub_nonneg.mpr hx) (le_max_left _ _)
    unfold rate ticket
    push_cast
    apply max_le_max le_rfl
    exact le_min (by linarith only [mul_le_mul_of_nonneg_left hx hk,le_max_left (0:ℝ) (y-V04.size N q)])
      (by unfold y; linarith only [he,le_max_right (0:ℝ) (0.2945-V04.size N q)])
  · refine le_trans ?_ (sum_nonneg hnon)
    exact max_le le_rfl (by linarith only [le_max_left (0:ℝ) (y-V04.size N q),hu,mul_le_mul_of_nonneg_left (le_of_not_gt ht) hk])

private theorem sum_marks (N : ℕ) (a d k : ℚ) (i : ℕ) :
    (∑ p ∈ active N, ∑ q ∈ (N-p).primeFactors,
       if q ∈ V04.band N (edge a d i) (edge a d (i+1)) then (rate a d k i:ℝ) else 0) ≤
      (rate a d k i:ℝ) * BG11.mass N (edge a d i) (edge a d (i+1)) := by
  let s := V04.band N (edge a d i) (edge a d (i+1))
  rw [BG11.mass,sum_comm,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter,← sum_filter]
  have h : (N-p).primeFactors.filter (· ∈ s) ⊆ s.filter (· ∣ N-p) := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).2,Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1⟩
  rw [mul_sum]
  simp only [mul_one]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => rate_nn _ _ _ _

private theorem estimate (hn : threshold ≤ N) (he : Even N)
    (ha : 0.151 ≤ (a:ℝ)) (hd : 0 ≤ (d:ℝ)) (hb : (edge a d n:ℝ) ≤ 0.465)
    (hk : 0 ≤ (k:ℝ)) (hu : (0.178+(k:ℝ))/3 ≤ (k:ℝ)*edge a d n)
    (hc : valid a d k n c) :
    (∑ p ∈ active N, paid N p a k) ≤ c * H N + (n:ℝ)*0.48*totalErr N := by
  have hx := (Rat.cast_le (K:=ℝ)).mpr hc.1
  push_cast at hx
  have h := mul_le_mul_of_nonneg_right hx (P13.hpos (above hn)).le
  have e : (n:ℝ)*0.48*totalErr N = ∑ _i ∈ range n, 0.48 * totalErr N := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]
  refine le_trans ?_ ((sum_le_sum (s := range n) fun i _ => sum_marks N a d k i).trans ?_)
  · rw [sum_comm]
    refine sum_le_sum fun p hp => ?_
    rw [sum_comm]
    exact sum_le_sum fun _ hq => cover hp hq hk hu
  rw [e]
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  have hl : 0.151 ≤ (edge a d i:ℝ) := by
    unfold edge; push_cast
    exact ha.trans (le_add_of_nonneg_right (mul_nonneg hd (by positivity)))
  have hm : (edge a d i:ℝ) ≤ edge a d (i+1) := by rw [edge_step]; linarith only [hd]
  have hh : (edge a d (i+1):ℝ) ≤ 0.465 := by
    refine le_trans ?_ hb
    unfold edge; push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi' hd)
  refine (mul_le_mul_of_nonneg_left (BG11.band_bound hn he hl hm hh)
    (rate_nn a d k i)).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold bill
    push_cast
    rw [edge_step]
    ring
  · have ht : (rate a d k i:ℝ) ≤ 0.12 := by
      have h' := (Rat.cast_le (K:=ℝ)).mpr (hc.2 i hi)
      push_cast at h'
      exact h'
    linarith only [mul_le_mul_of_nonneg_right ht (Band55.total_nonneg N)]

private theorem cluster_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.151 ≤ (a:ℝ)) (hd : 0 ≤ (d:ℝ)) (hb : (edge a d n:ℝ) ≤ 0.465)
    (hk : 0 ≤ (k:ℝ)) (hu : (0.178+(k:ℝ))/3 ≤ (k:ℝ)*edge a d n)
    (hc : valid a d k n c) :
    due N ≤ c * H N + (n:ℝ)*0.48*totalErr N + rest N a k :=
  (balance hn _ hk).trans (add_le_add (estimate hn he ha hd hb hk hu hc) le_rfl)

/-- The least labels below 0.151 require no residual in this pricing. -/
theorem due_upper (hn : threshold ≤ N) (he : Even N) :
    due N ≤ 0.899301 * H N + 288 * totalErr N := by
  have h := estimate hn he (by norm_num) (by norm_num) (by norm_num [edge])
    (by norm_num) (by norm_num [edge]) fullCert
  rw [due_eq]
  refine le_trans ?_ (h.trans_eq (by push_cast; ring))
  refine sum_le_sum fun p hp => ?_
  push_cast
  refine (distribute hp (by norm_num : (0:ℝ) ≤ 0.461)).trans ?_
  refine sum_le_sum fun q _ => ?_
  split
  · exact le_rfl
  · rename_i hq
    unfold ticket y
    exact max_le le_rfl (by linarith only [hq,le_max_right (0:ℝ) (0.2945-V04.size N q)])

theorem high (hn : threshold ≤ N) (he : Even N) :
    due N ≤ 0.43667 * H N + 120 * totalErr N + rest N 0.28 1.233 := by
  have h := cluster_bound hn he (by norm_num) (by norm_num) (by norm_num [edge])
    (by norm_num) (by norm_num [edge]) highCert
  push_cast at h
  linarith only [h]

set_option maxHeartbeats 150000000 in
private theorem nearCert : valid 0.32 0.0001325 4.55 200 0.113387 := by
  unfold valid
  decide +kernel

theorem near (hn : threshold ≤ N) (he : Even N) :
    due N ≤ 0.113387 * H N + 96 * totalErr N + rest N 0.32 4.55 := by
  have h := cluster_bound hn he (by norm_num) (by norm_num) (by norm_num [edge])
    (by norm_num) (by norm_num [edge]) nearCert
  push_cast at h
  linarith only [h]

open private Article169.A76N01.major Article169.A76N01.window Article169.A76N01.wt
  Article169.A76N01.chargeAt Article169.A76N01.sieve Article169.A76N01.facts from A76N01

private theorem transfer (N : ℕ) :
    (∑ p ∈ active N, paid N p 0.2945 (178/107)) ≤
      (178/107) * Article169.A76N01.major N := by
  have hi : active N ⊆ V20.survivors N := fun _ hp =>
    F01.core_subset_survivors N (F01.live_subset_core N (mem_filter.mp (mem_filter.mp hp).1).1)
  let W := Article169.A76N01.window N
  have hw (q : ℕ) (hq : q ∈ W) : 0 ≤ Article169.A76N01.wt N q :=
    sub_nonneg.mpr (Article169.A76N01.facts hq).2.2.2.le
  have e : Article169.A76N01.major N =
      ∑ p ∈ V20.survivors N, ∑ q ∈ W with q ∣ N-p, Article169.A76N01.wt N q := by
    symm
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [e,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ =>
    mul_nonneg (by norm_num) (sum_nonneg fun _ h => hw _ (mem_filter.mp h).1)))
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum]
  let T := (N-p).primeFactors.filter (fun q => 0.2945 ≤ V04.size N q ∧ V04.size N q < 0.369)
  have sub : T ⊆ W.filter (fun q => q ∣ N-p) := by
    intro q hq
    obtain ⟨hq,hl,hu⟩ := mem_filter.mp hq
    have hq1 := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hpool := Article169.BG11.pool_mem hp
    have hq2 : q ∈ primes N := by
      have hm := mem_filter.mp hpool
      have hpr := (mem_filter.mp hm.1).2
      have hlt := mem_range.mp (mem_filter.mp hm.1).1
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),hq1⟩
    exact mem_filter.mpr ⟨V04.mem_band.mpr ⟨hq2,F11.not_dvd_of_hit hpool hq1 hd,hl,hu⟩,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ h _ =>
    mul_nonneg (by norm_num) (hw _ (mem_filter.mp h).1)))
  unfold T paid
  rw [sum_filter]
  refine sum_le_sum fun q hq => ?_
  unfold ticket y Article169.A76N01.wt
  by_cases h : 0.2945 ≤ V04.size N q
  · rw [ite_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    split
    · rename_i hu
      exact max_le (by linarith only [hu.2]) (by linarith)
    · rename_i hu
      have hh : 0.369 ≤ V04.size N q := le_of_not_gt fun h' => hu ⟨h,h'⟩
      exact max_le le_rfl (by linarith only [hh])
  · simp [h]

theorem plateau (hn : threshold ≤ N) (he : Even N) :
    due N ≤ 0.3228128078 * H N + 0.123935 * totalErr N + rest N 0.2945 (178/107) := by
  have hm : (∑ q ∈ Article169.A76N01.window N, Article169.A76N01.chargeAt N q) ≤ 0.015039923 :=
    A76N01.integral hn
  linarith only [balance hn 0.2945 (by norm_num : (0:ℝ) ≤ 178/107),transfer N,
    Article169.A76N01.sieve hn he,mul_le_mul_of_nonneg_right hm (P13.hpos (above hn)).le,
    P13.hpos (above hn),Band55.total_nonneg N]

theorem clusters (hn : threshold ≤ N) (he : Even N) :
    upperCost N 0.28 ≤ 0.43667 * H N + 120 * totalErr N ∧
    upperCost N 0.2945 ≤ 0.3228128078 * H N + 0.123935 * totalErr N ∧
    upperCost N 0.32 ≤ 0.113387 * H N + 96 * totalErr N := by
  refine ⟨?_,?_,?_⟩
  · linarith only [rest_only N 0.28 1.233,high hn he]
  · linarith only [rest_only N 0.2945 (178/107),plateau hn he]
  · linarith only [rest_only N 0.32 4.55,near hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    2.57280609998515232 * H N + 1.881 * (H N / log N) + R70A12.markedErr N -
      55.663 * totalErr N - Count75.chart N - (500/89) * due N < (D b170 N : ℝ) := by
  have ht := Clip76.lower hn he
  unfold Clip76.mass at ht
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.178)] at ht
  have h : (OffDiagonal.count N:ℝ) ≤ Count75.chart N + 2 * (H N / 10^150) := Side75A09.chart_paid hn
  have hd := (abs_le.mp (BE16.pair hn)).1
  have hc : ((Cut.dead N).card:ℝ) ≤ Count75.chart N + 0.00000000000000001 * H N := by
    have hp := P13.hpos (above hn)
    norm_num at h hd
    linarith only [h,hd,hp]
  linarith only [ht, BG09.candidate_cost hn,hc]

/-- The cutoff can be chosen separately for each N, with no distribution
hypothesis on the remaining rows. -/
def best (N : ℕ) := max (0.11960385279 * H N - 729.821 * totalErr N - (500/89) * rest N 0.28 1.233)
  (max (0.75925099998 * H N - 56.36 * totalErr N - (500/89) * rest N 0.2945 (178/107))
    (1.935800482 * H N - 594.99 * totalErr N - (500/89) * rest N 0.32 4.55))

theorem count_best (hn : threshold ≤ N) (he : Even N) :
    best N + 1.881 * (H N / log N) + R70A12.markedErr N - Count75.chart N < (D b170 N : ℝ) := by
  have hf : best N ≤ 2.57280609998515232 * H N - 55.663 * totalErr N - (500/89) * due N := by
    unfold best
    refine max_le ?_ (max_le ?_ ?_)
    · linarith only [high hn he,P13.hpos (above hn), Band55.total_nonneg N]
    · linarith only [plateau hn he,P13.hpos (above hn), Band55.total_nonneg N]
    · linarith only [near hn he,P13.hpos (above hn), Band55.total_nonneg N]
  linarith only [hf,count hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    due N < 0.899301001 * H N ∧
    upperCost N 0.2945 < 0.322812808 * H N ∧
    0.7592509999 * H N - (500/89) * rest N 0.2945 (178/107) - Count75.chart N < (D b170 N : ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  norm_num at hb
  refine ⟨?_,?_,?_⟩
  · linarith only [due_upper hn he,hb,hp]
  · linarith only [(clusters hn he).2.1,hb,hp]
  · linarith only [count hn he,plateau hn he,hp,hb,hm,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms due_upper
#print axioms clusters
#print axioms count_best
#print axioms eventual
end Article169.B76N01
