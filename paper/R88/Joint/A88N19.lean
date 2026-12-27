import Close87
import C86N03
import C86N08
import C86N19

/-! Charge the angular kernel only on live thin rows. Keep every
negative row of side multiplicity zero, and all kernel mass outside
the thin support. The polynomial is applied to the signed side rows
before the mixed and double receipts are subtracted. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A88N19
open Finset Real Sift Charge55 BQ16
open A81N07 (stage hits u)
open A85N11 (adjusted live returned)
open B86N11 (thin due refund)
open A80N07 (mark)
open A78N01 (broad)
open Base60 (b)
open Unified77 (free)
open private Article169.A81N07.small_price Article169.A81N07.rank_price
  Article169.A81N07.free_sub from A81N07
open private Article169.C86N08.receipt_lower from C86N08
open private Article169.BQ16.side_eq from Route60.Q16
variable {N p : ℕ}

def loss (N : ℕ) := ∑ p ∈ free N with b N p = 0, max (-adjusted N p) 0
def idle (N : ℕ) := ∑ p ∈ broad N \ thin N, mark N p
def price (k : ℕ) : ℝ :=
  0.149785*k - 0.12157*k.choose 2 + 0.093355*k.choose 3

private theorem table :
    ∀ k ∈ range 12, ∀ t ∈ range 12, k+t ≤ 11 → 1 ≤ k → 2 ≤ k+t →
    let need := 1215700*k.choose 2 + 373658*(k*t)
    let pay := 1497850*k + 933550*k.choose 3
    1780000 + need ≤ pay + 1277500*t ∨
    11780000 + need ≤ pay + 1050000*k + 2945000*t := by decide +kernel

private theorem shape (hp : p ∈ V20.survivors N) : b N p + u N p ≤ 11 := by
  rw [Article169.BQ16.side_eq hp,u]
  have := Clip76.cap hp
  omega

private theorem pnn {k : ℕ} (hk : k ≤ 11) : 0 ≤ price k := by
  interval_cases k <;> norm_num [price,Nat.choose]

private theorem heavy (hn : threshold ≤ N) (hf : p ∈ free N)
    (hb : 1 ≤ b N p) (hu : 2 ≤ b N p + u N p) :
    Exact78.raw N p + 0.0373658 * hits N p ≤ price (b N p) := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have ht := shape hs
  have hw := table (b N p) (mem_range.mpr (by omega)) (u N p)
    (mem_range.mpr (by omega)) ht hb hu
  unfold price hits
  rcases hw with h|h
  · have hv := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at hv
    linarith only [hv,Article169.A81N07.small_price hn hf]
  have hv := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at hv
  have eq := congrArg (Nat.cast (R:=ℝ)) (Article169.BQ16.side_eq hs)
  push_cast at eq
  linarith only [hv,eq,Article169.A81N07.rank_price hn hf,
    Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

private theorem raw_small (hn : threshold ≤ N) (hf : p ∈ free N)
    (hb : b N p ≤ 1) (ht : hits N p = 0) : adjusted N p = Exact78.raw N p := by
  have hs := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  rw [A85N11.adjusted_eq hf hn,ht,Nat.choose_eq_zero_of_lt (by omega : b N p < 2),
    Nat.choose_eq_zero_of_lt (by omega : countAt N p 2 < 3)]
  simp

def weighted (N p : ℕ) : ℝ := price (b N p) + 0.0061335 * countAt N p 1

private theorem supplement (N p : ℕ) : price (b N p) ≤ weighted N p :=
  le_add_of_nonneg_right (by positivity)

private theorem side_angular (hn : threshold ≤ N) (hp : p ∈ thin N) :
    adjusted N p + A80N07.gain N p ≤ mark N p + weighted N p := by
  have hf := (mem_filter.mp (mem_filter.mp hp).1).1
  have hb := (mem_filter.mp hp).2
  have h := A80N07.angular hn hf (by omega)
  have hx := Exact78.side_cap N p
  unfold Exact78.side Unified77.side at hx
  rw [(C86N11.row hn hp).2.2.2.1,weighted,price,
    Nat.choose_eq_zero_of_lt (by omega : b N p < 2),
    Nat.choose_eq_zero_of_lt (by omega : b N p < 3),
    Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1]
  push_cast
  linarith only [h,hx]

theorem row (hn : threshold ≤ N) (hf : p ∈ free N) :
    Exact78.raw N p + 0.0373658 * hits N p +
      (if b N p = 0 then max (-adjusted N p) 0 else 0) +
      (if p ∈ thin N then A80N07.gain N p else 0) ≤
      (if p ∈ thin N then mark N p else 0) + weighted N p := by
  by_cases h : p ∈ thin N
  · have hm := (mem_filter.mp h).2
    have ha := (mem_filter.mp (mem_filter.mp h).1).2
    have hz : hits N p = 0 := by
      rcases (show b N p = 0 ∨ u N p = 0 by omega) with k|k <;> simp [hits,k]
    rw [← raw_small hn hf (by omega) hz,hz,ite_eq_left h,ite_eq_left h,
      max_eq_right (neg_nonpos.mpr ha.le),ite_self]
    simpa using side_angular hn h
  rw [ite_eq_right h,ite_eq_right h,zero_add,add_zero]
  by_cases hz : b N p = 0
  · have hh : hits N p = 0 := by simp [hits,hz]
    have hr : adjusted N p ≤ 0 := by
      by_contra! ha
      have hu := Article169.A81N07.small_price hn hf
      rw [← raw_small hn hf (by omega) hh] at hu
      have ht : u N p ≤ 1 := by
        by_contra! ht
        have hv : (2:ℝ) ≤ u N p := by exact_mod_cast (show 2 ≤ u N p by omega)
        linarith only [ha,hv,hu]
      exact h (mem_filter.mpr ⟨mem_filter.mpr ⟨hf,ha⟩,by omega⟩)
    rw [← raw_small hn hf (by omega) hh,hh,ite_eq_left hz,max_eq_left (neg_nonneg.mpr hr)]
    refine le_trans ?_ (supplement N p)
    simp [price,hz]
  rw [ite_eq_right hz,add_zero]
  by_cases hu : 2 ≤ b N p + u N p
  · exact (heavy hn hf (by omega) hu).trans (supplement N p)
  have hh : hits N p = 0 := by simp [hits,show u N p = 0 by omega]
  have hr : adjusted N p ≤ 0 :=
    le_of_not_gt fun ha => h (mem_filter.mpr ⟨mem_filter.mpr ⟨hf,ha⟩,by omega⟩)
  rw [← raw_small hn hf (by omega) hh,hh,mul_zero,add_zero]
  exact hr.trans ((pnn (by omega)).trans (supplement N p))

private theorem sub (hn : threshold ≤ N) : free N ⊆ stage N :=
  fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1

def leftover (N : ℕ) := ∑ p ∈ stage N \ free N, weighted N p

theorem signed (hn : threshold ≤ N) :
    Exact78.signed N + 0.0373658 * (∑ p ∈ free N, hits N p) +
      loss N + C86N11.discount N + idle N + leftover N ≤
      (∑ p ∈ broad N, mark N p) + (∑ p ∈ stage N, weighted N p) := by
  have hs : thin N ⊆ free N := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hb : thin N ⊆ broad N := fun _ hp => (C86N11.row hn hp).2.1
  have h : (free N).filter (fun p => p ∈ thin N) = thin N :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr hs)
  have ht := sum_le_sum (s:=free N) fun _ hp => row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,h] at ht
  unfold Exact78.signed loss C86N11.discount idle leftover
  rw [sum_sdiff_eq_sub hb,sum_sdiff_eq_sub (sub hn)]
  linarith only [ht]

open private Article169.C86N08.band1 Article169.C86N08.factor Article169.C86N08.rho
  Article169.C86N08.err Article169.C86N08.discrepancy from C86N08
open private Article169.A78N02.scale from A78N02
open private Article169.C86N03.eq_left from C86N03
open private Article169.A81N07.stage_eq Article169.A81N07.rad from A81N07
local notation "rad" => Article169.A81N07.rad
local notation "factor" => Article169.C86N08.factor
local notation "err" => Article169.C86N08.err

theorem first_band (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, (countAt N p 1:ℝ)) ≤ 1.443805 * H N := by
  have hsub : J12a.band N 1 ⊆ A81N07.left N := by
    rw [← Article169.C86N03.eq_left hn]
    exact subset_union_left
  have hcost : (∑ q ∈ J12a.band N 1, err N q) ≤ 0.00018611 * H N :=
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
      (Article169.C86N08.discrepancy hn he)
  have hs : (∑ p ∈ stage N, (countAt N p 1:ℝ)) =
      ∑ q ∈ J12a.band N 1, V04.restricted N 0.105 (fun _ => 1) q := by
    have h (m : ℕ) : V04.restricted N 0.105 (fun _ => 1) m =
        ∑ p ∈ stage N, if m ∣ N-p then (1:ℝ) else 0 := by
      rw [← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
      refine sum_congr rfl fun p _ => ?_
      unfold indicator V04.mark
      split_ifs <;> ring
    simp only [h]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_boole]
    rfl
  rw [hs]
  have ht : ∀ q ∈ J12a.band N 1, V04.restricted N 0.105 (fun _ => 1) q ≤
      T09.X N * Q11.density (small N 0.105) * factor N q + err N q := by
    intro q hq
    have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2
    have hi' := sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
       Ideal53.price true N q 0.105 (rad N q) (T09.X N)))
    refine (hi.trans hi').trans (add_le_add ?_ le_rfl)
    unfold Ideal53.price Article169.C86N08.factor
    rw [← Article169.C86N08.rho hn (hsub hq)]
    exact le_of_eq (by ring)
  have h := sum_le_sum ht
  rw [sum_add_distrib,← mul_sum] at h
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le
  have hm := mul_le_mul_of_nonneg_left (Article169.C86N08.band1 hn) hx
  linarith only [h,hm,hcost,Article169.A78N02.scale hn he,P13.hpos (above hn)]

theorem integral (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, weighted N p) ≤
      (0.149785*2.7829312 - 0.12157*0.184517233 + 0.093355*0.072005 + 0.0061335*1.443805)*H N := by
  have hc : (∑ p ∈ stage N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (show stage N ⊆ V20.survivors N from filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  have h1 := C86N08.singles_upper hn he
  have h2 := C86N08.stage_lower hn he
  unfold C86N08.singles at h1
  unfold C86N08.stagePairs at h2
  simp only [weighted,price,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [h1,h2,hc,C86N03.cube_upper hn he,first_band hn he]

theorem exact_cost (hn : threshold ≤ N) :
    due N - refund N + 0.178 * A86N11.countPairs N +
      (∑ p ∈ stage N, B86N11.receipt N p) + 0.0115 * Fine66.cube N 2 +
      0.356 * A78N17.plus00 N =
    Exact78.signed N + 0.03875 * (∑ p ∈ free N, hits N p) := by
  have hs : (∑ p ∈ V20.survivors N, A85N11.pair N p) + Balance78.spent N =
      0.1559 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
    rw [A86N11.pair_count,Fine66.cube,Balance78.spent,← sum_add_distrib,mul_sum,mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ hp => A85N11.paid_pair hp
  have hh := C86N08.refund_exact hn
  unfold Rank86.openCost at hh
  linarith only [hh,hs,A85N11.account hn,Balance78.separate hn]

def saved (N : ℕ) := loss N + idle N + leftover N +
  0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N

theorem saved_ge (N : ℕ) : loss N + idle N ≤ saved N := by
  have ho : 0 ≤ leftover N := by
    refine sum_nonneg fun p hp => le_trans (pnn ?_) (supplement N p)
    have := shape (mem_filter.mp (mem_sdiff.mp hp).1).1
    omega
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold saved
  linarith only [ho,hc,A78N17.plus_nonneg N]

theorem saved_nn (N : ℕ) : 0 ≤ saved N :=
  le_trans (add_nonneg (sum_nonneg fun _ _ => le_max_right _ _)
    (sum_nonneg fun p _ => A80N07.mark_nn N p)) (saved_ge N)

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + Close87.receipts N + saved N ≤ 1.246096393 * H N := by
  unfold Balance87.thinNet Close87.receipts saved
  linarith only [exact_cost hn,signed hn,integral hn he,C86N11.Marks.kernel_price hn he,
    Article169.C86N08.receipt_lower hn,C86N08.pairs_lower hn he,A86N11.incidence hn he,
    P13.hpos (above hn)]


open V04 (size)
open A80N07 (defect)
open private Article169.A81N07.side_cnt Article169.A81N07.cnt from A81N07
open private Article169.C86N01.enter from C86N01
open private Article169.A79N07.off_pay from A79N07
open private Article169.A80N07.zero from A80N07

theorem free_broad (hn : threshold ≤ N) : free N ⊆ broad N := by
  intro p hf
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1,fun r h => ?_⟩
  by_contra! hbad
  have he : Tables.level N r = 0 := (Q01.level_zero_iff N r).mpr
    (show size N r < 21/200 by linarith only [hbad])
  have hm : 0 ∈ V20.low N (N-p) := by
    rw [V20.low,List.mem_filter,Tables.marks,List.mem_insertionSort]
    exact ⟨List.mem_map.mpr ⟨r,List.mem_dedup.mpr ((Nat.mem_primeFactorsList
      (Nat.mem_primeFactors.mp h).2.2).mpr ⟨Nat.prime_of_mem_primeFactors h,
        Nat.dvd_of_mem_primeFactors h⟩),he⟩,by decide⟩
  have h0 : (V20.low N (N-p)).count 0 = 0 :=
    (BN01.band_card hs (by decide : 0 < 16)).symm.trans (mem_filter.mp hf).2
  exact (List.count_pos_iff.mpr hm).ne' h0

theorem rough (hn : threshold ≤ N) (hf : p ∈ free N) (hb : b N p = 0) :
    p ∈ A77N01.roughPool N := by
  have hc := Support77.clean hn hf
  have hs := (mem_inter.mp hc).1
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1,fun r hr => ?_⟩
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨pp,hpn,hnp,_⟩ := Exceptions.conditions (mem_inter.mp hc).2 (mem_filter.mp hs).2
  have cr : r.Coprime N := by
    refine pr.coprime_iff_not_dvd.mpr fun hdiv => ?_
    have hrp : r ∣ p := by
      have h := Nat.dvd_sub hdiv hd
      rwa [Nat.sub_sub_self hpn.le] at h
    exact hnp (((Nat.prime_dvd_prime_iff_eq pr pp).mp hrp) ▸ hdiv)
  have hl := (mem_filter.mp (free_broad hn hf)).2 r hr
  by_contra! hu
  have hcnt := (Article169.A81N07.side_cnt hn hs).trans hb
  exact (card_pos.mpr ⟨r,mem_filter.mpr ⟨Article169.C86N01.enter hn pr cr hl
    (show size N r < 0.1345 by linarith only [hu]),hd⟩⟩).ne' hcnt

/-- Both ends of the angular interval have a positive residual. -/
def tail (N p : ℕ) := ∑ q ∈ (N-p).primeFactors,
  max 0 (Base57.pay N q + 0.423 * size N q - 0.601/3)

theorem unmarked (hn : threshold ≤ N) (hf : p ∈ free N) (hb : b N p = 0) :
    Exact78.raw N p + defect N p + tail N p = mark N p := by
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have he := card_eq_zero.mp ((BQ01.card hv).symm.trans hb)
  obtain ⟨hc,hs⟩ := BG19.clean_sizes (Support77.clean hn hf)
  have single (q : ℕ) :
      (if A77N01.lo ≤ size N q then B76N01.ticket 0.423 (size N q) else 0) =
      0.601/3 - 0.423 * size N q - Base57.pay N q +
        max 0 (Base57.pay N q + 0.423 * size N q - 0.601/3) := by
    have ht : (if A77N01.lo ≤ size N q then B76N01.ticket 0.423 (size N q) else 0) =
        B76N01.ticket 0.423 (size N q) := by
      split
      · rfl
      next h => exact (Article169.A80N07.zero ((le_of_not_ge h).trans
        (by norm_num [A77N01.lo,A80N07.root]))).symm
    rw [ht,B76N01.ticket]
    change max 0 ((0.178+0.423)/3 - 0.423 * size N q - Base57.pay N q) = _
    rw [max_def,max_def]
    split_ifs <;> linarith
  rw [mark,B76N01.paid,A78N01.start,ite_eq_left (rough hn hf hb),
    Exact78.raw,Article169.A79N07.off_pay,he,sum_empty,Base57.score,Base57.cost,defect,tail]
  simp only [single,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,hc,hs]
  ring

def unmarkedRows (N : ℕ) := (free N).filter fun p => b N p = 0

def burden (N : ℕ) := ∑ p ∈ unmarkedRows N, (defect N p + tail N p)

def high (N : ℕ) := (thin N).filter fun p => 4 ≤ (N-p).primeFactorsList.length

private theorem size_lt (hn : threshold ≤ N) (hf : p ∈ free N) :
    size N (N-p) < 1 := by
  have hm := mem_filter.mp (mem_filter.mp (free_broad hn hf)).1
  have hpr := (mem_filter.mp hm.1).2
  have hlt := mem_range.mp (mem_filter.mp hm.1).1
  have hN := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  rw [size,div_lt_one (log_pos (by exact_mod_cast hm.2.1.trans hN))]
  exact log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hN)

theorem rank_discount (hn : threshold ≤ N) (hp : p ∈ high N) :
    b N p = 1 ∧ A80N07.gain N p = 0.07494 := by
  obtain ⟨ht,hk⟩ := mem_filter.mp hp
  have hs := (Cover78.geometry hn (C86N11.row hn ht).1).2.2.2.2.2.2.1
  have hb := (mem_filter.mp ht).2
  have h1 : b N p = 1 := by omega
  have hr : (4:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
  refine ⟨h1,?_⟩
  have hh : 0.07494 ≤ defect N p := by
    unfold defect
    linarith only [hr,size_lt hn (mem_filter.mp (mem_filter.mp ht).1).1]
  simp [A80N07.gain,h1,min_eq_left hh]


open private Article169.A80N07.tag Article169.A80N07.tag_nn
  Article169.A80N07.off_subset from A80N07
open Base57 (pay score cost)
open A79N07 (others)
local notation "tag" => Article169.A80N07.tag

/-- The positive weight excludes two complementary primes below
0.185. The total omitted angular charge is at most 0.01258. -/
theorem high_angular (hn : threshold ≤ N) (hp : p ∈ high N) :
    Exact78.raw N p + 0.18775 ≤ mark N p + weighted N p := by
  obtain ⟨ht,hk⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp (mem_filter.mp ht).1).1
  have hb := (rank_discount hn hp).1
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hsub := Article169.A80N07.off_subset hn hf
  have hg (q : ℕ) (_hq : q ∈ others N p) :
      0.601/3 - 0.423 * size N q ≤ pay N q + tag N p q +
        (if size N q < 0.185 then 0.01258 else 0) := by
    unfold Article169.A80N07.tag
    split
    · have hc : (0.178+0.423)/3 - 0.423*size N q - pay N q ≤
          B76N01.ticket 0.423 (size N q) := le_max_right _ _
      split <;> linarith only [hc]
    next h =>
      have hh : A78N01.start N p ≤ 0.185 := by
        unfold A78N01.start
        split <;> norm_num [A77N01.lo]
      rw [ite_eq_left (show size N q < 0.185 by linarith only [hh,h])]
      linarith only [hh,h,show 0.2945 - size N q ≤ pay N q from le_max_right _ _]
  have htag : (∑ q ∈ others N p, tag N p q) ≤ mark N p :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=(N-p).primeFactors) (t:=Base60.off N p))
      (fun _ _ _ => Article169.A80N07.tag_nn _ _ _)
  have he := sum_le_sum hg
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_add_distrib,
      ← sum_filter,sum_const,nsmul_eq_mul] at he
  obtain ⟨hc,hs⟩ := BG19.clean_sizes (Support77.clean hn hf)
  have hsz : (∑ q ∈ Base60.off N p, (0.2945 - size N q)) ≤ Exact78.side N p := by
    rw [Article169.A79N07.off_pay]
    exact sum_le_sum fun _ _ => le_max_right _ _
  have hcard : ((others N p).card:ℝ) = (N-p).primeFactorsList.length - (Base60.b N p:ℝ) := by
    rw [others,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),hc,BQ01.card hv]
  have hw : Exact78.raw N p = 0.178 - ∑ q ∈ others N p, pay N q := by
    rw [Exact78.raw,score,cost,Article169.A79N07.off_pay,others,sum_sdiff_eq_sub hsub]
    ring
  have low : (((others N p).filter fun q => size N q < 0.185).card:ℝ) ≤ 1 := by
    have hpay : (∑ _q ∈ (others N p).filter (fun q => size N q < 0.185), (0.1095:ℝ)) ≤
        ∑ q ∈ others N p, pay N q := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun q => size N q < 0.185) (others N p))
        (fun q _ _ => BG01.pay_nonneg N q))
      refine sum_le_sum fun q hq => ?_
      linarith only [(mem_filter.mp hq).2,
        show 0.2945 - size N q ≤ pay N q from le_max_right _ _]
    rw [sum_const,nsmul_eq_mul] at hpay
    have ha := (mem_filter.mp (mem_filter.mp ht).1).2
    rw [(C86N11.row hn ht).2.2.2.1] at ha
    have hl : ((others N p).filter fun q => size N q < 0.185).card < 2 := by
      by_contra! h
      have hh : (2:ℝ) ≤ ((others N p).filter fun q => size N q < 0.185).card := by exact_mod_cast h
      linarith only [hh,hpay,ha,hw]
    exact_mod_cast (Nat.le_of_lt_succ hl)
  have hsize : (∑ q ∈ others N p, size N q) =
      size N (N-p) - (∑ q ∈ Base60.off N p, size N q) := by
    rw [others,sum_sdiff_eq_sub hsub,hs]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← BQ01.card hv,Article169.BQ16.side_eq hv,
    Nat.cast_add,Exact78.side,Unified77.side] at hsz
  rw [hcard,Article169.BQ16.side_eq hv,Nat.cast_add,hsize] at he
  have hlen : (4:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
  have hx := Exact78.side_cap N p
  unfold Exact78.side Unified77.side at hx
  have hy := congrArg (Nat.cast (R:=ℝ)) ((Article169.BQ16.side_eq hv).symm.trans hb)
  push_cast at hy
  rw [weighted,price,hb]
  norm_num [Nat.choose]
  linarith only [he,hsz,hw,htag,hlen,hx,hy,low,size_lt hn hf,
    Nat.cast_nonneg (α:=ℝ) (countAt N p 1),Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

def paidAt (N p : ℕ) :=
  if b N p = 0 then defect N p + tail N p
  else if p ∈ high N then 0.18775 else if p ∈ thin N then A80N07.gain N p else mark N p

theorem full_row (hn : threshold ≤ N) (hf : p ∈ free N) :
    Exact78.raw N p + 0.0373658 * hits N p + paidAt N p ≤
      mark N p + weighted N p := by
  by_cases h : b N p = 0
  · have he := unmarked hn hf h
    refine le_trans ?_ (add_le_add le_rfl (supplement N p))
    simp only [paidAt,h,ite_true,price,hits,Nat.choose,Nat.cast_zero,zero_mul,mul_zero]
    linarith only [he]
  by_cases hk : p ∈ high N
  · have hb := (rank_discount hn hk).1
    have hu := (mem_filter.mp (mem_filter.mp hk).1).2
    simpa [paidAt,h,hk,hits,show u N p = 0 by omega] using high_angular hn hk
  have he := row hn hf
  by_cases ht : p ∈ thin N
  · simpa [paidAt,ht,h,hk] using he
  simp only [paidAt,ite_eq_right h,ite_eq_right hk,ite_eq_right ht] at he ⊢
  linarith only [he]

def total (N : ℕ) := (∑ p ∈ free N, paidAt N p) + (∑ p ∈ broad N \ free N, mark N p)

theorem all_signed (hn : threshold ≤ N) :
    Exact78.signed N + 0.0373658 * (∑ p ∈ free N, hits N p) + total N + leftover N ≤
      (∑ p ∈ broad N, mark N p) + (∑ p ∈ stage N, weighted N p) := by
  have ht := sum_le_sum (s:=free N) fun _ hp => full_row hn hp
  simp only [sum_add_distrib,← mul_sum] at ht
  unfold Exact78.signed total leftover
  rw [sum_sdiff_eq_sub (free_broad hn),sum_sdiff_eq_sub (sub hn)]
  linarith only [ht]

theorem full_price (hn : threshold ≤ N) (he : Even N) :
    due N - refund N + total N + leftover N +
      0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N ≤ 1.246096393 * H N := by
  linarith only [exact_cost hn,all_signed hn,integral hn he,C86N11.Marks.kernel_price hn he,
    Article169.C86N08.receipt_lower hn,C86N08.pairs_lower hn he,A86N11.incidence hn he,
    P13.hpos (above hn)]



def units (N : ℕ) :=
  ∑ p ∈ unmarkedRows N, (((N-p).primeFactorsList.length - 3:ℕ):ℝ)
def edge (N : ℕ) :=
  ∑ p ∈ unmarkedRows N, (0.423 * (1 - size N (N-p)) + tail N p)

theorem edge_nn (hn : threshold ≤ N) : 0 ≤ edge N :=
  sum_nonneg fun _ hp => add_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (size_lt hn (mem_filter.mp hp).1).le))
    (sum_nonneg fun _ _ => le_max_left _ _)

theorem burden_eq (hn : threshold ≤ N) :
    burden N = 0.601 / 3 * units N + edge N := by
  rw [burden,units,edge,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hf := (mem_filter.mp hp).1
  rw [Nat.cast_sub (Pricing.live_rank hn (mem_filter.mp hf).1).1,defect]
  push_cast
  ring

theorem discount_lower (hn : threshold ≤ N) :
    0.07494 * (high N).card ≤ C86N11.discount N := by
  have h : (∑ p ∈ high N, A80N07.gain N p) = 0.07494 * (high N).card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => (rank_discount hn hp).2
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg (show high N ⊆ thin N from filter_subset _ _)
    fun _ hp _ => A80N07.gain_nn hn (mem_filter.mp (mem_filter.mp hp).1).1

theorem inverse (hn : threshold ≤ N) :
    0.601 / 3 * units N + edge N + 0.18775 * (high N).card ≤ total N := by
  have hh : high N ⊆ free N := fun _ h =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have eq : (free N).filter (fun p => p ∈ high N) = high N :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr hh)
  rw [← burden_eq hn,total]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun p _ => A80N07.mark_nn N p)
  rw [burden,unmarkedRows,mul_comm (0.18775:ℝ),← nsmul_eq_mul,← sum_const,
    ← eq,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases hk : p ∈ high N
  · have hb := (rank_discount hn hk).1
    simp [paidAt,hk,hb]
  by_cases hb : b N p = 0
  · simp [paidAt,hk,hb]
  simp only [paidAt,ite_eq_right hk,ite_eq_right hb,add_zero]
  split
  · exact A80N07.gain_nn hn hp
  exact A80N07.mark_nn N p

def supportCost (N : ℕ) := 0.601 / 3 * units N + edge N + 0.18775 * (high N).card +
  leftover N + 0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N

theorem common_support (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + Balance87.credit N + supportCost N ≤ 1.246096393 * H N := by
  unfold Balance87.thinNet supportCost
  linarith only [full_price hn he,inverse hn]

theorem necessary (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Balance87.credit N + supportCost N < 0.883464033840275822 * H N := by
  have ht := Balance87.thin_bound hn he
  unfold Close86.gap at ht
  linarith only [ht,hd,common_support hn he]


/- An alternative account for the signed panel. Its outside pair
payment is already present in exact_cost, so the two bounds are
alternatives and their receipts must not be added. -/
open C86N02 (debit marks)
open private Article169.A81N07.mid_cnt from A81N07
open private Article169.C86N02.rate_nn from C86N02

private theorem debit_nn (hn : threshold ≤ N) (p : ℕ) : 0 ≤ debit N p :=
  sum_nonneg fun _ hq => Article169.C86N02.rate_nn hn (mem_filter.mp hq).1

private theorem eq_light (hn : threshold ≤ N) (hf : p ∈ free N) (hu : u N p = 0)
    (hb : b N p ≤ 1) : adjusted N p = C86N02.row N p := by
  have hd : (marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
  have hx := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  rw [raw_small hn hf hb (by simp [hits,hu]),C86N02.raw_split hn hf,C86N02.row,
    debit,card_eq_zero.mp hd,sum_empty,Nat.choose_eq_zero_of_lt (by omega : b N p < 2),
    Nat.choose_eq_zero_of_lt (by omega : countAt N p 2 < 3)]
  simp

theorem panel_support (hn : threshold ≤ N) :
    thin N \ C86N02.single N = (free N).filter fun p => 0 < C86N02.row N p := by
  ext p
  constructor
  · intro hp
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hb⟩ := mem_filter.mp ht
    obtain ⟨hf,ha⟩ := mem_filter.mp hl
    have hu : u N p = 0 := by
      by_contra hc
      exact hs (mem_filter.mpr ⟨ht,by omega,by omega⟩)
    exact mem_filter.mpr ⟨hf,(eq_light hn hf hu (by omega)) ▸ ha⟩
  intro hp
  obtain ⟨hf,hr⟩ := mem_filter.mp hp
  obtain ⟨hu,hb,_⟩ := (C86N02.row_pos_iff hn hf).mp hr
  rw [← eq_light hn hf hu hb] at hr
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hr⟩,by omega⟩,?_⟩
  intro hs
  have h := (mem_filter.mp hs).2.2
  omega

def dropped (N : ℕ) := ∑ p ∈ free N, max (-C86N02.row N p) 0

theorem panel_credit (hn : threshold ≤ N) :
    C86N02.credit N = C86N02.outside N + dropped N := by
  have ht : C86N02.rest N = (∑ p ∈ free N, C86N02.row N p) + dropped N := by
    rw [C86N02.rest,panel_support hn,sum_filter,dropped,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    split
    · rename_i h
      obtain ⟨hu,hb,_⟩ := (C86N02.row_pos_iff hn hp).mp h
      rw [eq_light hn hp hu hb,max_eq_right (neg_nonpos.mpr h.le),add_zero]
    next h => rw [max_eq_left (neg_nonneg.mpr (le_of_not_gt h)),add_neg_cancel]
  linarith only [ht,C86N02.net_identity hn]

def unattended (N : ℕ) := ∑ p ∈ unmarkedRows N \ thin N, debit N p
def repeated (N : ℕ) := ∑ p ∈ free N with b N p ≠ 0,
  max (0.178 * ((u N p:ℝ) + (b N p).choose 2 - 1)) 0

theorem negative_lower (hn : threshold ≤ N) :
    loss N + unattended N + repeated N ≤ dropped N := by
  have eq : unmarkedRows N \ thin N =
      (free N).filter fun p => b N p = 0 ∧ p ∉ thin N := by
    ext p
    simp only [unmarkedRows,mem_sdiff,mem_filter,and_assoc]
  rw [loss,unattended,eq,repeated,dropped,sum_filter,sum_filter,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases hb : b N p = 0
  · have he : adjusted N p = C86N02.row N p + debit N p := by
      have hx := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hp)).1
      rw [raw_small hn hp (by omega) (by simp [hits,hb]),C86N02.raw_split hn hp,C86N02.row,
        Nat.choose_eq_zero_of_lt (by omega : b N p < 2),
        Nat.choose_eq_zero_of_lt (by omega : countAt N p 2 < 3)]
      simp
    by_cases ht : p ∈ thin N
    · simp only [hb,ht,ite_true,not_true_eq_false,ne_eq,and_false,ite_false,add_zero]
      exact max_le_max (by linarith only [he,debit_nn hn p]) le_rfl
    have ha : adjusted N p ≤ 0 := by
      by_contra! ha
      have hu := Article169.A81N07.small_price hn hp
      rw [← raw_small hn hp (by omega) (by simp [hits,hb])] at hu
      have h1 : u N p ≤ 1 := by
        by_contra! h
        have h2 : (2:ℝ) ≤ u N p := by exact_mod_cast (show 2 ≤ u N p by omega)
        linarith only [ha,hu,h2]
      exact ht (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,ha⟩,by omega⟩)
    simp only [hb,ht,ite_true,not_false_eq_true,not_true_eq_false,ne_eq,and_self,
      ite_false,add_zero,max_eq_left (neg_nonneg.mpr ha)]
    exact le_max_of_le_left (by linarith only [he])
  simp only [ite_eq_right hb,ite_eq_right (fun h => hb h.1 : ¬(b N p = 0 ∧ p ∉ thin N)),
    ite_eq_left hb,zero_add]
  refine max_le_max ?_ le_rfl
  have hl : 0 ≤ C86N02.latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  unfold C86N02.row
  linarith only [hl,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]

def exterior (N : ℕ) :=
  (∑ p ∈ stage N \ free N, debit N p) + 0.356 * A78N17.plus00 N

theorem outside_floor (hn : threshold ≤ N) (he : Even N) :
    0.00005052512786 * H N + 0.00006244271969 * (H N / log N) + exterior N <
      C86N02.outside N := by
  have h : 0.178 * C86N19.pairs N ≤
      ∑ p ∈ V20.survivors N \ free N, (Balance78.fee N p + A85N11.pair N p +
        0.0221 * (b N p).choose 2) := by
    rw [C86N19.pairs,C86N19.outside,mul_sum]
    refine sum_le_sum fun p hp => ?_
    linarith only [A85N11.paid_pair (mem_sdiff.mp hp).1,
      Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  unfold exterior C86N02.outside
  linarith only [h,C86N19.positive hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem panel_bound (hn : threshold ≤ N) (he : Even N) :
    0.220870284996184178 * H N + 0.00006244271969 * (H N / log N) + exterior N +
      loss N + unattended N + repeated N + Balance87.credit N <
    Cut87.bill N (Panel87.remaining N) + 0.178 * Close86.gap N := by
  have hp := Panel87.bound hn he
  rw [Panel87.credit,panel_credit hn] at hp
  linarith only [hp,outside_floor hn he,negative_lower hn]

#print axioms row
#print axioms signed
#print axioms first_band
#print axioms integral
#print axioms exact_cost
#print axioms saved_ge
#print axioms saved_nn
#print axioms absolute
#print axioms free_broad
#print axioms rough
#print axioms unmarked
#print axioms rank_discount
#print axioms high_angular
#print axioms full_row
#print axioms all_signed
#print axioms full_price
#print axioms edge_nn
#print axioms burden_eq
#print axioms discount_lower
#print axioms inverse
#print axioms common_support
#print axioms necessary
#print axioms panel_support
#print axioms panel_credit
#print axioms negative_lower
#print axioms outside_floor
#print axioms panel_bound
end Article169.A88N19
