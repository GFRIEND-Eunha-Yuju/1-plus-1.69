import Close90
import A90N01

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.B90N01
open Finset Real Charge55
open A90N09.Coupled (pairWave)
open Close86 (gap)
variable {N : ℕ}

def pool (N : ℕ) := A90N01.crossFee N + B89N15.retained N + A90N04.gain N +
  A88N14.unusedError N + A90N14.credit N

theorem budget (hn : threshold ≤ N) (he : Even N) :
    pool N < 0.50222322542390085341 * H N + 0.178 * gap N := by
  have hs := A90N04.split_peak hn he
  unfold Close87.net at hs
  unfold pool A90N14.credit
  linarith only [hs,B89N17.separate hn,A90N04.account hn,A90N04.marked_pairs hn he,
    A90N01.triangle hn he,A90N14.direct hn he]

def side (N : ℕ) := A90N01.crossFee N + B89N01.fullRank N + A88N19.exterior N +
  A90N04.gain N + A88N14.unusedError N + A90N14.credit N +
  0.178 * A88N14.saved N + 0.178 * A79N13.anchorErr N + 0.178 * (Band59.short N).card +
  0.089 * (∑ p ∈ A81N07.stage N \ Unified77.free N, (Base60.b N p:ℝ)) +
  0.990218174059049758 * (H N / log N)

theorem off (hn : threshold ≤ N) (he : Even N) :
    0.00601004745540286459 * H N + side N <
      0.178 * (OffDiagonal.count N:ℝ) + 0.178 * gap N := by
  have h := budget hn he
  unfold pool B89N15.retained at h
  have c := A88N14.credit hn
  unfold A88N14.reserve Balance87.productSlack at c
  unfold side
  linarith only [h,c,A90N01.rank_recovery hn]

def fees (N : ℕ) := side N + 0.178 * (A90N13.leftover N).card

theorem total (hn : threshold ≤ N) (he : Even N) :
    0.00601004745540286459 * H N + fees N <
      0.178 * (B b170 N:ℝ) + 0.178 * gap N := by
  have ht := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at ht
  unfold fees
  linarith only [off hn he,ht]

theorem cross (hn : threshold ≤ N) (he : Even N) :
    fees N < 0.120967249731096069438 * H N + 0.02225 * pairWave N 4 + 0.178 * gap N := by
  linarith only [total hn he,Ledger90.wave hn he]

theorem refund (hn : threshold ≤ N) (he : Even N) :
    fees N + 0.089 * A90N09.refund N A90N09.edge <
      0.501899141290592871522 * H N + 0.178 * gap N := by
  linarith only [total hn he,A90N09.bad_bound hn he]

theorem failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    max (0.388799613559136362648 * H N + 16/3 * A78N17.plus00 N)
      ((fees N - 0.120967249731096069438 * H N)/0.02225) < pairWave N 4 ∧
    0.299268289900387674 * H N ≤ Ledger90.cost N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨max_lt (by linarith only [Ledger90.anchor hn he,hd])
    (by rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 0.02225)]; linarith only [cross hn he,hg]),by linarith only [Ledger90.signed hn he,hd]⟩

#print axioms cross
#print axioms refund
#print axioms failure
end Article169.B90N01

namespace Article169.B90N01
open Finset Real
open A88N05 (region abovePrimes survivors)
open C86N05 (rem)
open A90N09 (edge rate rate_nn rate_le edge_log units)
open A90N09.Coupled (pairWave wave phase band wave_nn project)
open A90N09.Joint (payment weight z cutPrimes)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Close86 (gap)
variable {N k : ℕ}

/-- Retain the payment and signed wave jointly on the complement of the prime filter. -/
def noise (N k : ℕ) (S T : Finset ℕ) :=
  ∑ x ∈ region S T N \ survivors S T N, (payment N (weight N) x + wave N k (rem N x))

def rebate (N : ℕ) := noise N 4 (band N) (band N)

theorem rebate_nn (hn : threshold ≤ N) : 0 ≤ rebate N :=
  sum_nonneg fun _ hx ↦ wave_nn hn (mem_sdiff.mp hx).1

-- Adapt the prime part of A90N09.Coupled.weighted, keeping the omitted sum exactly.
theorem weighted_return (hn : threshold ≤ N) (hk : 2 ≤ k) (S T : Finset ℕ) :
    (k:ℝ) * (survivors S T N).card + noise N k S T ≤
      k * (((survivors S T N).filter fun x ↦ rem N x ≤ z N).card:ℝ) +
      (∑ x ∈ region S T N, payment N (weight N) x) +
      ∑ x ∈ region S T N, wave N k (rem N x) := by
  rw [add_assoc,← sum_add_distrib,← sum_sdiff
    (show survivors S T N ⊆ region S T N from filter_subset _ _),add_left_comm,
    add_comm ((k:ℝ) * (survivors S T N).card)]
  refine add_le_add le_rfl ?_
  rw [← sum_boole,mul_sum,← sum_add_distrib,mul_comm (k:ℝ) _,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx ↦ ?_
  split
  · rw [mul_one]
    exact le_add_of_nonneg_right (wave_nn hn (mem_filter.mp hx).1)
  · rename_i hz
    have hpr : (rem N x).Prime := (mem_filter.mp hx).2
    have h1 : siftInd (cutPrimes N) (rem N x) = 1 := by
      unfold siftInd
      refine ite_eq_left fun p hp hd ↦ hz ?_
      rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ p hp) hpr).mp hd]
      exact Nat.le_floor (S10.small_lt_z hn hp).le
    rw [mul_zero,zero_add,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz),
      wave,h1,phase,Nat.primeFactorsList_prime hpr,List.length_singleton,
      Nat.mod_eq_of_lt (show 1 < k from hk),ite_eq_left rfl]
    linarith only


theorem estimate (hn : threshold ≤ N) (he : Even N) (hk : 2 ≤ k) (hu : k ≤ 4) :
    2 * k * (B b170 N:ℝ) + noise N k (band N) (band N) ≤ 5.706844817370738608 * H N + pairWave N k := by
  let S := band N
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : A90N09.Joint.Flex.Compatible S S N :=
    fun _ h ↦ ⟨fun _ hm ↦ units hn ha hm h,fun _ ht ↦ units hn ha ht h⟩
  have ht := mul_le_mul_of_nonneg_left
    (C89N05.region_card hn ha (by norm_num [edge])) (rate_nn N)
  rw [show rate N * ((2 * log ((1-edge)/edge) + 90 / log N) * ((N:ℝ) / log N)) =
      8.000000000000000016 * (2 * log ((1-edge)/edge) + 90 / log N) * H N by
    unfold rate H; ring] at ht
  have hv : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  have hbridge := D89N06.bridge_finer hn (b:=b170) (a:=edge)
    (by norm_num [b170]) (by norm_num [b170,edge])
  have hku : (k:ℝ) ≤ 4 := by exact_mod_cast hu
  have hv' := mul_le_mul_of_nonneg_right hku hp.le
  unfold pairWave
  rw [project hn (fun x ↦ wave N k (rem N x))]
  linarith! only [mul_le_mul_of_nonneg_left hbridge (Nat.cast_nonneg (α:=ℝ) k),
    weighted_return hn hk S S, mul_le_mul_of_nonneg_left (A90N09.Joint.Flex.small_pairs S S hn hr hb)
      (Nat.cast_nonneg (α:=ℝ) k),hv',A90N09.Joint.Flex.switched S S hn he hb hr hc,
    mul_le_mul_of_nonneg_right (rate_le N) (Nat.cast_nonneg (α:=ℝ) (region S S N).card),
    ht,hp,mul_le_mul_of_nonneg_right hv hp.le,mul_le_mul_of_nonneg_right edge_log hp.le]



theorem paid (hn : threshold ≤ N) (he : Even N) :
    8 * (B b170 N:ℝ) + rebate N ≤ 5.706844817370738608 * H N + pairWave N 4 := by
  have h := estimate hn he (k:=4) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  unfold rebate
  linarith only [h]

theorem cross_paid (hn : threshold ≤ N) (he : Even N) :
    fees N + 0.02225 * rebate N <
      0.120967249731096069438 * H N + 0.02225 * pairWave N 4 + 0.178 * gap N := by
  linarith only [total hn he,paid hn he]

theorem signed_paid (hn : threshold ≤ N) (he : Even N) :
    0.299271729158387674 * H N + rebate N / 8 ≤ (D b170 N:ℝ) + Ledger90.cost N := by
  have h := Ledger90.balance hn he
  unfold C89N08.linearLoss at h
  unfold Ledger90.cost
  linarith only [h,paid hn he,A90N02.linear_lower hn he]

def lower (N : ℕ) := max (0.388799613559136362648 * H N + 16/3 * A78N17.plus00 N)
  ((fees N - 0.120967249731096069438 * H N)/0.02225)

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    lower N + rebate N < pairWave N 4 ∧
    0.299268289900387674 * H N + rebate N / 8 ≤ Ledger90.cost N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have h := Anchor90.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  rw [lower,← max_add_add_right,max_lt_iff]
  refine ⟨⟨by linarith only [h,paid hn he,hd],?_⟩,by linarith only [signed_paid hn he,hd]⟩
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by norm_num : (0:ℝ) < 0.02225)]
  linarith only [cross_paid hn he,hg]

#print axioms rebate_nn
#print axioms paid
#print axioms cross_paid
#print axioms signed_paid
#print axioms forced
end Article169.B90N01


namespace Article169.B90N01
open Finset Real
open A88N05 (region abovePrimes survivors)
open C86N05 (rem)
open A90N09 (edge rate rate_nn rate_le edge_log units)
open A90N09.Coupled (pairWave wave phase band wave_nn project)
open A90N09.Joint (payment weight z cutPrimes)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Close86 (gap)
variable {N : ℕ}

def positive (N : ℕ) := (region (band N) (band N) N \ survivors (band N) (band N) N).filter
  fun x ↦ siftInd (cutPrimes N) (rem N x) = 1 ∧ phase 4 (rem N x) = 3

def negative (N : ℕ) := (region (band N) (band N) N).filter
  fun x ↦ siftInd (cutPrimes N) (rem N x) = 1 ∧ phase 4 (rem N x) = -1

theorem aliases (hn : threshold ≤ N) : 4 * (positive N).card ≤ rebate N := by
  unfold positive rebate noise
  rw [← sum_boole,mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have h := (mem_sdiff.mp hx).1
  split
  · rename_i hq
    have hu : siftInd (cutPrimes N) (rem N x) ≤ payment N (weight N) x := A90N09.Joint.Flex.dominates (band N) (band N) hn h
    rw [hq.1] at hu
    rw [wave,hq.1,hq.2]
    linarith only [hu]
  rw [mul_zero]
  exact wave_nn hn h

theorem opposite (hn : threshold ≤ N) :
    pairWave N 4 + 4 * (negative N).card ≤
      3 * ∑ x ∈ region (band N) (band N) N, payment N (weight N) x := by
  unfold pairWave negative
  rw [project hn (fun x ↦ wave N 4 (rem N x)),← sum_boole,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have hu : siftInd (cutPrimes N) (rem N x) ≤ payment N (weight N) x := A90N09.Joint.Flex.dominates (band N) (band N) hn hx
  unfold wave
  split
  · rename_i hq
    rw [hq.1] at hu
    rw [hq.1,hq.2]
    linarith only [hu]
  rw [mul_zero,add_zero]
  have hs : 0 ≤ siftInd (cutPrimes N) (rem N x) := by unfold siftInd; split <;> norm_num
  have ht : phase 4 (rem N x) ≤ 3 := by unfold phase; split <;> norm_num
  linarith only [hu,mul_le_mul_of_nonneg_left ht hs]

theorem ceiling (hn : threshold ≤ N) (he : Even N) :
    pairWave N 4 + 4 * (negative N).card ≤ 17.120534452112215824 * H N := by
  let S := band N
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : A90N09.Joint.Flex.Compatible S S N :=
    fun _ h ↦ ⟨fun _ hm ↦ units hn ha hm h,fun _ ht ↦ units hn ha ht h⟩
  have ht := mul_le_mul_of_nonneg_left
    (C89N05.region_card hn ha (by norm_num [edge])) (rate_nn N)
  rw [show rate N * ((2 * log ((1-edge)/edge) + 90 / log N) * ((N:ℝ) / log N)) =
      8.000000000000000016 * (2 * log ((1-edge)/edge) + 90 / log N) * H N by
    unfold rate H; ring] at ht
  have hv : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  linarith! only [opposite hn,A90N09.Joint.Flex.switched S S hn he hb hr hc,
    mul_le_mul_of_nonneg_right (rate_le N) (Nat.cast_nonneg (α:=ℝ) (region S S N).card),
    ht,hp,mul_le_mul_of_nonneg_right hv hp.le,mul_le_mul_of_nonneg_right edge_log hp.le]

theorem interval (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    lower N + 4 * (positive N).card < pairWave N 4 ∧
      pairWave N 4 ≤ 17.120534452112215824 * H N - 4 * (negative N).card := by
  constructor
  · linarith only [(forced hn he hd).1,aliases hn]
  linarith only [ceiling hn he]

theorem exclusion (hn : threshold ≤ N) (he : Even N)
    (h : 17.120534452112215824 * H N ≤ lower N + rebate N + 4 * (negative N).card) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  linarith only [h,(forced hn he hd).1,ceiling hn he]

theorem cross_upper (hn : threshold ≤ N) (he : Even N) :
    fees N + 0.02225 * rebate N + 0.089 * (negative N).card <
      0.501899141290592871522 * H N + 0.178 * gap N := by
  linarith only [cross_paid hn he,ceiling hn he]

theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    fees N + 0.089 * ((positive N).card + (negative N).card : ℝ) <
      0.501899141290592871522 * H N + 0.178 * gap N := by
  linarith only [aliases hn,cross_upper hn he]

#print axioms cross_upper
#print axioms count_upper
#print axioms aliases
#print axioms ceiling
#print axioms interval
#print axioms exclusion
end Article169.B90N01
