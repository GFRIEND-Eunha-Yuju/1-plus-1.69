import Route59.Net59

/-! Shift the price on every single-anchor complement. The correction for
long complements is signed. The charge above rank five is nonpositive. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Shift59
open Finset Filter Base59 Band59 BM19 Anchor57
variable {N p : ℕ}

def long (N : ℕ) := (Base59.single N).filter fun p => 3 ≤ (N-p).primeFactorsList.length
def shiftedNet (N : ℕ) (v : ℝ) := ∑ p ∈ long N, (boosted N p + v)
def retained (N : ℕ) := (Base59.single N).filter fun p => 0 < boosted N p + 0.2945
def expense (N j : ℕ) :=
  ∑ p ∈ retained N with (N-p).primeFactorsList.length = j, (boosted N p + 0.2945)

theorem card (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    1.92328131229 * H N < ((Base59.single N).card:ℝ) := by
  have hs : (V20.survivors N).filter (fun p => (start N p).card = 1) ⊆
      Base59.single N ∪ (V20.survivors N \ Base57.clean N) := by
    intro p hp
    obtain ⟨h,hk⟩ := mem_filter.mp hp
    by_cases hc : p ∈ Base57.clean N
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,hk⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hc⟩)
  have hu : (((V20.survivors N).filter fun p => (start N p).card = 1).card:ℝ) ≤
      ((Base59.single N).card:ℝ) + ((V20.survivors N \ Base57.clean N).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hb0 : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [hu,BN07.isolate N, BN09.exceptional_card hn,BN10.band0_lower hn he hb,
    BN07.block_upper hn he,hb0,Band55.small_error hn hb,P13.hpos (above hn)]

theorem identity (N : ℕ) (v : ℝ) :
    pureMass N + v * ((Base59.single N).card:ℝ) =
      Band59.take N + v * ((short N).card:ℝ) + shiftedNet N v := by
  have hcard : ((short N).card:ℝ) + ((long N).card:ℝ) = ((Base59.single N).card:ℝ) := by
    rw [← Nat.cast_add]
    unfold short long
    simp only [← not_lt]
    exact_mod_cast card_filter_add_card_filter_not (s := Base59.single N) (fun p => (N-p).primeFactorsList.length < 3)
  rw [signed_identity,shiftedNet,sum_add_distrib,sum_const,nsmul_eq_mul,← hcard]
  unfold net long
  ring

theorem adjustable (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {v : ℝ} (hv : 0 ≤ v) :
    (0.163334981589 + 1.92328131229 * v) * H N <
      (0.283 + v) * ((short N).card:ℝ) + shiftedNet N v := by
  linarith only [identity N v,Net59.lower hn he hb,(bounds hn).2,
    mul_le_mul_of_nonneg_left (card hn he hb).le hv]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.729741328058 * H N < 0.5775 * ((short N).card:ℝ) + shiftedNet N 0.2945 := by
  linarith only [adjustable hn he hb (v := 0.2945) (by norm_num),P13.hpos (above hn)]

theorem rank (hn : threshold ≤ N) (hp : p ∈ retained N) :
    2 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 5 := by
  obtain ⟨hs,hw⟩ := mem_filter.mp hp
  have hlo : 2 ≤ (N-p).primeFactorsList.length := by
    by_contra! h
    have hsh : p ∈ short N := mem_filter.mpr ⟨hs,by omega⟩
    have hpos := (Band59.price hn hsh).1
    have hh : p ∈ Base58.hot N :=
      mem_filter.mpr ⟨(mem_filter.mp hs).1,lt_of_lt_of_le (by norm_num) hpos⟩
    exact h.not_ge (BN18.properties hn hh).2.2.2.1
  refine ⟨hlo,?_⟩
  by_contra! h
  have hu : (6:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast h
  linarith only [hu,BP13.rank_bound hn hs,hw]

theorem many (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    1.2636213472 * H N < ((retained N).card:ℝ) := by
  have hu : pureMass N + 0.2945 * ((Base59.single N).card:ℝ) ≤
      0.5775 * ((retained N).card:ℝ) := by
    rw [pureMass,← mul_comm ((Base59.single N).card:ℝ),← nsmul_eq_mul,← sum_const,
      ← sum_add_distrib, ← mul_comm ((retained N).card:ℝ),← nsmul_eq_mul,← sum_const,
      retained,sum_filter]
    refine sum_le_sum fun p hp => ?_
    have h := BN14.upper hn (mem_inter.mp (mem_filter.mp hp).1).1
    split
    · linarith only [h]
    · exact le_of_not_gt ‹_›
  linarith only [hu,Net59.lower hn he hb,card hn he hb,P13.hpos (above hn)]

theorem truncation (hn : threshold ≤ N) :
    shiftedNet N 0.2945 ≤ expense N 3 + expense N 4 + expense N 5 := by
  unfold shiftedNet long expense
  rw [sum_filter,sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib,
    retained,sum_filter]
  refine sum_le_sum fun p hp => ?_
  by_cases hw : 0 < boosted N p + 0.2945
  · obtain ⟨hl,hu⟩ := rank hn (mem_filter.mpr ⟨hp,hw⟩)
    interval_cases h : (N-p).primeFactorsList.length <;> simp [hw]
  · rw [ite_eq_right hw]
    split
    · exact le_of_not_gt hw
    · exact le_rfl

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    1.92328131229 * H N < ((Base59.single N).card:ℝ) ∧
    1.2636213472 * H N < ((retained N).card:ℝ) ∧
    0.729741328058 * H N < 0.5775 * ((short N).card:ℝ) + shiftedNet N 0.2945 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨card hn he hb,many hn he hb,residual hn he hb⟩

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : shiftedNet N 0.2945 ≤ 0.72973934188 * H N) {b : ℝ} (hb' : index ≤ b) :
    (3439258:ℝ)/10^12 * H N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (lower_count hn hb'))
  linarith only [residual hn he hb,h,P13.hpos (above hn)]

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Prefix54.Uniform N ∧ shiftedNet N 0.2945 ≤ 0.72973934188 * H N) : Statement312 := by
  intro N he hn
  exact count hn he (h N he hn).1 (h N he hn).2 (by norm_num [index,b170])

end Article169.Shift59
