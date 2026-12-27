import Close77

/-! Charge all positive rows of rank at least five using two labelled
bands. The price for a pair is the rank-five ceiling. The triple term
makes the price reach the absolute ceiling for three or more labels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.Pair77
open Finset Sift BQ16 Base57 Charge55 Filter
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B76N04.no_anchor from B76N04
open private Article169.A76N18.pairCost Article169.A76N18.base_nn
  Article169.A76N18.diag_upper Article169.A76N18.cross_upper from A76N18
variable {N p : ℕ}

def units (x y : ℕ) :=
  555 * x.choose 2 + 405 * (x*y) + 255 * y.choose 2 +
    115 * x.choose 3 + 415 * (y*x.choose 2) + 715 * (x*y.choose 2) + 1015 * y.choose 3

theorem table : ∀ x ∈ range 12, ∀ y ∈ range 12,
    (3 ≤ x+y → 1780 ≤ units x y) ∧
    (x+y ≤ 2 → 1750*x + 1600*y ≤ 2945 + units x y) := by decide +kernel

def fee (N p : ℕ) : ℝ := (units (countAt N p 1) (countAt N p 2):ℝ) / 10000
def spent (N : ℕ) := ∑ p ∈ V20.survivors N, fee N p
def weight (N p : ℕ) := score N p + Unified77.side N p - fee N p
def rows (N : ℕ) := (Unified77.free N).filter fun p ↦ 0 < weight N p
def charge (N : ℕ) := ∑ p ∈ rows N, weight N p

theorem labels (hn : threshold ≤ N) (hp : p ∈ rows N) :
    Base60.b N p ≤ 2 ∧ (N-p).primeFactorsList.length ≤ 4 := by
  obtain ⟨hf,hw⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have h := Clip76.cap hs
  have ht := table (countAt N p 1) (mem_range.mpr (by omega))
    (countAt N p 2) (mem_range.mpr (by omega))
  obtain ⟨hu,hr⟩ := Support77.price hn hf
  rw [Article169.BQ16.side_eq hs,Nat.cast_add] at hr
  rw [Article169.BQ16.side_eq hs]
  unfold weight fee at hw
  have hb : countAt N p 1 + countAt N p 2 ≤ 2 := by
    by_contra! hbad
    have hbig : (1780:ℝ) ≤ units (countAt N p 1) (countAt N p 2) := by
      exact_mod_cast ht.1 (by omega)
    linarith only [hbig,hw,hu]
  refine ⟨hb,?_⟩
  by_contra! hk
  have hk' : (5:ℝ) ≤ (N-p).primeFactorsList.length := by
    exact_mod_cast (show 5 ≤ (N-p).primeFactorsList.length by omega)
  have hi : 1750*(countAt N p 1:ℝ) + 1600*(countAt N p 2:ℝ) ≤
      2945 + units (countAt N p 1) (countAt N p 2) := by exact_mod_cast ht.2 hb
  have hc : p ∈ Base57.clean N := Support77.clean hn hf
  have hs' := BG09.score_rank hc
  unfold Unified77.side at hw
  linarith only [hs',hw,hi,hk']

theorem subset (hn : threshold ≤ N) : rows N ⊆ Support77.left N := by
  intro p hp
  have hk := (labels hn hp).2
  obtain ⟨hf,hw⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hf,by omega,lt_of_le_of_lt (show 0 ≤ fee N p by
    unfold fee; positivity) (sub_pos.mp hw)⟩

theorem geometry (hn : threshold ≤ N) (hp : p ∈ rows N) :
    p ∈ primes N ∧ Squarefree (N-p) ∧ ¬ Two (N-p) ∧
    ((N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4) ∧
    (∀ r ∈ (N-p).primeFactors, 0.105 ≤ V04.size N r) ∧
    Base60.b N p ≤ 2 ∧ (N-p).primeFactorsList.length ≤ 3 + Base60.b N p ∧
    (∀ i, 3 ≤ i → i ≤ 7 → countAt N p i ≤ 1) ∧
    countAt N p 3 + countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 ≤ 1 := by
  obtain ⟨ha,hb,hc,hk,_,hd,he⟩ := Support77.geometry hn (subset hn hp)
  obtain ⟨hf,hg⟩ := labels hn hp
  have ha' := (mem_filter.mp hp).1
  have hs := (mem_inter.mp (Support77.clean hn ha')).1
  have hz := (mem_filter.mp ha').2
  have ht := B76N04.payment hn hs
  rw [Article169.B76N04.no_anchor hz,hz] at ht
  have hw := (mem_filter.mp hp).2
  unfold weight score Unified77.side at hw
  have hu : 0 ≤ fee N p := by unfold fee; positivity
  have hl : Clip76.tail N p < 0.178 := by push_cast at ht; linarith only [ht,hw,hu]
  unfold Clip76.tail at hl
  have hi : countAt N p 3 + countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 ≤ 1 := by
    by_contra! hh
    have hs' : (2:ℝ) ≤ (countAt N p 3:ℝ) + countAt N p 4 + countAt N p 5 +
        countAt N p 6 + countAt N p 7 := by
      exact_mod_cast (show 2 ≤ countAt N p 3 + countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 by omega)
    linarith only [hs',hl,Nat.cast_nonneg (α:=ℝ) (countAt N p 3),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 4),Nat.cast_nonneg (α:=ℝ) (countAt N p 5),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 6)]
  refine ⟨ha,hb,hc,by omega,hd,hf,he,?_,hi⟩
  intro i h3 h7
  interval_cases i <;> omega

theorem spent_eq (N : ℕ) :
    spent N = 0.0555 * diag N 1 + 0.0405 * cross N 1 2 + 0.0255 * diag N 2 +
      0.0115 * Fine66.cube N 1 + 0.0415 * Fine66.tri N 2 1 +
      0.0715 * Fine66.tri N 1 2 + 0.1015 * Fine66.cube N 2 := by
  simp only [spent,BQ16.diag,cross,Fine66.cube,Fine66.tri,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold fee units
  push_cast
  ring

local notation "pc" => Article169.A76N18.pairCost
theorem upper (hn : threshold ≤ N) (he : Even N) :
    spent N ≤ 0.024419457952541 * H N + 1.0425 * totalErr N := by
  have n : 12.902353 * (0.0555*pc 1 1 / 2 + 0.0405*pc 1 2 + 0.0255*pc 2 2 / 2) ≤
      (0.020287206663338227:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr n
  push_cast at hc
  have ht := BP12.pure hn he
  change Fine66.cube N 2 ≤ _ at ht
  rw [spent_eq]
  linarith only [Article169.A76N18.diag_upper hn he (by decide : 1 < 3),
    Article169.A76N18.cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    Article169.A76N18.diag_upper hn he (by decide : 2 < 3),
    mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),
    (show BE11.base N ≤ 12.902353 * H N from Integrated56.product hn he),
    R70A16.cube1 hn he,R70A16.tri12 hn he,R70A16.tri21 hn he,ht,P13.hpos (above hn)]

def rebate (N : ℕ) : ℝ :=
  (∑ p ∈ V20.survivors N \ Unified77.free N, fee N p) +
  ∑ p ∈ Unified77.free N, max (fee N p - max (score N p + Unified77.side N p) 0) 0

theorem rebate_nonneg (N : ℕ) : 0 ≤ rebate N :=
  add_nonneg (sum_nonneg fun _ _ ↦ by unfold fee; positivity)
    (sum_nonneg fun _ _ ↦ le_max_right _ _)

private theorem balance {x t : ℝ} (ht : 0 ≤ t) :
    max x 0 + max (t - max x 0) 0 = (if 0 < x-t then x-t else 0) + t := by
  by_cases h : 0 < x-t
  · rw [ite_eq_left h,max_eq_left (show 0 ≤ x by linarith),
      max_eq_right (show t-x ≤ 0 by linarith)]
    ring
  rw [ite_eq_right h,max_eq_left (show 0 ≤ t - max x 0 from
    sub_nonneg.mpr (max_le (by linarith) ht))]
  ring

theorem separate (hn : threshold ≤ N) :
    Unified77.expense N + rebate N = charge N + spent N := by
  have hsub : Unified77.free N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (Support77.clean hn hp)).1
  unfold Unified77.expense rebate charge rows spent
  rw [← sum_sdiff hsub, sum_filter]
  rw [add_left_comm,← sum_add_distrib,add_left_comm (∑ p ∈ Unified77.free N, _)
    (∑ p ∈ V20.survivors N \ Unified77.free N, fee N p),← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ ↦ balance (by unfold fee; positivity))

theorem weight_cap (hn : threshold ≤ N) (hp : p ∈ rows N) :
    weight N p + fee N p + Clip76.tail N p ≤ 0.178 := by
  have ha := (mem_filter.mp hp).1
  have ht := B76N04.payment hn (mem_inter.mp (Support77.clean hn ha)).1
  rw [Article169.B76N04.no_anchor (mem_filter.mp ha).2,(mem_filter.mp ha).2] at ht
  unfold weight score Unified77.side
  push_cast at ht
  linarith only [ht]

theorem charge_cap (hn : threshold ≤ N) :
    charge N + (∑ p ∈ rows N, fee N p) + (∑ p ∈ rows N, Clip76.tail N p) ≤
      0.178 * (rows N).card := by
  unfold charge
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine le_trans (sum_le_sum fun _ hp ↦ weight_cap hn hp) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

def rest (N : ℕ) : ℝ := A77N08.remaining N 0.222 -
  max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N

theorem strip (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ rest N + 0.543516751077458 * H N + 1.835 * totalErr N := by
  have hl := A77N03.reduce hn he
  have hf := A77N03.reduce_full hn he
  have h := A77N08.shared_middle hn he (show A77N08.Valid 0.222 by norm_num [A77N08.Valid])
  have hc := mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.1 (P13.hpos (above hn)).le
  unfold A77N08.jointFee at h
  unfold A77N03.error at hl hf
  unfold rest
  rcases max_choice (0:ℝ) (A77N03.Left.base N - 0.076584186333421 * H N) with hx|hx <;>
    rw [hx] <;> linarith only [hl,hf,h,hc,Band55.total_nonneg N]

def cost (N : ℕ) := rest N + (500/89) * (charge N - rebate N)

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.27554802560477876 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.185 * totalErr N - cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Surplus77.count hn he
  unfold Surplus77.cost at h
  unfold cost
  linarith only [h,strip hn he,separate hn,upper hn he,Band55.total_nonneg N,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.02210961691940945 * H N + 5.963748024437799 * (H N / Real.log N) -
      cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem disjoint (hn : threshold ≤ N) : Disjoint (Reduced77.target N) (rows N) :=
  (Reduced77.disjoint hn).mono_right (subset hn)

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
      0.02210617766140945 * H N + 5.963748024437799 * (H N / Real.log N) +
        A77N09.gain N < cost N := by
  filter_upwards [eventual] with N h he hd
  linarith only [h he,hd]

def bound (N : ℕ) : Prop :=
  cost N + (OffDiagonal.count N:ℝ) + 48.185 * totalErr N ≤
    5.27554458634677876 * H N + 5.963748024437799 * (H N / Real.log N)

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N →
    Close77.Remaining N ∨ bound N) : Statement312 := by
  intro N he hn
  rcases h N he hn with ha|ha
  · exact Close77.point hn he ha
  unfold bound at ha
  linarith only [count hn he,ha]

end Article169.Pair77
