import A97N11
import A97N12

/-! Compression and the cost of a proper subdivision. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A99N17
open Finset Real
open Annulus94 (small tall)
open A93N11 (strip mid outer shell)
open A94N19 (tight)
open A95N11 (net rate)
open A96N11 (supplement Block partitions)
open A97N11 (joint gain shellBest shellOffer shellCash)
open A97N12 (primary secondary clipped)
variable {N : ℕ} {P : Finset Block}

theorem primary_identity (N : ℕ) :
    primary N = (∑ x ∈ Extent94.box N, net N x) + A95N11.gain N := by
  have h := A97N12.primary_eq N
  unfold net
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  unfold Composite94.saved Composite94.wide at h
  linarith only [h]

theorem primary_nn (N : ℕ) : 0 ≤ primary N :=
  (A96N17.kept_nn N (small N) (tall N)).trans
    ((A97N12.score_ge N _ _).trans (le_max_left _ _))

theorem secondary_nn (N : ℕ) : 0 ≤ secondary N := by
  have h₁ := (A96N17.kept_nn N (strip N) (outer N)).trans (A97N12.score_ge N _ _)
  have h₂ := (A96N17.kept_nn N (mid N) (strip N)).trans (A97N12.score_ge N _ _)
  exact add_nonneg (add_nonneg h₁ h₂) (sub_nonneg.mpr (le_max_left _ _))

theorem clipped_nn (N : ℕ) : 0 ≤ clipped N :=
  add_nonneg (primary_nn N) (div_nonneg (secondary_nn N) (by norm_num))

theorem wide_identity (N : ℕ) :
    primary N + supplement N + A97N11.rebate N = joint N + H N / 10^98 := by
  rw [primary_identity,A97N11.rebate,A97N11.best,supplement]
  ring

theorem joint_nn (N : ℕ) : 0 ≤ joint N := by
  have h := A97N11.value_le (N:=N) (empty_subset _)
  simpa [A97N11.value,A97N11.overlap,A97N11.load] using h

theorem cash_nn (N : ℕ) : 0 ≤ shellCash N := le_max_left _ _

/-- Bound the fallback branch of the shell in the newer normalization. -/
theorem fallback (hn : threshold ≤ N) (he : Even N) :
    (rate * (CN N / log N) - A94N19.lowPrice N) * (shell N).card ≤
      0.0000000000000001157149279125 * H N := by
  have h₁ := A95N11.low_price hn he
  have h₂ : rate * (CN N / log N) - A94N19.lowPrice N ≤
      0.000000000000999999999 * (CN N / log N) := by
    unfold rate
    rw [mul_div_assoc] at h₁
    linarith only [h₁]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  refine (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (Shell93.volume hn).2 (by positivity)).trans ?_)
  rw [show 0.000000000000999999999 * (CN N / log N) *
      (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      0.000000000000999999999 * 0.00011571492796754957585811 * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem shell_account (hn : threshold ≤ N) (he : Even N) :
    secondary N + (shellBest N - B95N11.bonus N) ≤ shellCash N + 2 * A97N11.fee N := by
  have hs := A97N12.secondary_eq hn
  have h₁ : (∑ x ∈ shell N, net N x) + A96N11.score N (strip N,outer N) +
      A96N11.score N (mid N,strip N) - 2 * A97N11.fee N ≤ shellCash N :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : A94N19.best N - 2 * (H N / 10^241) ≤ shellCash N :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [shellBest,sub_eq_add_neg (max _ _),← max_add_add_right,add_max,max_le_iff]
  constructor
  · unfold net at h₁
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h₁
    unfold shellOffer A94N19.negativeSaved
    unfold tight at hs
    linarith only [h₁,hs]
  rw [A94N19.best_eq] at h₂
  unfold A97N11.fee
  linarith only [h₂,hs,fallback hn he,P13.hpos (above hn)]

def combined (N : ℕ) := clipped N + supplement N + gain N

theorem hard_floor (hn : threshold ≤ N) (he : Even N) :
    H N / 10^98 ≤ combined N := by
  unfold combined clipped gain
  linarith only [wide_identity N,joint_nn N,secondary_nn N,A97N11.shell_le hn he]

theorem compressed (hn : threshold ≤ N) (he : Even N) :
    combined N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + 1.16001e-98 * H N := by
  have h := A97N11.prime_lower hn he
  have s := shell_account hn he
  unfold A97N11.primePrice at h
  unfold A97N11.fee at s
  unfold combined clipped gain
  linarith only [wide_identity N,s,h,P13.hpos (above hn)]

#print axioms hard_floor
#print axioms compressed


theorem zero_bounds (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    clipped N + supplement N < 2.6101e-99 * H N ∧
    3.44 * (clipped N + supplement N) < gain N ∧
    gain N < 1.16001e-98 * H N := by
  have h := compressed hn he
  rw [hz,Nat.cast_zero] at h
  unfold combined at h
  have hx := Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card
  have hy := Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card
  have hg := A97N11.gain_floor hn he
  refine ⟨?_,?_,?_⟩ <;> linarith only [h,hx,hy,hg,P13.hpos (above hn),
    clipped_nn N,A96N11.supplement_nn N]

/-- Any proper partition that matches even the unrefined R95 bid already
requires many prime witnesses. This applies before optimizing the cuts. -/
theorem partition_price (hn : threshold ≤ N) (he : Even N)
    (hp : P ∈ partitions N) :
    primary N + (A96N11.value N P - A95N11.gain N) +
      (P.card:ℝ) * (H N / 10^98 - A97N11.fee N) <
      (D b170 N:ℝ) + 1.06e-98 * H N := by
  have h := A97N11.value_le (A97N11.old_sub hp)
  rw [A97N11.old_value hp] at h
  have hg := A97N11.prime_lower hn he
  unfold A97N11.primePrice at hg
  rw [primary_identity]
  linarith only [h,hg,cash_nn N,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

theorem proper (hn : threshold ≤ N) (he : Even N) (hp : P ∈ partitions N)
    (h₂ : 2 ≤ P.card) :
    primary N + (A96N11.value N P - A95N11.gain N) + 7.3999e-99 * H N <
      (D b170 N:ℝ) := by
  have hh := P13.hpos (above hn)
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h₂)
    (by unfold A97N11.fee; linarith only [hh] : 0 ≤ H N / 10^98 - A97N11.fee N)
  norm_num only [Nat.cast_ofNat] at h
  have hg := partition_price hn he hp
  unfold A97N11.fee at h hg
  linarith only [h,hg,hh]

theorem singleton_optimal (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0)
    (hp : P ∈ partitions N) (hv : A96N11.value N P = A96N11.best N) : P.card = 1 := by
  have h₁ : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hv
    simp only [A96N11.value,sum_empty,card_empty,Nat.cast_zero] at hv
    linarith only [hv,A96N11.floor hn he,P13.hpos (above hn)]
  have h₂ := card_pos.mpr h₁
  by_contra hne
  have h := proper hn he hp (by omega)
  rw [hv,hz,Nat.cast_zero] at h
  have hs := A96N11.supplement_nn N
  unfold supplement at hs
  linarith only [h,primary_nn N,hs,P13.hpos (above hn)]

#print axioms zero_bounds
#print axioms proper
#print axioms singleton_optimal


/- The local approximation costs H/10^241. Keep this loss separate
from the small-prime pairs instead of rounding up before both choices. -/
namespace Fine
open A88N05 (region survivors PrimeBand)
open Annulus94 (support pay price cost lower_approx upper_approx prime_cap)
open C86N05 (rem)
open Clip94 (choose kept fibers sum_score)
open A94N19 (live row back screened)
open A96N11 (cell adjusted offer bid)
open A97N11 (cuts award gross)
open A90N09.Joint (payment)
variable {S T : Finset ℕ} {b : Block}
def costOne (N : ℕ) := 4 * (H N / 10^100) + H N / 10^241
def costBoth (N : ℕ) := 2 * costOne N + H N / 10^241
theorem local_bound (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) (u : Bool) :
    price N u * (region S T N).card - cost N u (region S T N) ≤
      ((survivors S T N).card:ℝ) + costOne N := by
  have h : price N u * (region S T N).card ≤
      (∑ x ∈ region S T N, pay N u x) + H N / 10^241 := by
    cases u
    · simp only [price,Bool.false_eq_true,ite_false]
      linarith only [(abs_le.mp (lower_approx hn he hs ht hb)).1]
    · simp only [price,ite_true]
      linarith only [(abs_le.mp (upper_approx hn he hs ht hb)).1]
  unfold costOne
  linarith only [h,Annulus94.exact N S T u,prime_cap hn hs hb u,P13.hpos (above hn)]

theorem clipped (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) (u : Bool) :
    (∑ r ∈ S, max 0 (Clip94.score N T u r)) ≤
      (∑ r ∈ S, ((survivors {r} T N).card:ℝ)) + costOne N := by
  let A := S.filter fun r ↦ 0 ≤ Clip94.score N T u r
  have ha : A ⊆ S := filter_subset _ _
  have hc : ∑ r ∈ A, ((survivors {r} T N).card:ℝ) = ((survivors A T N).card:ℝ) := by
    simpa [survivors] using fibers N A T (fun x ↦ (rem N x).Prime) (fun _ ↦ 1)
  have h : ∑ r ∈ S, max 0 (Clip94.score N T u r) = ∑ r ∈ A, Clip94.score N T u r := by
    unfold A
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [h,sum_score]
  refine (local_bound hn he (ha.trans hs) ht hb u).trans (add_le_add ?_ le_rfl)
  rw [← hc]
  exact sum_le_sum_of_subset_of_nonneg ha fun _ _ _ ↦ Nat.cast_nonneg _

theorem rectangle (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) :
    kept N S T ≤ (survivors S T N).card + 2 * costOne N := by
  let p := fun r ↦ Clip94.score N T false r ≤ Clip94.score N T true r
  have hu := clipped hn he ((filter_subset p S).trans hs) ht hb true
  have hl := clipped hn he ((filter_subset (fun r ↦ ¬ p r) S).trans hs) ht hb false
  have h : kept N S T =
      (∑ r ∈ S.filter p, max 0 (Clip94.score N T true r)) +
      ∑ r ∈ S.filter (fun r ↦ ¬ p r), max 0 (Clip94.score N T false r) := by
    unfold kept
    rw [← sum_filter_add_sum_filter_not S p]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun r hr ↦ by rw [Clip94.choose,max_eq_right (show
        Clip94.score N T false r ≤ Clip94.score N T true r from (mem_filter.mp hr).2)]
    · exact sum_congr rfl fun r hr ↦ by rw [Clip94.choose,max_eq_left (le_of_not_ge (show
        ¬ Clip94.score N T false r ≤ Clip94.score N T true r from (mem_filter.mp hr).2))]
  have hc : ∑ r ∈ S, ((survivors {r} T N).card:ℝ) = ((survivors S T N).card:ℝ) := by
    simpa [survivors] using fibers N S T (fun x ↦ (rem N x).Prime) (fun _ ↦ 1)
  rw [← sum_filter_add_sum_filter_not S p] at hc
  rw [h]
  linarith only [hu,hl,hc]


theorem cash (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    kept N S T ≤ (∑ x ∈ region S T N, live N x) + 2 * costOne N := by
  refine (rectangle hn he hs ht hb).trans (add_le_add ?_ le_rfl)
  unfold live
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1,Or.inl (mem_filter.mp hx).2⟩))

theorem offer_bound (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + offer N S T ≤
      (∑ x ∈ region S T N, live N x) + costBoth N := by
  let p := fun r ↦ row N T (adjusted N) r ≤ choose N T r
  have hc := cash hn he ((filter_subset p S).trans hs) ht hb
  have hu := A96N11.transfer hn he ((filter_subset (fun r ↦ ¬ p r) S).trans hs) ht hb
  have eq : (∑ x ∈ region S T N, net N x) + offer N S T =
      kept N (S.filter p) T + ∑ x ∈ region (S.filter fun r ↦ ¬p r) T N, adjusted N x := by
    unfold offer kept
    rw [← A94N19.rows,← sum_add_distrib,← sum_filter_add_sum_filter_not S p,← A94N19.rows]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun r hr ↦ ?_
      rw [bid,max_eq_right (show row N T (adjusted N) r ≤ choose N T r from (mem_filter.mp hr).2)]
      ring
    refine sum_congr rfl fun r hr ↦ ?_
    rw [bid,max_eq_left (le_of_not_ge (show ¬ row N T (adjusted N) r ≤ choose N T r
      from (mem_filter.mp hr).2))]
    ring
  rw [eq,← A94N19.rows N S T (live N),← sum_filter_add_sum_filter_not S p,A94N19.rows,A94N19.rows]
  unfold costBoth
  linarith only [hc,hu]

theorem reversed (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (ha : PrimeBand S N) :
    (∑ x ∈ region S T N, net N x) + offer N T S ≤
      (∑ x ∈ region S T N, live N x) + costBoth N := by
  have h := offer_bound hn he ht hs ha
  have ns (x : ℕ × ℕ) : net N x.swap = net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hs : screened N x.swap ↔ screened N x := by
      simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hs.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hs.mp hx),ite_eq_right hx]
  have ls (x : ℕ × ℕ) : live N x.swap = live N x := by
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2]
  rw [A94N19.swapped N _ _ _ ns,A94N19.swapped N _ _ _ ls] at h
  exact h

theorem cut_bound (hn : threshold ≤ N) (he : Even N) (h : b ∈ cuts N) :
    gross N b + (A97N11.fee N - costBoth N) ≤ ∑ x ∈ cell N b, live N x := by
  obtain ⟨hp,hb⟩ := mem_filter.mp h
  obtain ⟨hs,ht⟩ := mem_product.mp hp
  have hs' : b.1 ⊆ support N := (mem_powerset.mp hs).trans (filter_subset _ _)
  have ht' : b.2 ⊆ support N := (mem_powerset.mp ht).trans
    ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
  rw [gross,sub_add_sub_cancel,sub_le_iff_le_add,award]
  split
  · rename_i ha
    split
    · rename_i hc
      rw [A96N11.score,add_max,max_le_iff]
      exact ⟨offer_bound hn he hs' ht' hc,reversed hn he hs' ht' ha⟩
    exact reversed hn he hs' ht' ha
  rename_i ha
  exact offer_bound hn he hs' ht' (hb.resolve_left ha)


end Fine

open A97N11 (gross cuts)
open A96N11 (cell)
open A94N19 (live)

theorem large_scale (hn : threshold ≤ N) : (4:ℝ) ≤ H N / 10^100 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hn16 : 16 ≤ N := by
    have h : (16:ℝ) ≤ N := by linarith only [Grid80.tall hn,log_le_sub_one_of_pos hp]
    exact_mod_cast h
  have hs : (4:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 4*4 ≤ N by omega))
  refine le_trans ?_ (X06.sqrt_mul_quarter hn)
  have hr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact hs.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_rpow hr (by norm_num)))

theorem cost_gap (hn : threshold ≤ N) (he : Even N) {b : Block} (hb : b ∈ cuts N) :
    gross N b + 1.99e-100 * H N < ∑ x ∈ cell N b, live N x := by
  have h := Fine.cut_bound hn he hb
  unfold A97N11.fee Fine.costBoth Fine.costOne at h
  linarith only [h,P13.hpos (above hn)]

/-- Even a live singleton costs more than it can return. -/
theorem atom_loss (hn : threshold ≤ N) (he : Even N) {b : Block} (hb : b ∈ cuts N)
    (hc : (cell N b).card ≤ 1) : gross N b < -(1.74e-100 * H N) := by
  have h := sum_le_sum (s:=cell N b) fun x _ ↦ (A97N11.live_unit N x).2
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  have hu : ((cell N b).card:ℝ) ≤ 1 := by exact_mod_cast hc
  linarith only [h,hu,cost_gap hn he hb,large_scale hn]

theorem cut_zero (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0)
    {b : Block} (hb : b ∈ cuts N) : gross N b < -(1.48e-100 * H N) := by
  have h := A97N11.prime_images hn
  rw [hz,Nat.cast_zero] at h
  have hu := sum_le_sum_of_subset_of_nonneg (f:=live N) (A97N11.cell_sub hb)
    fun x _ _ ↦ (A97N11.live_unit N x).1
  linarith only [cost_gap hn he hb,h,hu,Composite94.wide_live hn,
    large_scale hn,P13.hpos (above hn),Nat.cast_nonneg (α:=ℝ) (Cover94.primeShell N).card,
    Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

theorem joint_zero (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    joint N = 0 := by
  refine le_antisymm ?_ (joint_nn N)
  obtain ⟨P,hp,hv⟩ := A97N11.attained N
  rw [← hv,A97N11.value]
  have h : (∑ b ∈ P, gross N b) ≤ 0 := by
    refine sum_nonpos fun b hb ↦ ?_
    linarith only [cut_zero hn he hz (hp hb),P13.hpos (above hn)]
  exact sub_nonpos.mpr (h.trans (sum_nonneg fun _ _ ↦ le_max_left _ _))

theorem zero_identity (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    primary N + supplement N + A97N11.rebate N = H N / 10^98 := by
  rw [wide_identity,joint_zero hn he hz,zero_add]

#print axioms cost_gap
#print axioms atom_loss
#print axioms cut_zero
#print axioms joint_zero
#print axioms zero_identity

end Article169.A99N17
