import A98N14
import R64A13

/-! Rank three. The positive weight is bounded on the sorted low labels,
independently of any analytic estimate for their distribution. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A99N14
open Finset Tables Angle Pricing
open private Article169.BE12.words Article169.BE12.mem_words Article169.BE12.lookup
  Article169.BE12.lookup_eq Article169.BE12.transpose Article169.BE12.coeff from Route56.E12

variable {N q m : ℕ}

/-- Positive singleton approximation, in units of 10⁻⁷. -/
def basic (s : List ℕ) : ℕ := 180000000 - (s.map fun i => V20.debits.getD i 0).sum

/-- All exceptions to the additive formula. None can incur a tariff. -/
def dust (s : List ℕ) : ℕ :=
  if s ∈ [[1,1,1],[1,1,2],[1,1,11],[1,2,11]] then 2
  else if s ∈ [[1,1],[1,2],[1,6],[1,7],[1,11],[1,13],[2,6],[2,11],[3,6],
      [3,11],[4,6],[6,6],[6,7],[6,11],[0,1,2],[0,2,11],[1,2,9],[1,4,6]] then 1
  else 0

private def fast (s : List ℕ) :=
  ((queries s).map fun k => Article169.BE12.lookup k rows).sum

private theorem fast_eq (s : List ℕ) : fast s = units s := by
  unfold fast units
  rw [Article169.BE12.transpose]
  simp only [Article169.BE12.lookup_eq]

private theorem checked : ∀ n : Fin 4,
    (Article169.BE12.words 16 n.val).all (fun s => decide (max (fast s) 0 = ((basic s + dust s : ℕ) : ℤ) ∧ (15 ∈ s → dust s = 0))) = true := by
  decide +kernel

theorem weight3 (hq : q ∈ live N) (hr : (N-q).primeFactorsList.length = 3) :
    let s := V20.low N (N-q)
    V17.positive N (N-q) = ((basic s + dust s : ℕ) : ℝ) / 10^7 ∧
      (15 ∈ s → dust s = 0) := by
  let s := V20.low N (N-q)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hl : s.length ≤ 3 :=
    (List.length_filter_le _ _).trans ((X08.budget hq).1.trans_le hr.le)
  have ha := of_decide_eq_true
    (List.all_eq_true.mp (checked ⟨s.length,by omega⟩) s
      (Article169.BE12.mem_words (by decide) hs rfl hb))
  rw [fast_eq] at ha
  refine ⟨?_,ha.2⟩
  rw [V17.positive,W,ite_eq_left (mem_filter.mp hq).2.1,V20.units_low]
  have he : max (units s : ℝ) 0 = ((basic s + dust s : ℕ) : ℝ) := by exact_mod_cast ha.1
  rw [← he, ← max_div_div_right (by norm_num : (0:ℝ) ≤ 10^7),zero_div]

def tariff (N m : ℕ) : ℝ :=
  (((U18.band N m 0 1).card:ℝ)*5660377 + ((U18.band N m 0 5).card:ℝ)*2264151 +
    ((U18.band N m 0 19).card:ℝ)*7924528) / 10^7

def back (N m : ℕ) := max (tariff N m - (basic (V20.low N m):ℝ) / 10^7) 0

theorem back_eq (hq : q ∈ live N) (hr : (N-q).primeFactorsList.length = 3) :
    back N (N-q) = max (pay (charge N) (N-q) - V17.positive N (N-q)) 0 := by
  obtain ⟨hw,hd⟩ := weight3 hq hr
  have ht : tariff N (N-q) = pay (charge N) (N-q) := (V19.pay_eq_three _ _).symm
  rw [back,ht,hw]
  by_cases h : 15 ∈ marks N (N-q)
  · rw [hd (List.mem_filter.mpr ⟨h,by decide⟩), Nat.add_zero]
  rw [Z16.pay_eq_zero_of_no15 h,max_eq_right (sub_nonpos.mpr (by positivity)),
    max_eq_right (sub_nonpos.mpr (by positivity))]

def triples (N : ℕ) := (live N).filter fun q => (N-q).primeFactorsList.length = 3
def rebate (N : ℕ) := ∑ q ∈ triples N, back N (N-q)

theorem rebate_nn (N : ℕ) : 0 ≤ rebate N :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem rebate_le (N : ℕ) : rebate N ≤ V17.saving N := by
  unfold rebate V17.saving
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show triples N ⊆ live N from
    filter_subset _ _) (fun _ _ _ => le_max_right _ _))
  exact sum_le_sum fun q hq =>
    (back_eq (mem_filter.mp hq).1 (mem_filter.mp hq).2).le

theorem free_zero (N m : ℕ) (h : V20.low N m = [0,15]) :
    back N m = tariff N m := by
  have hz : basic [0,15] = 0 := by decide
  rw [back,h,hz,Nat.cast_zero,zero_div,sub_zero,max_eq_left]
  unfold tariff
  positivity

theorem first_refund (N m : ℕ) (h : V20.low N m = [1,15]) :
    back N m = max (tariff N m - 0.7924529) 0 := by
  have he : basic [1,15] = 7924529 := by decide
  rw [back,h,he]
  norm_num

theorem loss_rebate (hn : threshold ≤ N) :
    loss N (W N) + rebate N ≤ Rows93.ranks N + A94N13.fees N + H N / 10^100 := by
  have ht := V17.total_bound hn
  rw [A94N13.total_eq] at ht
  linarith only [ht,rebate_le N]

def mass3 (N : ℕ) := ∑ q ∈ triples N,
  let s := V20.low N (N-q)
  ((basic s + dust s : ℕ) : ℝ) / 10^7

def higher (N : ℕ) :=
  ∑ q ∈ live N \ triples N, V17.positive N (N-q)

theorem exact_loss (hn : threshold ≤ N) :
    Top.total N - V17.saving N = mass3 N + higher N := by
  rw [V17.total_eq hn, add_sub_cancel_right, ← sum_sdiff (show triples N ⊆ live N from
    filter_subset _ _), add_comm]
  unfold higher mass3
  exact congrArg (· + _) (sum_congr rfl fun q hq =>
    (weight3 (mem_filter.mp hq).1 (mem_filter.mp hq).2).1)

theorem loss_upper (hn : threshold ≤ N) :
    loss N (W N) ≤ mass3 N + higher N + H N / 10^100 := by
  rw [← exact_loss hn]
  exact V17.total_bound hn

/-- The signed price with all overcharges removed. -/
def reserve (N : ℕ) :=
  66.842115437247089287 * (H N / Real.log N) +
    11.6595771 * A78N17.plus00 N + Rows94.retained N + J07a.credit N +
    18 * (((A95N02.far N).card:ℝ) + B95N09.refund N)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (15.48045017404955118 * H N + reserve N - mass3 N - higher N) / 18 <
      (D b170 N:ℝ) := by
  have h := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at h
  unfold reserve
  linarith only [h,loss_upper hn,Rows97.shifted_full hn he,B95N09.two_price hn he,
    P13.hpos (above hn)]

#print axioms weight3
#print axioms back_eq
#print axioms rebate_nn
#print axioms rebate_le
#print axioms loss_rebate
#print axioms exact_loss
#print axioms loss_upper
#print axioms margin
end Article169.A99N14
