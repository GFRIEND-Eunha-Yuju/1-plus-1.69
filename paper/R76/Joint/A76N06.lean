import Next75A10

/-! A joint pair majorant for ranks 5 to 7. Price every early pair,
then additionally price pairs with both labels in {1,2}. These are
two linear functionals on the same histogram. The two cubic prices
are zero. Retain the full rank budget before projecting to low labels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A76N06
open Finset Filter Tables Sift Angle Pricing Charge55 R66A20 BQ16
open private Article169.R66A20.code Article169.R66A20.cost Article169.R66A20.rough_budget
  Article169.R66A20.stripCode Article169.R66A20.diag_upper Article169.R66A20.cross_upper from R66A20
open private Article169.BP12.envelope from Route59.P12
open private Article169.BG12.fast from Route57.G12
open private Article169.BQ12.single Article169.BQ12.cost Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
variable {N p k : ℕ}


open private Article169.R66A20.label from R66A20
open private Article169.BQ12.counts from Route60.Q12
open private Article169.Next75A10.encode from Next75A10

private def prices : Rates :=
  ⟨0,0,31698112,38584906,40503147,27767300,
   55660378,44842771,30000000,35010486,31289309,16310275⟩

private def fee (i : ℕ) : ℕ :=
  [0,0,0,11886794,0,0,0,31446540,19622642,17547172].getD i 0

private def unitsDue (s : List ℕ) :=
  amount prices s + (s.map fee).sum +
    47547165 * (Duo55.hits s).choose 2 +
    12264155 * (Duo55.hits s - s.count 0).choose 2

private def test (t : List ℕ) : Bool :=
  let s := t.filter (· < 14)
  let v := Article169.BG12.fast s
  decide (v + (if t.length = 5 ∧ 0 < v then 15849054 else 0) ≤ (unitsDue s : ℤ))

local notation "cost₀" => Article169.R66A20.cost

private def Checked (k : ℕ) := (X01.enum cost₀ k 1000000 0).all test = true

set_option maxHeartbeats 1200000000 in
private theorem check5 : Checked 5 := by unfold Checked; decide +kernel
set_option maxHeartbeats 1200000000 in
private theorem check6 : Checked 6 := by unfold Checked; decide +kernel
set_option maxHeartbeats 1200000000 in
private theorem check7 : Checked 7 := by unfold Checked; decide +kernel
abbrev rows := Next75A10.rows

def bonus (N p : ℕ) : ℝ :=
  if (N-p).primeFactorsList.length = 5 ∧ 0 < W N (N-p) then 1.5849054 else 0

def due (N p : ℕ) := (unitsDue (word N p) : ℝ) / 10^7

private theorem point (h : p ∈ rows N) :
    V17.positive N (N-p) + bonus N p ≤ due N p := by
  obtain ⟨hp,hk⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hc : Checked (N-p).primeFactorsList.length := by
    rcases (show (N-p).primeFactorsList.length = 5 ∨ (N-p).primeFactorsList.length = 6 ∨
      (N-p).primeFactorsList.length = 7 by omega) with e|e|e
    · rw [e]; exact check5
    · rw [e]; exact check6
    · rw [e]; exact check7
  have ht := List.all_eq_true.mp hc _ (Article169.Next75A10.encode hp rfl)
  simp only [test,Article169.R66A20.stripCode,List.length_map,(X08.budget hp).1,
    decide_eq_true_eq] at ht
  let s := V20.low N (N-p)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hw : W N (N-p) ≤ (Article169.BG12.fast (word N p) : ℝ) / 10^7 := by
    rw [W,ite_eq_left (mem_filter.mp hp).2.1,V20.units_low]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Article169.BP12.envelope hs hb)
      (by norm_num)
  unfold V17.positive bonus due
  by_cases hv : 0 < W N (N-p)
  · have hz : 0 < Article169.BG12.fast (word N p) := by
      exact_mod_cast (show (0:ℝ) < Article169.BG12.fast (word N p) by linarith only [hv,hw])
    rw [max_eq_left hv.le]
    change Article169.BG12.fast (word N p) +
      (if (N-p).primeFactorsList.length = 5 ∧ 0 < Article169.BG12.fast (word N p)
        then 15849054 else 0) ≤ (unitsDue (word N p) : ℤ) at ht
    by_cases he : (N-p).primeFactorsList.length = 5 <;>
      simp only [he,hz,hv,and_self,false_and,ite_true,ite_false] at ht ⊢ <;>
      have ha := (Int.cast_le (R := ℝ)).mpr ht <;> push_cast at ha <;> linarith only [ha,hw]
  · rw [max_eq_right (le_of_not_gt hv),ite_eq_right (fun h ↦ hv h.2),zero_add]
    positivity


private def scaled (i : ℕ) := 4 * fee (BG12.bin i)

private theorem scale_eq (s : List ℕ) :
    Article169.BQ12.single scaled s = 4 * Article169.BQ12.single (fee ∘ BG12.bin) s := by
  have h : (s.map scaled).sum = 4 * (s.map (fee ∘ BG12.bin)).sum := by
    induction s with
    | nil => simp
    | cons a s ih => simp only [List.map_cons,List.sum_cons,ih,mul_add,scaled,Function.comp_apply]
  rw [Article169.BQ12.single,Article169.BQ12.single,h,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem single_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, Article169.BQ12.single (fee ∘ BG12.bin) (Article169.BQ12.labels N p))
      ≤ 12.902353 * H N * 0.595704152 + 180 * totalErr N := by
  have ha : ∀ j : Fin 16, scaled j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, (scaled i : ℚ) / 10^7 * BE15.budget i) ≤
      2382816608 / 10^9 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  have h := Article169.BQ12.cost hn he scaled (by norm_num : (0:ℝ) ≤ 2.382816608)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))
  simp only [scale_eq,← mul_sum] at h
  linarith only [h]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) ≤
      18.672464 * H N + 393.1603812 * totalErr N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (fee ∘ BG12.bin) (Article169.BQ12.labels N p)) +
        4.7547165 * Duo55.moments N + 1.2264155 * Base60.sidePairs N := by
    rw [← sum_price,Duo55.moments,Base60.sidePairs,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
    have ha : (word N p).count 0 = Base60.a N p :=
      Article169.R66A20.label hp (by decide : 0 < 8)
    rw [due,unitsDue,hh,ha]
    simp only [Base60.b,Base60.h,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq]
  have hs := BQ05.explicit hn he
  rw [← BQ01.pairs] at hs
  have h33 := Article169.R66A20.diag_upper hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441765) (by decide +kernel)
  have h34 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516964) (by decide +kernel)
  have h35 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112170260) (by decide +kernel)
  have h36 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244716388) (by decide +kernel)
  have h44 := Article169.R66A20.diag_upper hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364167218) (by decide +kernel)
  have h45 := Article169.R66A20.cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193396319) (by decide +kernel)
  have h46 := Article169.R66A20.cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340895512) (by decide +kernel)
  have h55 := Article169.R66A20.diag_upper hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981722493) (by decide +kernel)
  have h56 := Article169.R66A20.cross_upper hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220105652) (by decide +kernel)
  have h66 := Article169.R66A20.diag_upper hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267596899) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  norm_num [tariff,prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,hs, BE07.explicit_error hn he,
    single_bound hn he, P13.hpos (above hn)]

def refund (N : ℕ) := ∑ p ∈ rows N,
  (min (V17.positive N (N-p)) (pay (charge N) (N-p)) + bonus N p)

def unused (N : ℕ) := ∑ p ∈ V20.survivors N \ rows N, due N p

theorem nonneg (N : ℕ) : 0 ≤ refund N ∧ 0 ≤ unused N := by
  refine ⟨sum_nonneg fun p _ ↦ add_nonneg (le_min (le_max_right _ _)
    (sum_nonneg fun i _ ↦ charge_nonneg N i _)) ?_,
    sum_nonneg fun _ _ ↦ by unfold due; positivity⟩
  unfold bonus
  split <;> norm_num

/-- All three ranks draw on the same moments, once per surviving prime. -/
theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + unused N ≤
      18.672464 * H N + 393.1603812 * totalErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans ?_ (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N ≤ _
  rw [refund,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc,V17.residual_add_min]
  exact point hp

abbrev low := Next75A10.low

def credits (N : ℕ) := refund N + unused N + R70A11.refund N

theorem credits_nonneg (N : ℕ) : 0 ≤ credits N :=
  add_nonneg (add_nonneg (nonneg N).1 (nonneg N).2) (R70A11.refund_nonneg N)

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + credits N ≤
      20.01946246677 * H N + 397.915098 * totalErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low credits
  linarith only [ranks hn he,R70A11.all_fees hn he]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + credits N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 20.01946246677 * H N + 397.915098 * totalErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    45.02601503022149 * H N + credits N + J07a.credit N + V17.saving N -
      low N - 18 * (OffDiagonal.count N : ℝ) < 18 * (D b170 N : ℝ) := by
  filter_upwards [Sieve74.eventual_floor,Prefix54.eventual,eventually_ge_atTop threshold]
    with N h hb hn he
  linarith only [(h he).2,bill hn he,Band55.small_error hn hb,P13.hpos (above hn)]


#print axioms ranks
#print axioms high
#print axioms bill
#print axioms eventual_count
end Article169.A76N06
