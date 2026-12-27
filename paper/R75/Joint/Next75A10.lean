import R66A20
import R66A18
import R70A11
import R71A11
import Nero74

/-! One majorant for the disjoint ranks five, six and seven.
The rank budget is applied before removing labels above 15. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Next75A10
open Finset Filter Tables Sift Angle Pricing Charge55 R66A20 BQ16
open private Article169.R66A20.code Article169.R66A20.cost Article169.R66A20.rough_budget
  Article169.R66A20.stripCode Article169.R66A20.diag_upper Article169.R66A20.cross_upper from R66A20
open private Article169.BP12.envelope from Route59.P12
open private Article169.BG12.fast from Route57.G12
open private Article169.BQ12.single Article169.BQ12.cost Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
variable {N p k : ℕ}

private def prices : Rates :=
  ⟨67169815,15849059,45094331,46886788,60754716,48018869,
   63962259,65094339,55471700,57735854,43396229,27044025⟩

private def fee (i : ℕ) : ℕ :=
  [3,0,0,17547175,5660381,0,0,48396225,33962262,31509432,13962262,6037733].getD i 0

private def unitsDue (s : List ℕ) := amount prices s + (s.map fee).sum

private def test (t : List ℕ) : Bool :=
  let s := t.filter (· < 14)
  let v := Article169.BG12.fast s
  decide (v + (if t.length = 5 ∧ 0 < v then 1886794 else 0) ≤ (unitsDue s : ℤ))

local notation "cost₀" => Article169.R66A20.cost
local notation "code₀" => Article169.R66A20.code

private def Checked (k : ℕ) := (X01.enum cost₀ k 1000000 0).all test = true

set_option maxHeartbeats 1200000000 in
private theorem check5 : Checked 5 := by unfold Checked; decide +kernel
set_option maxHeartbeats 1200000000 in
private theorem check6 : Checked 6 := by unfold Checked; decide +kernel
set_option maxHeartbeats 1200000000 in
private theorem check7 : Checked 7 := by unfold Checked; decide +kernel
private theorem encode (hp : p ∈ live N) (rk : (N-p).primeFactorsList.length = k) :
    (marks N (N-p)).map code₀ ∈ X01.enum cost₀ k 1000000 0 := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  obtain ⟨hp', hpN, _, _, hsq⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hp'.pos.trans hpN) hp'.pos
  refine X01.mem_enum ?_ (by rw [List.length_map,(X08.budget hp).1,rk]) ?_ ?_ ?_
  · rw [List.pairwise_map]
    refine (show (marks N (N-p)).Pairwise (· ≤ ·) from
      List.pairwise_insertionSort (· ≤ ·) _).imp fun {u v} huv ↦ ?_
    unfold Article169.R66A20.code BG12.bin
    split_ifs <;> omega
  · intro j hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hj
    unfold Article169.R66A20.code BG12.bin
    split_ifs <;> omega
  · have perm := List.perm_insertionSort (· ≤ ·) ((N-p).primeFactorsList.map (level N))
    rw [marks, List.dedup_eq_self.mpr hsq.nodup_primeFactorsList,
      ((perm.map code₀).map cost₀).sum_eq,List.map_map,List.map_map]
    exact Article169.R66A20.rough_budget hm hr
  · have h : ∀ j i : Fin 25, i.val ≤ j.val → cost₀ i.val ≤ cost₀ j.val := by decide +kernel
    exact fun u v huv hv ↦ h ⟨v,hv⟩ ⟨u,huv.trans_lt hv⟩ huv

def rows (N : ℕ) := (live N).filter fun p ↦ (N-p).primeFactorsList.length ∈ Ico 5 8

def bonus (N p : ℕ) : ℝ :=
  if (N-p).primeFactorsList.length = 5 ∧ 0 < W N (N-p) then 0.1886794 else 0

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
  have ht := List.all_eq_true.mp hc _ (encode hp rfl)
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
        then 1886794 else 0) ≤ (unitsDue (word N p) : ℤ) at ht
    by_cases he : (N-p).primeFactorsList.length = 5 <;>
      simp only [he,hz,hv,and_self,false_and,ite_true,ite_false] at ht ⊢ <;>
      have ha := (Int.cast_le (R := ℝ)).mpr ht <;> push_cast at ha <;> linarith only [ha,hw]
  · rw [max_eq_right (le_of_not_gt hv),ite_eq_right (fun h ↦ hv h.2),zero_add]
    positivity

private theorem single_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, Article169.BQ12.single (fee ∘ BG12.bin) (Article169.BQ12.labels N p))
      ≤ 12.902353 * H N * 1.14927730 + 720 * totalErr N := by
  have ha : ∀ j : Fin 16, (fee ∘ BG12.bin) j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, ((fee ∘ BG12.bin) i : ℚ) / 10^7 * BE15.budget i) ≤
      114927730 / 10^8 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  exact Article169.BQ12.cost hn he (fee ∘ BG12.bin) (by norm_num : (0:ℝ) ≤ 1.14927730)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) ≤
      22.48582273810621869355 * H N + 898.9433952 * totalErr N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (fee ∘ BG12.bin) (Article169.BQ12.labels N p)) := by
    rw [← sum_price,← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [due,unitsDue,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,add_div]
  rw [eq]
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
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,R71A11.explicit_all_refined hn he,
    R66A18.middle_triples hn he,single_bound hn he]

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
      22.48582273810621869355 * H N + 898.9433952 * totalErr N := by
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

def low (N : ℕ) := ∑ i ∈ Ico 3 5, reduced N (charge N) i

def credits (N : ℕ) := refund N + unused N + R70A11.refund N

theorem credits_nonneg (N : ℕ) : 0 ≤ credits N :=
  add_nonneg (add_nonneg (nonneg N).1 (nonneg N).2) (R70A11.refund_nonneg N)

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + credits N ≤
      23.83282120487621869355 * H N + 903.698112 * totalErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low credits
  linarith only [ranks hn he,R70A11.all_fees hn he]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + credits N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 23.83282120487621869355 * H N + 903.698112 * totalErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    41.21265629211627131781 * H N + credits N + J07a.credit N + V17.saving N -
      low N - 18 * (OffDiagonal.count N : ℝ) < 18 * (D b170 N : ℝ) := by
  filter_upwards [Sieve74.eventual_floor,Prefix54.eventual,eventually_ge_atTop threshold]
    with N h hb hn he
  linarith only [(h he).2,bill hn he,Band55.small_error hn hb,P13.hpos (above hn)]

end Article169.Next75A10
