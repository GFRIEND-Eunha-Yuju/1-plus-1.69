import Article169.Rank8
import Article169.Rank9
import Article169.Rank10
import Article169.V17
import Article169.V19

/-! The last four reduced ranks vanish. Use the three cumulative charges
and retain the saving from capping the payment by the positive part. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
noncomputable section
open scoped Classical
namespace Article169.Five
open Pattern Finset Tables Angle Pricing

theorem units_bound {N q : ℕ} (hp : q ∈ live N)
    (hl : 8 ≤ (N-q).primeFactorsList.length) (hu : (N-q).primeFactorsList.length ≤ 10) :
    units (marks N (N-q)) ≤ -23037739 := by
  obtain ⟨he,hb,hc⟩ := X08.budget hp
  have hm := X01.mem_enum (limit := 1149) (lo := 0) (List.pairwise_insertionSort _ _)
    he (fun i hi => ⟨Nat.zero_le _,hb i hi⟩) hc X08.pr_mono
  rw [← score_eq]
  rcases (show (N-q).primeFactorsList.length = 8 ∨ (N-q).primeFactorsList.length = 9 ∨
      (N-q).primeFactorsList.length = 10 by omega) with h|h|h
  · rw [h] at hm
    exact of_decide_eq_true (List.all_eq_true.mp sign8 _ hm)
  · rw [h] at hm
    exact le_trans (of_decide_eq_true (List.all_eq_true.mp sign9 _ hm)) (by decide)
  · rw [h] at hm
    exact le_trans (of_decide_eq_true (List.all_eq_true.mp sign10 _ hm)) (by decide)

theorem vanish {i : ℕ} (N : ℕ) (hl : 8 ≤ i) (hu : i ≤ 11) :
    reduced N (charge N) i = 0 := by
  by_cases ht : i = 11
  · rw [ht,Top.rank11]
  refine sum_eq_zero fun q hq => max_eq_right (sub_nonpos.mpr ?_)
  obtain ⟨hp,he⟩ := mem_filter.mp hq
  have h : units (marks N (N-q)) ≤ 0 :=
    (units_bound hp (by omega) (by omega)).trans (by decide)
  have hn : W N (N-q) ≤ 0 := by
    rw [W,ite_eq_left (mem_filter.mp hp).2.1]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by norm_num)
  exact hn.trans (sum_nonneg (fun j _ => charge_nonneg N j _))

def Bands (N : ℕ) (e : ℝ) : Prop :=
  (∀ k : ℕ, 2 ≤ k → k < 7 → Top.rankSum N k ≤
    ((k+1:ℕ):ℝ) * ((p (k+1)+16/25*e)*H N)) ∧
  (∀ i : ℕ, i < 19 → Top.feeAP N i ≤ (a i + 16/25*e)*H N)

theorem bands_iff {N : ℕ} {e : ℝ} (hn : threshold ≤ N) (he : 0 ≤ e) :
    Bands N e ↔ Top.Bands N e := by
  constructor
  · rintro ⟨hr,ha⟩
    refine ⟨fun k hk hk' => ?_,ha⟩
    by_cases h : k < 7
    · exact hr k hk h
    rw [Top.rankSum,← U20.reduced_blocks,vanish N (by omega) (by omega),mul_zero]
    have hp := P13.hpos (above hn)
    unfold p
    positivity
  · exact fun h => ⟨fun k hk hk' => h.1 k hk (by omega), h.2⟩

def fees (N : ℕ) :=
  (V19.prefixAP N (U20.liveWeight N) 1 * 5660377 +
   V19.prefixAP N (U20.liveWeight N) 5 * 2264151 +
   V19.prefixAP N (U20.liveWeight N) 19 * 7924528) / 10^7

def total (N : ℕ) :=
  (∑ i ∈ Ico 3 8, reduced N (charge N) i) + fees N - V17.saving N

theorem total_eq (N : ℕ) : total N = Top.total N - V17.saving N := by
  have hr : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi h => ?_)
    simp only [mem_Ico] at hi h
    exact vanish N (by omega) (by omega)
  have hf := V19.payment_eq_three N
  simp_rw [U20.charge_ap] at hf
  rw [total,hr,fees,← hf]
  rfl

theorem total_bound {N : ℕ} (hn : threshold ≤ N) :
    loss N (W N) ≤ total N + H N/10^100 := by
  rw [total_eq]
  exact V17.total_bound hn

end Article169.Five
