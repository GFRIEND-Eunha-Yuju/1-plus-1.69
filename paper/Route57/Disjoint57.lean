import Route57.AnchorPrice57
import Route57.M18

/-! Disjoint counts for two distinct logarithmic truncations. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Disjoint57
open Finset Filter Real Sift Anchor57
variable {N p : ℕ}

theorem large (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    0.9999 < V04.size N (N-p) := by
  obtain ⟨hv,hc⟩ := mem_inter.mp hp
  have hr := (mem_filter.mp hv).2
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (show 1 < N from above hn)
  have hl := Sector.at_tower hn
  have hl' : 0 < log N := by linarith only [hl]
  have ht := (Exceptions.conditions hc hr).2.2.2.1
  unfold Sector.tiny at ht
  have hd : 0 < 1+log N := by positivity
  have hh := log_lt_log (by positivity) ht
  rw [log_div hN.ne' (pow_pos hd 12).ne',log_pow,Nat.cast_ofNat] at hh
  rw [V04.size,lt_div_iff₀ hl']
  linarith only [hh,Sector.log_cut hl,hl]

theorem properties (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    p.Prime ∧ p < N ∧ Squarefree (N-p) ∧
    2 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 4 ∧
    (∀ q ∈ (N-p).primeFactors, 100/1149 ≤ V04.size N q) ∧
    ∃ r ∈ (N-p).primeFactors, V04.size N r < 0.105 := by
  obtain ⟨r,hr,_⟩ := BM18.exists_good hp
  obtain ⟨hm,_,hu,_⟩ := BM18.anchor_info hp hr
  have h := (mem_filter.mp hp).1
  obtain ⟨hv,hc⟩ := mem_inter.mp h
  have hf := (mem_filter.mp hv).2
  obtain ⟨ha,hb,_,_,hs⟩ := Exceptions.conditions hc hf
  refine ⟨ha,hb,hs,?_,BM02.late hn hp,hf.2,r,hm,hu⟩
  obtain ⟨hcard,hsum⟩ := BG19.clean_sizes h
  by_contra! he
  have eq : (N-p).primeFactors = {r} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rw [card_singleton]; omega)).symm
  rw [eq,sum_singleton] at hsum
  linarith only [hu,hsum,large hn h]

theorem separate (N : ℕ) : Disjoint (Base57.candidates N) (survivors N) := by
  refine disjoint_left.mpr fun p hp hs => ?_
  obtain ⟨r,hr,_⟩ := BM18.exists_good hs
  obtain ⟨hm,_,hu,_⟩ := BM18.anchor_info hs hr
  linarith only [hu,(Richert57.properties hp).2.2.2.2.2 r hm]

def both (N : ℕ) := Base57.candidates N ∪ survivors N

theorem many (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    2.1193775954 * H N < ((both N).card:ℝ) := by
  rw [both,card_union_of_disjoint (separate N),Nat.cast_add]
  linarith only [Richert57.many hn he hb,AnchorPrice57.many hn he hb]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    2.1193775954 * H N < ((both N).card:ℝ) ∧
    ∀ p ∈ both N, p.Prime ∧ p < N ∧ Squarefree (N-p) ∧
      1 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 4 ∧
      ∀ q ∈ (N-p).primeFactors, 100/1149 ≤ V04.size N q := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  refine ⟨many hn he hb,fun p hp => ?_⟩
  rcases mem_union.mp hp with hw | hw
  · obtain ⟨ha,hb',hc,hd,hg,hu⟩ := Richert57.properties hw
    exact ⟨ha,hb',hc,hd,by omega,fun q hq => (by norm_num : (100:ℝ)/1149 ≤ 0.1165).trans (hu q hq).le⟩
  · obtain ⟨ha,hb',hc,hd,hg,hu,_⟩ := properties hn hw
    exact ⟨ha,hb',hc,by omega,hg,hu⟩

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    charge N 3 + charge N 4 ≤ 0.16194047688 * H N →
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact AnchorPrice57.count hn he hb

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Prefix54.Uniform N ∧ charge N 3 + charge N 4 ≤ 0.16194047688 * H N) :
    Statement312 := by
  intro N he hn
  exact AnchorPrice57.count hn he (h N he hn).1 (h N he hn).2

end Article169.Disjoint57
