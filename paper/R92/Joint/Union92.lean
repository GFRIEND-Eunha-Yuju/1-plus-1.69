import A92N06
import A92N08

/-! Include the last cross band before charging the short quartic configuration. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Union92
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open A90N18 (Y marksAt M core wing)
open A92N06.Extra (more pairAt budget)
open A92N08 (bill short liftUnits)
open Clip90 (saved)
open Tail90 (tailT)
open V04 (size)
open B90N08 (cross crossAt units)
open R74Quartic (wt)
open private Article169.A92N06.Extra.occupancy from A92N06
variable {N p : ℕ} {t : Finset ℕ}
def extraAt (N p : ℕ) : ℝ := units (start N p).card (more N p)
theorem six_size (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) (hb : 6 ≤ more N p) :
    (∑ q ∈ start N p, size N q) ≤ 0.37 := by
  let F := (N-p).primeFactors
  let A := start N p
  have ht : p < N := by have := (mem_filter.mp hp).2.1; omega
  have hsub : A ⊆ F := fun _ h ↦ BM19.start_subset ht h
  have hcard : A.card + more N p ≤ F.card :=
    (Article169.A92N06.Extra.occupancy hn hp).trans (card_le_card (filter_subset _ _))
  have hm : 6 ≤ (F \ A).card := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  have h2 : ((F \ A).card:ℝ)*0.105 ≤ ∑ q ∈ F \ A, size N q := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q h ↦ B90N05.outside hn hp (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have hx := add_le_add h2 (le_refl (∑ q ∈ A, size N q))
  rw [sum_sdiff hsub] at hx
  have hsum : ∑ q ∈ F, size N q ≤ 1 := BG02.sum_size (above hn) (Nat.sub_le N p)
  change (∑ q ∈ A, size N q) ≤ _
  have h6 : (6:ℝ) ≤ ((F \ A).card:ℝ) := by exact_mod_cast hm
  linarith only [hx,hsum,h6]

def hit (N p : ℕ) : ℝ := if (start N p).card = 4 ∧ 6 ≤ more N p then 1 else 0
def crowded (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, hit N p

theorem crowded_le (hn : threshold ≤ N) : crowded N ≤ bill N := by
  simp only [bill,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s:=short N)]
  refine sum_le_sum fun p hp ↦ ?_
  rw [sum_boole]
  unfold hit
  split
  · rename_i hab
    have ht : start N p ∈ short N :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _,hab.1⟩,six_size hn hp hab.2⟩
    have hd : modulus (start N p) ∣ N-p :=
      (Q10.forall_dvd_iff_prod_dvd _ _ (fun q hq ↦
        (Prime55.facts hn (mem_filter.mp (mem_filter.mp hq).1).1).1)).mp
          (fun _ hq ↦ (mem_filter.mp hq).2)
    exact_mod_cast (show 1 ≤ ((short N).filter fun t ↦ modulus t ∣ N-p).card from
      card_pos.mpr ⟨start N p,mem_filter.mpr ⟨ht,hd⟩⟩)
  · exact Nat.cast_nonneg _

private theorem high :
    ∀ a ∈ Icc 4 11, ∀ b ∈ range 7, 100*a+120*b ≤ 1148 →
    2*a.choose 2 + a*b ≤ a + 3*(a+b-2) + 7*a.choose 4 +
      (if a = 4 ∧ 6 ≤ b then 1 else 0) := by decide +kernel

theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + extraAt N p / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by
  by_cases ha : (start N p).card < 4
  · have h := A92N06.Extra.row hn hp
    rw [Nat.choose_eq_zero_of_lt ha,Nat.cast_zero] at h ⊢
    have hh : 0 ≤ hit N p := by unfold hit; split <;> norm_num
    unfold extraAt
    linarith only [h,hh]
  have ho := (Article169.A92N06.Extra.occupancy hn hp)
  have hb := budget hp
  have h := high (start N p).card (mem_Icc.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) hb
  have hw : p ∉ wing N Y := by
    intro h'
    have hh : marksAt N p Y = 1 := (mem_filter.mp h').2
    omega
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p ≤
      (start N p).card + 3 * Anchor90.excess N p + 7 * (start N p).card.choose 4 +
      (if (start N p).card = 4 ∧ 6 ≤ more N p then 1 else 0) := by
    unfold Anchor90.excess
    omega
  have hh := (Nat.cast_le (α:=ℝ)).mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hh
  have hz : 3 - (start N p).card = 0 := by omega
  unfold pairAt extraAt units hit
  rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1),hz,zero_mul,
    zero_mul,Nat.cast_zero]
  linarith only [hh]

def liftAt (N p : ℕ) : ℝ := liftUnits (start N p).card (more N p)
def liftSum (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, liftAt N p
theorem lift_nn (N : ℕ) : 0 ≤ liftSum N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem extra_units :
    ∀ a ∈ range 5, ∀ b ∈ range 10, 100*a+120*b ≤ 1148 → 2 ≤ a+b →
      6*(2*a.choose 2 + a*b) + units a b + liftUnits a b ≤
        6*(a + 3*(a+b-2) + 7*a.choose 4 + (if a = 4 ∧ 6 ≤ b then 1 else 0)) := by
  decide +kernel

theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + extraAt N p / 6 + liftAt N p / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by
  by_cases h : (start N p).card < 5 ∧ 2 ≤ (start N p).card + more N p
  · have hb := budget hp
    have ho := (Article169.A92N06.Extra.occupancy hn hp)
    have ht := extra_units (start N p).card (mem_range.mpr h.1) (more N p)
      (mem_range.mpr (by omega)) hb h.2
    have hw : p ∉ wing N Y := by
      intro hw
      have hh : marksAt N p Y = 1 := (mem_filter.mp hw).2
      omega
    have hx : (start N p).card + more N p - 2 ≤ Anchor90.excess N p :=
      Nat.sub_le_sub_right ho _
    have hr := (Nat.cast_le (α:=ℝ)).mpr ht
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
      Nat.cast_one,Nat.cast_zero] at hr
    unfold pairAt extraAt liftAt hit
    rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1)]
    linarith only [hr,Nat.cast_le (α:=ℝ) |>.mpr hx]
  · have hz : liftUnits (start N p).card (more N p) = 0 := by
      unfold liftUnits
      split_ifs <;> simp only [Nat.mul_eq_zero] <;> omega
    rw [liftAt,hz,Nat.cast_zero,zero_div,add_zero]
    exact row hn hp

#print axioms lift_nn
#print axioms multi_row

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11) + ((wing N Y).card:ℝ) + cross N / 6 + liftSum N / 6 ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved cross crowded liftSum
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have hm : ∑ p ∈ V20.survivors N, B90N08.crossAt N p ≤
      ∑ p ∈ V20.survivors N, (units (start N p).card (more N p):ℝ) := by
    refine sum_le_sum fun p _ => Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 ?_))
    rw [more,sum_range_succ]
    exact Nat.le_add_right _ _
  have heq : ∑ p ∈ V20.survivors N, pairAt N p = A90N08.pairs N + BQ16.cross N 0 11 := by
    rw [A90N08.pair_eq,BQ16.cross,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold pairAt more
    rw [sum_range_succ,Nat.cast_add,mul_add,← add_assoc]
    rfl
  rw [heq] at h
  unfold extraAt at h
  exact le_trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hm (by norm_num))) le_rfl) h

#print axioms combined
#print axioms crowded_le
end Article169.Union92
