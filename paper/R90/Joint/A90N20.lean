import C89N08
import B89N20
import Fine89
import Tight89

/- R90 / task 20. Old roughness and a localized second factorial moment.
All weights below are applied to the same complement. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A90N20
open Finset Real
open V04 (size)
open C89N03 (M T)
variable {N p : ℕ}

def marks (N p : ℕ) := (N-p).primeFactors.filter fun q => size N q < 1/3
def m (N p : ℕ) := (marks N p).card

/-- Return every paid mark on counted rows and all excess above two on the others. -/
def back (N p : ℕ) : ℝ :=
  if Two (N-p) then (m N p : ℝ) else ((m N p - 2 : ℕ) : ℝ)
def saved (N : ℕ) := ∑ p ∈ Base57.clean N, back N p

theorem saved_nn (N : ℕ) : 0 ≤ saved N := by
  exact sum_nonneg fun p _ => by unfold back; split <;> positivity

theorem row (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    2 + back N p = 2 * (if Two (N-p) then (1:ℝ) else 0) +
      (m N p:ℝ) + (if ¬ Two (N-p) ∧ m N p < 2 then (1:ℝ) else 0) := by
  unfold back
  by_cases h : Two (N-p)
  · simp [h]
  by_cases hf : m N p < 2
  · have he : m N p = 1 := (C89N03.T_ranks hn (mem_filter.mpr ⟨hp,h,hf⟩)).2
    norm_num [h,he]
  simp only [ite_eq_right h, ite_eq_right (show ¬ (¬ Two (N-p) ∧ m N p < 2) from fun a => hf a.2),
    Nat.cast_sub (not_lt.mp hf)]
  push_cast
  ring

theorem clean (hn : threshold ≤ N) :
    2 * ((Base57.clean N).card:ℝ) + saved N ≤ 2 * (D12 N:ℝ) + M N + ((T N).card:ℝ) := by
  have h := sum_congr (s₁:=Base57.clean N) rfl (fun p hp => row hn hp)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm _ (2:ℝ), sum_add_distrib,
    sum_add_distrib, ← mul_sum, sum_boole, sum_boole] at h
  have hd : (((Base57.clean N).filter fun p => Two (N-p)).card:ℝ) ≤ (D12 N:ℝ) := by
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro p hp
    obtain ⟨hc, ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hc).2).1, ht⟩
  have hm : (∑ p ∈ Base57.clean N, (m N p:ℝ)) ≤ M N :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _
  exact h.le.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) hm) le_rfl)

theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) + saved N ≤
      2 * (D12 N:ℝ) + M N + ((T N).card:ℝ) + 2 * H N / 10^107 := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hrem : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hv, hc⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun h => hc (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hpr, h⟩⟩)
  have herr : ((V20.survivors N \ Base57.clean N).card : ℝ) ≤ H N / 10^107 :=
    (Nat.cast_le.mpr (card_le_card hrem)).trans (Exceptions.removed_card hn)
  have hcard : ((V20.survivors N \ Base57.clean N).card : ℝ) +
      ((Base57.clean N).card : ℝ) = ((V20.survivors N).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  linarith only [hcard, herr, clean hn]

/-- Cost of the ordered triple including the exact T slack. -/
def surplus (N : ℕ) :=
  (8.001617522 * 0.574109394762 + 1/10^99) * H N - ((T N).card:ℝ)

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N :=
  sub_nonneg.mpr (Shift89.bounded hn he (D89N04.region_count_grid hn))

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.713986464858148740117 * H N + 3.010888361191605 * (H N / log N) +
      (saved N + surplus N) / 2 < (D12 N:ℝ) := by
  unfold surplus
  linarith only [weighted hn,D89N01.joint hn he,P13.hpos (above hn)]

theorem reach (hn : threshold ≤ N) (he : Even N)
    (h : 0.172027070283702519766 * H N ≤ saved N + surplus N) :
    0.80 * H N < (D12 N:ℝ) := by
  linarith only [chen hn he,h,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms weighted
#print axioms chen
#print axioms reach

section Split
open C86N05 (strip rem)
open C89N04 (S mem_S)
open A88N05 (region abovePrimes partners survivors outputs)
open Shift89 (third restrict)
open private Article169.C89N04.ys Article169.C89N04.count Article169.C89N04.row
  Article169.C89N04.row_nonneg from C89N04
open private Article169.D89N04.node Article169.D89N04.X Article169.D89N04.price
  Article169.D89N04.cell_bound from D89N04
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15

/-- Split products, not representations, so the two region volumes add exactly. -/
def early (N : ℕ) := (S N).filter fun m =>
  ∃ r s, r ∈ primes N ∧ s ∈ primes N ∧ 100/1149 ≤ size N r ∧ size N r < 1/6 ∧
    1/3 ≤ size N s ∧ size N r + 2 * size N s < 1 ∧ r*s = m
def late (N : ℕ) := S N \ early N

theorem late_rough (hn : threshold ≤ N) : B89N05.Flex.Rough (late N) N := by
  intro m hm
  obtain ⟨hS,hout⟩ := mem_sdiff.mp hm
  obtain ⟨r,s,hr,hs,ha,_,hc,hd,_,rfl⟩ := mem_S.mp hS
  have hb : 1/6 ≤ size N r := le_of_not_gt fun h =>
    hout (mem_filter.mpr ⟨hS,r,s,hr,hs,ha,h,hc,hd,rfl⟩)
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  refine ⟨pr.one_lt.trans_le (Nat.le_mul_of_pos_right _ ps.pos),?_⟩
  intro q hq
  have pq := Nat.prime_of_mem_primeFactors hq
  have ht : 0.166666 ≤ size N q := by
    rcases pq.dvd_mul.mp (Nat.mem_primeFactors.mp hq).2.1 with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq pq pr).mp h]
      linarith only [hb]
    rw [(Nat.prime_dvd_prime_iff_eq pq ps).mp h]
    linarith only [hc]
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  rw [← log_le_log_iff (rpow_pos_of_pos (zero_lt_one.trans hN) _)
    (Nat.cast_pos.mpr pq.pos),log_rpow (zero_lt_one.trans hN)]
  exact (le_div_iff₀ (log_pos hN)).mp ht

theorem volume_split (N : ℕ) :
    ((region (late N) (third N) N).card:ℝ) + ((region (early N) (third N) N).card:ℝ) =
    ((region (S N) (third N) N).card:ℝ) := by
  have hs : early N ⊆ S N := filter_subset _ _
  have heq (A : Finset ℕ) : (region A (third N) N).card =
      ∑ u ∈ A, (partners (third N) N u).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [← Nat.cast_add,heq,heq,heq]
  exact congrArg (fun x : ℕ => (x:ℝ)) (sum_sdiff hs)

theorem cover (hn : threshold ≤ N) :
    T N ⊆ outputs (restrict (early N) N) (third N) N ∪
      (survivors (late N) (third N) N).image (rem N) := by
  intro p hp
  obtain ⟨h,hp'⟩ := mem_filter.mp (Shift89.embedded hn hp)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hprod⟩ := mem_filter.mp hx
  obtain ⟨hx,ht⟩ := mem_product.mp hx
  obtain ⟨hs,htag⟩ := mem_filter.mp hx
  obtain ⟨hs,hw⟩ := mem_inter.mp hs
  by_cases he : x.1 ∈ early N
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨x,
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨he,hw⟩,htag⟩,ht⟩,
        hprod⟩,rfl⟩,hp'⟩)
  exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hs,he⟩,ht⟩,hprod⟩,hp'⟩,rfl⟩)

theorem switched (hn : threshold ≤ N) (he : Even N) :
    ((T N).card:ℝ) ≤
      (8.000033196 * CN N/log N) * (region (S N) (third N) N).card +
      (0.001584326 * CN N/log N) * (region (early N) (third N) N).card + 2 * (H N / 10^99) := by
  have hl : ∀ t ∈ third N, 0.166666 * log N ≤ log t := by
    intro t ht
    have hN := (show (1:ℝ) < N by exact_mod_cast (above hn))
    have h := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) (mem_filter.mp ht).2.2
    rw [log_rpow (zero_lt_one.trans hN)] at h
    linarith only [h,log_pos hN]
  have hi := B89N05.Flex.switch_pairs_rough _ _ hn he (Shift89.third_band hn) (late_rough hn) hl
  have lo := Shift89.output_cap hn he (S:=early N) (Subset.refl _)
  have hs := (card_le_card (cover hn)).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hs
  rw [Nat.cast_add] at hh
  rw [← volume_split]
  exact hh.trans ((add_le_add lo hi).trans_eq (by ring))

local notation "node" => Article169.D89N04.node
local notation "price" => Article169.D89N04.price
set_option maxHeartbeats 60000000 in
theorem prefix_sum : A88N15.accumulate price 9150 = 361616547483 := by decide +kernel
private lemma reduction (N : ℕ) :
    ((region (early N) (abovePrimes N (1/3)) N).card : ℝ) ≤
      ∑ r ∈ strip N (100/1149) (1/6), Article169.C89N04.row N r := by
  have heq : (region (early N) (abovePrimes N (1/3)) N).card =
      ∑ m ∈ early N, (partners (abovePrimes N (1/3)) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  let T := (strip N (100/1149) (1/6)).sigma (Article169.C89N04.ys N)
  have hsub : early N ⊆ T.image C86N05.mulPair := by
    intro m hm
    obtain ⟨r,s,hr,hs,ha,hb,hc,hd,rfl⟩ := (mem_filter.mp hm).2
    refine mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_filter.mpr ⟨hr,ha,hb.le⟩
    · exact mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hd]⟩
  change (∑ m ∈ early N, Article169.C89N04.count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := Article169.C89N04.count N)
    (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold T
  rw [sum_sigma]
  exact le_rfl

private lemma grid_cover (N : ℕ) :
    ∑ r ∈ strip N (100/1149) (1/6), Article169.C89N04.row N r ≤
      ∑ i ∈ range 9150, ∑ r ∈ strip N (node i) (node (i+1)), Article169.C89N04.row N r := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (Article169.C89N04.row_nonneg N)
    node (strip N) hsub 9150 (by decide)
  rw [show node 0 = 100/1149 by norm_num [Article169.D89N04.node,Article169.D89N04.X],
      show node 9150 = 1/6 by norm_num [Article169.D89N04.node,Article169.D89N04.X]] at h
  exact h

theorem early_volume (hn : threshold ≤ N) :
    ((region (early N) (abovePrimes N (1/3)) N).card : ℝ) ≤
      0.361616547483 * (N:ℝ) / log N := by
  refine ((reduction N).trans (grid_cover N)).trans ?_
  have h := sum_le_sum (s := range 9150) fun i hi => Article169.D89N04.cell_bound hn ((mem_range.mp hi).trans (by decide : 9150 < 28300))
  rw [← sum_mul,← sum_div,Article169.A88N15.sum_acc,prefix_sum] at h
  refine h.trans_eq ?_
  norm_num
  ring


theorem triple_bound (hn : threshold ≤ N) (he : Even N) :
    ((T N).card:ℝ) ≤ (8.000033196 * 0.574109394762 + 0.001584326 * 0.361616547483 +
      2/10^99) * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine (switched hn he).trans ?_
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (D89N04.region_count_grid hn) (by positivity))
    (mul_le_mul_of_nonneg_left (early_volume hn) (by positivity))) le_rfl).trans_eq ?_
  unfold H
  ring

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.714154793829527814594 * H N + saved N / 2 + 3.010888361191605 * (H N / log N) <
      (D12 N:ℝ) := by
  linarith only [weighted hn,D89N01.joint hn he,triple_bound hn he,P13.hpos (above hn)]

theorem unconditional (hn : threshold ≤ N) (he : Even N) :
    0.714154793829527814594 * H N < (D12 N:ℝ) := by
  linarith only [improved hn he,saved_nn N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms prefix_sum
#print axioms early_volume
#print axioms triple_bound
#print axioms improved
#print axioms unconditional
end Split

theorem log_cut :
    log ((1-0.4776976711783026387)/0.4776976711783026387) ≤ 0.0892685489015968601 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4776976711783026387) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800359 * H N + saved N/2 < (D 0.914599925786236 N:ℝ) := by
  have h := improved hn he
  rw [P01.split 0.914599925786236,Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.914599925786236) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) log_cut
  have hp := P13.hpos (above hn)
  linarith only [h,h',hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.914599925786236 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,saved_nn N,P13.hpos (above hn)]

theorem one_plus_1p914599925786236 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.914599925786236 N := by
  rw [← Nero.e] at hn
  apply Chen89.standard (c:=0.000003439258) hn (by norm_num)
  linarith only [count hn he,saved_nn N,P13.hpos (above hn)]

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p914599925786236

section Pair
open A81N07 (stage)
open Base60 (b)
open C86N08 (stagePairs singles)
open B89N12 (triples)
open private Article169.B89N12.triples_le from B89N12

/-- The second component is the cost per cubic in fifths. -/
def options : Finset (ℕ × ℕ) := {(1,10),(2,5),(3,3),(9,0)}
private theorem table : ∀ o ∈ options, ∀ x ∈ range 10,
    10 * x.choose 2 + 10 * min x o.1 ≤
    5 * x + 5 * min x o.1 * x + o.2 * x.choose 3 := by decide +kernel

/-- The part of the old second moment crossing the side band with the
other marks. The same side mark on T offsets its first-moment payment. -/
def sample (N : ℕ) := stage N ∩ Base57.clean N
def mixed (N k : ℕ) := ∑ p ∈ sample N, (min (b N p) k : ℕ) *
    ((m N p:ℝ) - b N p + (if p ∈ T N then (1:ℝ) else 0))

theorem back_nn (N p : ℕ) : 0 ≤ back N p := by unfold back; split <;> positivity

theorem pair_row (hn : threshold ≤ N) (hp : p ∈ sample N) {o : ℕ × ℕ}
    (ho : o ∈ options) :
    2 * ((b N p).choose 2:ℝ) + (min (b N p) o.1 : ℕ) *
       ((m N p:ℝ) - b N p + (if p ∈ T N then (1:ℝ) else 0)) ≤
    o.1 * back N p + (b N p:ℝ) + (o.2:ℝ) / 5 * (b N p).choose 3 := by
  obtain ⟨hs,hc⟩ := mem_inter.mp hp
  have hv : p ∈ V20.survivors N := (mem_inter.mp hc).1
  have hb := B89N20.support hn hv
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (table o ho (b N p) (mem_range.mpr (by omega)))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at ht
  have hr : (m N p:ℝ) + (if p ∈ T N then (1:ℝ) else 0) ≤ 2 + back N p := by
    have hh := row hn hc
    have heq : p ∈ T N ↔ ¬ Two (N-p) ∧ m N p < 2 :=
      ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hc,h⟩⟩
    rw [hh]
    by_cases h : p ∈ T N
    · rw [ite_eq_left h,ite_eq_left (heq.mp h)]
      split <;> linarith
    rw [ite_eq_right h,ite_eq_right (mt heq.mpr h)]
    split <;> linarith
  have h1 := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (min (b N p) o.1))
  have h2 := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (min_le_right (b N p) o.1)) (back_nn N p)
  linarith only [ht,h1,h2]

private theorem small_error (hn : threshold ≤ N) :
    stagePairs N ≤ (∑ p ∈ sample N, ((b N p).choose 2:ℝ)) + 36 * (H N/10^107) := by
  have hs : sample N ⊆ stage N := inter_subset_left
  have hr : stage N \ sample N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨ht,hout⟩ := mem_sdiff.mp hp
    have hv : p ∈ V20.survivors N := (mem_filter.mp ht).1
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun h => hout (mem_inter.mpr ⟨ht,mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨hpr,h⟩⟩⟩)
  have he := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hr)).trans (Exceptions.removed_card hn)
  have ht : (∑ p ∈ stage N \ sample N, ((b N p).choose 2:ℝ)) ≤
      ∑ _p ∈ stage N \ sample N, (36:ℝ) := by
    refine sum_le_sum fun p hp => ?_
    have hb := B89N20.support hn (mem_filter.mp (mem_sdiff.mp hp).1).1
    have h : ∀ i ∈ range 10, i.choose 2 ≤ 36 := by decide +kernel
    exact_mod_cast h (b N p) (mem_range.mpr (by omega))
  rw [sum_const,nsmul_eq_mul] at ht
  have heq := sum_sdiff hs (f:=fun p => ((b N p).choose 2:ℝ))
  unfold stagePairs
  linarith only [ht,he,heq]

/-- Moment certificate with the observed pairs, singles, triple overlaps
and the mixed incidence measured on exactly the same stage. -/
theorem moments (hn : threshold ≤ N) {o : ℕ × ℕ} (ho : o ∈ options) :
    2 * stagePairs N + mixed N o.1 ≤
    o.1 * saved N + singles N + (o.2:ℝ)/5 * triples N + 72 * (H N/10^107) := by
  have h := sum_le_sum (s:=sample N) fun p hp => pair_row hn hp ho
  simp only [sum_add_distrib,← mul_sum] at h
  have hb : (∑ p ∈ sample N, back N p) ≤ saved N :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => back_nn N p)
  have h1 : (∑ p ∈ sample N, (b N p:ℝ)) ≤ singles N :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.cast_nonneg _)
  have h3 : (∑ p ∈ sample N, ((b N p).choose 3:ℝ)) ≤ triples N :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.cast_nonneg _)
  unfold mixed
  linarith only [h,small_error hn,h1,
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) o.1),
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (o.2:ℝ)/5)]

theorem menu (hn : threshold ≤ N) (he : Even N) {o : ℕ × ℕ} (ho : o ∈ options) :
    mixed N o.1 ≤ o.1 * saved N +
      (2.413710496855056 + (o.2:ℝ)/5 * 0.072005) * H N := by
  have h3 := mul_le_mul_of_nonneg_left (Article169.B89N12.triples_le hn he)
    (by positivity : 0 ≤ (o.2:ℝ)/5)
  linarith only [moments hn ho,h3,B89N20.singles hn he,C86N08.stage_lower hn he,P13.hpos (above hn)]

def pairGain (N : ℕ) : ℝ := max 0 (max (mixed N 1 - 2.557720496855056 * H N)
  (max ((mixed N 2 - 2.485715496855056 * H N)/2)
    (max ((mixed N 3 - 2.456913496855056 * H N)/3)
         ((mixed N 9 - 2.413710496855056 * H N)/9))))

theorem credited (hn : threshold ≤ N) (he : Even N) : pairGain N ≤ saved N := by
  have h1 := menu hn he (o:=(1,10)) (by decide)
  have h2 := menu hn he (o:=(2,5)) (by decide)
  have h3 := menu hn he (o:=(3,3)) (by decide)
  have h9 := menu hn he (o:=(9,0)) (by decide)
  norm_num at h1 h2 h3 h9
  exact max_le (saved_nn N) (max_le (by linarith only [h1])
    (max_le (by linarith only [h2]) (max_le (by linarith only [h3]) (by linarith only [h9]))))

theorem pair_chen (hn : threshold ≤ N) (he : Even N) :
    0.714154793829527814594 * H N + pairGain N / 2 < (D12 N:ℝ) := by
  linarith only [improved hn he,credited hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms moments
#print axioms menu
#print axioms pair_chen
end Pair

section BandLP
/-- Three bands below one third. The first cut can be moved down to
0.1195 to match the old labels. The third band is selected from the
complement of the first one inside the mark set. -/
def start (N p : ℕ) (a : ℝ) := (marks N p).filter fun q => size N q < a
def rest (N p : ℕ) (a : ℝ) := marks N p \ start N p a
def tail (N p : ℕ) (a d : ℝ) := (rest N p a).filter fun q => d ≤ size N q

theorem support (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) {a : ℝ} (ha : 0.1195 ≤ a) :
    87 * (start N p a).card + 119 * (rest N p a).card ≤ 1000 := by
  obtain ⟨hv,he⟩ := mem_inter.mp hp
  have hr := (mem_filter.mp hv).2
  obtain ⟨_,hpn,_,_,_⟩ := Exceptions.conditions he hr
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hu : (∑ q ∈ marks N p, size N q) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q hq _ => le_trans (by norm_num : (0:ℝ) ≤ 100/1149) (hr.2 q hq))).trans ?_
    refine (BG19.clean_sizes hp).2.le.trans ?_
    rw [size,div_le_one hL]
    exact log_le_log (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpn)) (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hs : start N p a ⊆ marks N p := filter_subset _ _
  have h1 : (∑ _q ∈ start N p a, (0.087:ℝ)) ≤ ∑ q ∈ start N p a, size N q :=
    sum_le_sum fun q hq => le_trans (by norm_num : (0.087:ℝ) ≤ 100/1149)
      (hr.2 q (mem_filter.mp (mem_filter.mp hq).1).1)
  have h2 : (∑ _q ∈ rest N p a, (0.119:ℝ)) ≤ ∑ q ∈ rest N p a, size N q := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq,hnot⟩ := mem_sdiff.mp hq
    exact le_trans (by linarith only [ha] : (0.119:ℝ) ≤ a)
      (le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hq,h⟩))
  have eq : (∑ q ∈ rest N p a, size N q) + (∑ q ∈ start N p a, size N q) =
      ∑ q ∈ marks N p, size N q := sum_sdiff hs
  rw [sum_const,nsmul_eq_mul] at h1 h2
  exact_mod_cast (show 87 * ((start N p a).card:ℝ) + 119 * ((rest N p a).card:ℝ) ≤ 1000 by
    linarith only [h1,h2,hu,eq])

/-- With x first marks, y remaining marks and l late marks among the y,
the extra pair coefficient counts ordered first-first and first-middle
pairs. The second switch is used only at two marks and no first mark. -/
def plus (x y l t : ℕ) := 6 * (l + 2 * x.choose 2 + x * (y-l) + t*x)
def minus (x y l t : ℕ) := 6 * (x + t*l + if x=0 ∧ y=2 then l else 0) + 7 * x.choose 3
def paid (x y t : ℕ) := if x+y < 2 ∧ t=0 then x+y else x+y-2

set_option maxHeartbeats 30000000 in
theorem cert : ∀ x ∈ range 12, ∀ y ∈ range 9, 87*x + 119*y ≤ 1000 →
    ∀ l ∈ range (y+1), ∀ t ∈ range 2, (t=1 → x+y=1) →
      plus x y l t ≤ minus x y l t + 20 * paid x y t := by decide +kernel

def flag (N p : ℕ) : ℕ := if p ∈ T N then 1 else 0
def profit (N p : ℕ) (a d : ℝ) : ℝ :=
  let x := (start N p a).card
  let y := (rest N p a).card
  let l := (tail N p a d).card
  (plus x y l (flag N p):ℝ) - minus x y l (flag N p)

theorem lp_row (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) {a : ℝ} (ha : 0.1195 ≤ a)
    (d : ℝ) : profit N p a d ≤ 20 * back N p := by
  let x := (start N p a).card
  let y := (rest N p a).card
  let l := (tail N p a d).card
  have heq : x + y = m N p := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card (show start N p a ⊆ marks N p from filter_subset _ _)
  have hs : 87*x + 119*y ≤ 1000 := support hn hp ha
  have hl : l ≤ y := card_le_card (filter_subset _ _)
  have ht : flag N p < 2 := by unfold flag; split <;> decide
  have ht1 : flag N p = 1 → x+y=1 := by
    intro h
    have hm : p ∈ T N := by by_contra h0; simp [flag,h0] at h
    exact heq.trans (C89N03.T_ranks hn hm).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (cert x (mem_range.mpr (by omega))
    y (mem_range.mpr (by omega)) hs l (mem_range.mpr (by omega)) (flag N p) (mem_range.mpr ht) ht1)
  have hb : (paid x y (flag N p):ℝ) ≤ back N p := by
    unfold paid back
    rw [heq]
    split
    next hh =>
      have ht : Two (N-p) := by
        by_contra hno
        have ht' : p ∈ T N := mem_filter.mpr ⟨hp,hno,hh.1⟩
        have h0 := hh.2
        simp [flag,ht'] at h0
      rw [ite_eq_left ht]
    split
    · exact Nat.cast_le.mpr (Nat.sub_le _ _)
    exact le_rfl
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  change (plus x y l (flag N p):ℝ) - minus x y l (flag N p) ≤ _
  linarith only [h,hb]

def bandGain (N : ℕ) (a d : ℝ) := ∑ p ∈ Base57.clean N, profit N p a d

theorem band_le (hn : threshold ≤ N) {a : ℝ} (ha : 0.1195 ≤ a) (d : ℝ) :
    bandGain N a d ≤ 20 * saved N := by
  unfold saved
  rw [mul_sum]
  exact sum_le_sum fun p hp => lp_row hn hp ha d

def jointGain (N : ℕ) := max (pairGain N)
    (max (bandGain N 0.12 0.28 / 20) (bandGain N 0.1195 0.2945 / 20))

theorem joint_le (hn : threshold ≤ N) (he : Even N) : jointGain N ≤ saved N :=
  max_le (credited hn he) (max_le
    (by linarith only [band_le hn (by norm_num : (0.1195:ℝ) ≤ 0.12) 0.28])
    (by linarith only [band_le hn (le_refl (0.1195:ℝ)) 0.2945]))

theorem lp_chen (hn : threshold ≤ N) (he : Even N) :
    0.714154793829527814594 * H N + jointGain N/2 < (D12 N:ℝ) := by
  linarith only [improved hn he,joint_le hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem lp_target (hn : threshold ≤ N) (he : Even N)
    (h : 0.171690412340944370812 * H N ≤ jointGain N) : 0.80 * H N < (D12 N:ℝ) := by
  linarith only [lp_chen hn he,h]

#print axioms cert
#print axioms lp_row
#print axioms lp_chen
#print axioms lp_target
end BandLP

/-- The triple slack can be added to the mark return because the latter
was proved before replacing the cardinal of T by its upper bound. -/
def unusedSwitch (N : ℕ) :=
  (8.000033196 * 0.574109394762 + 0.001584326 * 0.361616547483 + 2/10^99) * H N -
    ((T N).card:ℝ)

theorem unused_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ unusedSwitch N :=
  sub_nonneg.mpr (triple_bound hn he)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    0.714154793829527814594 * H N + (saved N + unusedSwitch N)/2 +
      3.010888361191605 * (H N / log N) < (D12 N:ℝ) := by
  unfold unusedSwitch
  linarith only [weighted hn,D89N01.joint hn he,P13.hpos (above hn)]

theorem target80 (hn : threshold ≤ N) (he : Even N)
    (h : 0.171690412340944370812 * H N ≤ jointGain N + unusedSwitch N) :
    0.80 * H N < (D12 N:ℝ) := by
  linarith only [combined hn he,joint_le hn he,h,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

def balance170 (N : ℕ) :=
  0.714151354571527814594 * H N + (jointGain N + unusedSwitch N)/2 -
    (B b170 N:ℝ)

theorem gap_floor (hn : threshold ≤ N) (he : Even N) :
    balance170 N < Close86.gap N := by
  have h := combined hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold balance170 Close86.gap
  linarith only [h,joint_le hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Either sufficient estimate may be used separately at each even N. -/
def criterion (N : ℕ) : Prop :=
  0 ≤ balance170 N ∨ 0.560180003885486861 * H N ≤ Tight89.receipts N

theorem point (hn : threshold ≤ N) (he : Even N) (h : criterion N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < Close86.gap N
  rcases h with h | h
  · exact h.trans_lt (gap_floor hn he)
  linarith only [Tight89.refund hn he,h]

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → criterion N) : Statement312 :=
  fun N he hn => point hn he (h N he hn)

theorem at_target (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : criterion N) : GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (point hn he h)

#print axioms combined
#print axioms target80
#print axioms gap_floor
#print axioms printed
#print axioms at_target

namespace Cut08
/- A second, independent LP certificate at z=.08. The switch is confined
to triples. The finite support tests are part of the weight definition. -/
def pos (x y u : ℕ) := 918 + 360*x.choose 2 + 183*x*y + 177*x*u + 6*y.choose 2
def neg (x y u v : ℕ) :=
  639*x + 462*y + 456*u + 279*v + 333*x.choose 3 + 20*x.choose 2*y

set_option maxHeartbeats 70000000 in
theorem table : ∀ x ∈ range 13, ∀ y ∈ range 9, ∀ u ∈ range 5,
    ∀ v ∈ range 4, ∀ w ∈ range 3, 6*x + 9*y + 15*u + 21*v + 25*w < 75 →
    (x+y+u+v+w ≤ 2 → pos x y u ≤ neg x y u v + 918) ∧
    (4 ≤ x+y+u+v+w → pos x y u ≤ neg x y u v) := by decide +kernel

def bin (N r : ℕ) (a b : ℝ) :=
  (r.primeFactorsList.filter fun q => decide (a ≤ size N q ∧ size N q < b)).length

def value (N r : ℕ) : ℝ :=
  let x := bin N r 0.08 0.12
  let y := bin N r 0.12 0.2
  let u := bin N r 0.2 0.28
  let v := bin N r 0.28 (1/3)
  let w := bin N r (1/3) 1
  if 1 < r ∧ x+y+u+v+w = r.primeFactorsList.length ∧
      6*x + 9*y + 15*u + 21*v + 25*w < 75 then
    (pos x y u:ℝ) - neg x y u v else 0

def charge (N r : ℕ) : ℝ :=
  if r.primeFactorsList.length = 3 then max 0 (value N r) else 0

theorem pointwise (N r : ℕ) :
    value N r - charge N r ≤ if Two r then (918:ℝ) else 0 := by
  unfold charge
  by_cases ht : r.primeFactorsList.length = 3
  · rw [ite_eq_left ht]
    have hh := le_max_right (0:ℝ) (value N r)
    split <;> linarith only [hh]
  rw [ite_eq_right ht,sub_zero]
  unfold value
  dsimp only
  generalize bin N r 0.08 0.12 = x
  generalize bin N r 0.12 0.2 = y
  generalize bin N r 0.2 0.28 = u
  generalize bin N r 0.28 (1/3) = v
  generalize bin N r (1/3) 1 = w
  split
  next h =>
    obtain ⟨hr,he,hc⟩ := h
    have hx := table x (mem_range.mpr (by omega)) y (mem_range.mpr (by omega))
      u (mem_range.mpr (by omega)) v (mem_range.mpr (by omega)) w (mem_range.mpr (by omega)) hc
    by_cases hl : r.primeFactorsList.length ≤ 2
    · rw [ite_eq_left (C89N08.short_two hr hl)]
      have hn := Nat.cast_le (α:=ℝ) |>.mpr (hx.1 (by omega))
      push_cast at hn
      linarith only [hn]
    have hn := Nat.cast_le (α:=ℝ) |>.mpr (hx.2 (by omega))
    split <;> linarith only [hn]
  split <;> norm_num

def linear (N : ℕ) := ∑ p ∈ primes N, value N (N-p)
def switched (N : ℕ) := ∑ p ∈ primes N, charge N (N-p)

theorem transfer (N : ℕ) : linear N - switched N ≤ 918 * (D12 N:ℝ) := by
  unfold linear switched D12
  rw [← sum_sub_distrib]
  have h := sum_le_sum (s:=primes N) fun p _ => pointwise N (N-p)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (918:ℝ)] at h
  exact h

theorem sufficient (N : ℕ) (h : 734.4 * H N < linear N - switched N) :
    0.80 * H N < (D12 N:ℝ) := by linarith only [h,transfer N]

#print axioms table
#print axioms transfer
#print axioms sufficient
end Cut08
end Article169.A90N20
