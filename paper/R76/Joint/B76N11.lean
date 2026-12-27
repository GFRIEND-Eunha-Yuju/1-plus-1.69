import Positive76
import A76N11
import R70A15
import Next75A17

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
open scoped Classical
namespace Article169.B76N11
open Finset Filter Sift Anchor57 Charge55 R70A01 Panel74
open private Article169.BP03.shape from Route59.P03
open private Article169.R70A01.unique Article169.R70A01.primes from R70A01
open private Article169.Side75A11.ramp_sum from Side75A11
open private Article169.R70A15.budget from R70A15
variable {N p : ℕ} {x : ℕ × ℕ}

def window (N : ℕ) := (panel N).filter fun x ↦ 0.1345 ≤ V04.size N x.2
def pool (N : ℕ) := (window N).biUnion (BP03.orderedHits N)
def isolated (N : ℕ) := (V20.survivors N).filter fun p ↦
    (start N p).card = 1 ∧ Base60.b N p = 0

theorem isolate (N : ℕ) : pool N ⊆ isolated N := by
  intro p hp
  obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hp
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  have hv : p ∈ V20.survivors N :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hh).1).1).1
  obtain ⟨hf,ha⟩ := Article169.BP03.shape (mem_filter.mp hm).1 hh
  refine mem_filter.mpr ⟨hv, by rw [ha,card_singleton], ?_⟩
  rw [BQ01.card hv,card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_
  have hu := mem_sdiff.mp (mem_filter.mp hq).1
  have hn : N-p ≠ 0 := (zero_lt_one.trans (mem_filter.mp hv).2.1).ne'
  have hq' : q ∈ (N-p).primeFactorsList :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mp
      (Nat.mem_primeFactors.mpr ⟨BD05.early_prime N q hu.1,(mem_filter.mp hq).2,hn⟩)
  rw [hf] at hq'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq'
  have hs : x.2 ≤ q := by
    rcases hq' with h|h|h
    · exact (hu.2 (h.symm ▸ hr)).elim
    · exact h.ge
    · exact (mem_filter.mp hh).2.le.trans h.ge
  have hpos : (0:ℝ) < x.2 := by
    exact_mod_cast (Article169.R70A01.primes (mem_filter.mp hm).1).2.1.pos
  exact (BQ03.off_size hq).not_ge (hl.trans (div_le_div_of_nonneg_right
    (Real.log_le_log hpos (by exact_mod_cast hs)) (Real.log_natCast_nonneg N)))

theorem count_le (N : ℕ) :
    (∑ x ∈ window N, BP03.orderedActual N x) ≤ ((isolated N).card : ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(window N) : Set (ℕ × ℕ)) (BP03.orderedHits N) := by
    intro x hx y hy he
    exact disjoint_left.mpr fun p hp hq ↦ he
      (Article169.R70A01.unique (mem_filter.mp hx).1 hp (mem_filter.mp hy).1 hq)
  refine le_trans (b := ((pool N).card:ℝ)) ?_ (by exact_mod_cast card_le_card (isolate N))
  rw [pool,card_biUnion hd,Nat.cast_sum]
  exact le_rfl

private theorem test : ∀ k j : Fin 12,
    2 * k.val.choose 2 + k.val*j.val + (if k.val=1 ∧ j.val=0 then 1 else 0) + k.val * (k.val - 2) * j.val ≤
    k.val + 3 * k.val.choose 3 + 2*(k.val.choose 2*j.val) + k.val*j.val.choose 2 := by
  decide +kernel

theorem moments (N : ℕ) :
    2 * (∑ p ∈ V20.survivors N, ((start N p).card.choose 2 : ℝ)) +
      Base60.mixed N + ((isolated N).card:ℝ) + BQ14.correction N ≤
    J12a.bandCount N 0 + 3 * Base58.triples N + 2 * Base60.missed N + BQ14.sideTriples N := by
  rw [← BM13.count,isolated,← sum_boole]
  simp only [Base60.mixed,Base58.triples,Base60.missed,BQ14.sideTriples,BQ14.correction,Base60.a,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hb := Article169.R70A15.budget hp
  have h := test ⟨(start N p).card,by omega⟩ ⟨Base60.b N p,by omega⟩
  dsimp only at h
  split_ifs at * <;> exact_mod_cast h

open private Article169.Next75A17.price00 Article169.Next75A17.pair01
  Article169.Next75A17.pair02 Article169.Next75A17.base Article169.Next75A17.fee
  Article169.Next75A17.tag from Next75A17

private theorem joint (N : ℕ) :
    2 * Article169.Next75A17.fee N 0 + Article169.Next75A17.fee N 1 +
      Article169.Next75A17.fee N 4 ≤ 2 * Next75A17.pairErr N := by
  simp only [Article169.Next75A17.fee,Next75A17.pairErr,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  have ha : 0 ≤ BG08.loss N (BE07.radius N) t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [ha]

private theorem first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 2.43306866168 * H N + 3 * totalErr N := by
  have hc : (0:ℝ) ≤ (BE15.budget 0:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ BE15.budget 0)
  have ht : (12.90233953981291:ℝ) * (BE15.budget 0:ℝ) ≤ 2.43306866168 := by
    have h : (1290233953981291:ℚ)/10^14 * BE15.budget 0 ≤ 243306866168/10^11 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at r
    linarith only [r]
  refine (Integrated56.price hn he (by decide : 0 < 16)).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_right (R71A10.scale_sharp hn he) hc).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ht (P13.hpos (above hn)).le

theorem explicit (hn : threshold ≤ N) (he : Even N) :
    ((isolated N).card:ℝ) + BQ14.correction N + 0.713465840615 * (H N / Real.log N) ≤
      1.859218504545 * H N + 15.00000000000003 * totalErr N := by
  have h := moments N
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have h0 := Article169.Next75A17.price00 hn he
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2 : ℝ)) by rfl] at h0
  have h1 := Article169.Next75A17.pair01 hn he
  have h2 := Article169.Next75A17.pair02 hn he
  unfold Article169.Next75A17.base at h1 h2
  rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ (by norm_num : (0:ℝ) < 12.9023388)] at h1 h2
  have hu := Next75A17.pure_bounds hn he
  have ht := (le_max_right _ _).trans (hu.1.trans hu.2)
  unfold Next75A17.cap at ht
  have he0 : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [h,first hn he,hp,h0,h1,h2,ht,he0,joint N,Next75A17.joint_error hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,BQ17.missed_sieve hn he,
    BQ17.main_missed hn he,R71A09.side_explicit hn he,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

def late (N : ℕ) := (panel N).filter fun x ↦ 0.24 < V04.size N x.2
def before (N : ℕ) := ∑ x ∈ window N with ¬ 0.24 < V04.size N x.2, BP03.orderedActual N x
def mass (N : ℕ) := ∑ x ∈ late N, residue N x * BP03.orderedActual N x
def saving (N : ℕ) (x : ℕ × ℕ) :=
  max 0 (589/1500 - V04.size N x.2) / (0.178 + V04.size N x.1)
def rebate (N : ℕ) := ∑ x ∈ late N, saving N x * BP03.orderedActual N x

private theorem pos (N r : ℕ) : 0 < 0.178 + V04.size N r := by
  have h : 0 ≤ V04.size N r :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  linarith only [h]

theorem exact_fee (hs : 0.24 ≤ V04.size N x.2) :
    residue N x + saving N x = 1 := by
  have hd := pos N x.1
  have hr : 0 ≤ V04.size N x.1 :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hm : max 0 (589/1500 - V04.size N x.2) ≤ 0.178 + V04.size N x.1 :=
    max_le hd.le (by linarith only [hr,hs])
  unfold Panel74.residue R70A01.fee BN11.price R70A04.price saving
  rw [← sub_div, sub_sub, ← Article169.Side75A11.ramp_sum,
    max_eq_right (div_nonneg (sub_nonneg.mpr hm) hd.le),
    ← add_div,sub_add_cancel,div_self hd.ne']

theorem decomposition (N : ℕ) :
    mass N + rebate N + before N = ∑ x ∈ window N, BP03.orderedActual N x := by
  have he : (window N).filter (fun x ↦ 0.24 < V04.size N x.2) = late N := by
    ext x
    simp only [window,late,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,by linarith only [h.2]⟩,h.2⟩⟩
  rw [← sum_filter_add_sum_filter_not (window N) (fun x ↦ 0.24 < V04.size N x.2)
    (BP03.orderedActual N),he,mass,rebate,← sum_add_distrib]
  apply congrArg (· + before N)
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← add_mul,exact_fee (mem_filter.mp hx).2.le,one_mul]

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    mass N + rebate N + before N + BQ14.correction N + 0.713465840615 * (H N / Real.log N) ≤
      1.859218504545 * H N + 15.00000000000003 * totalErr N := by
  rw [decomposition]
  exact (add_le_add (add_le_add (count_le N) le_rfl) le_rfl).trans (explicit hn he)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    mass N + rebate N + before N + BQ14.correction N + 0.713465840615 * (H N / Real.log N) <
      1.859218504546 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N h hn he
  change totalErr N ≤ H N / 10^149 at h
  linarith only [analytic hn he,h,P13.hpos (above hn)]

#print axioms analytic
#print axioms eventual

/-- Discount priced on ordered incidences, with no cleanliness hypothesis. -/
def through (N : ℕ) (u : ℝ) :=
  ∑ x ∈ late N with V04.size N x.2 ≤ u, BP03.orderedActual N x

theorem minimum_side (N : ℕ) (u : ℝ) :
    (max 0 (589/1500 - u) / 0.283) * through N u ≤ rebate N := by
  unfold rebate through
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ late N with V04.size N x.2 ≤ u,
    saving N x * BP03.orderedActual N x) ?_ ?_
  · refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    obtain ⟨hm,hs⟩ := mem_filter.mp hx
    have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1
    have ha := (BM19.band_size hr).2
    unfold saving
    refine le_trans (b := max 0 (589/1500 - V04.size N x.2) / 0.283) ?_ ?_
    · exact div_le_div_of_nonneg_right (max_le_max le_rfl (sub_le_sub_left hs _)) (by norm_num)
    · exact div_le_div_of_nonneg_left (le_max_left _ _) (pos N x.1) (by linarith only [ha])
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ ↦
      mul_nonneg (div_nonneg (le_max_left _ _) (pos N x.1).le) (Nat.cast_nonneg _)

theorem priced (hn : threshold ≤ N) (he : Even N) :
    mass N + 589/1698 * through N 0.2945 + before N + BQ14.correction N +
      0.713465840615 * (H N / Real.log N) ≤
      1.859218504545 * H N + 15.00000000000003 * totalErr N := by
  have h := minimum_side N 0.2945
  rw [show max 0 (589/1500 - (0.2945:ℝ)) / 0.283 = 589/1698 by norm_num] at h
  linarith only [analytic hn he,h]

theorem inclusive (hn : threshold ≤ N) (he : Even N) :
    Next75A18.tailFrom N 0.24 + rebate N +
      (∑ x ∈ window N with V04.size N x.2 < 0.24, BP03.orderedActual N x) +
      BQ14.correction N + 0.713465840615 * (H N / Real.log N) ≤
      1.859218504545 * H N + 15.00000000000003 * totalErr N := by
  let S := (panel N).filter fun x ↦ ¬ V04.size N x.2 < 0.24
  have hs : late N ⊆ S := fun x hx ↦
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.not_gt⟩
  have heq : (window N).filter (fun x ↦ ¬ V04.size N x.2 < 0.24) = S := by
    ext x
    simp only [window,S,mem_filter,not_lt]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,by linarith only [h.2]⟩,h.2⟩⟩
  have hb : rebate N ≤ ∑ x ∈ S, saving N x * BP03.orderedActual N x :=
    sum_le_sum_of_subset_of_nonneg hs fun x _ _ ↦
      mul_nonneg (div_nonneg (le_max_left _ _) (pos N x.1).le) (Nat.cast_nonneg _)
  have ht : Next75A18.tailFrom N 0.24 + rebate N ≤ ∑ x ∈ S, BP03.orderedActual N x := by
    refine (add_le_add le_rfl hb).trans ?_
    unfold Next75A18.tailFrom
    dsimp only [S]
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    rw [← add_mul,exact_fee (not_lt.mp (mem_filter.mp hx).2),one_mul]
  have hc := count_le N
  rw [← sum_filter_add_sum_filter_not (window N) (fun x ↦ V04.size N x.2 < 0.24)
    (BP03.orderedActual N),heq] at hc
  linarith only [ht,hc,explicit hn he]

#print axioms priced
#print axioms inclusive

/-- Compare with the coefficient in R66A13.tail_explicit. -/
theorem eventual_gain : ∀ᶠ N : ℕ in atTop, Even N →
    mass N + 589/1698 * through N 0.2945 + 0.000216180837 * H N <
      1.859434685383 * H N := by
  filter_upwards [eventual,eventually_ge_atTop threshold] with N h hn he
  have hb : 0 ≤ before N := sum_nonneg fun x _ ↦ Nat.cast_nonneg _
  have hp := P13.hpos (above hn)
  have hs := minimum_side N 0.2945
  rw [show max 0 (589/1500 - (0.2945:ℝ)) / 0.283 = 589/1698 by norm_num] at hs
  linarith only [h he,hs,hb,BQ14.correction_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms eventual_gain
end Article169.B76N11
