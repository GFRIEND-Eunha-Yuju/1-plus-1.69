import Pooled92
import Mixed92

/-! R93 task 11. Count the two disjoint rectangles between the outer and inner
prime-product squares. Both sieve bounds use the very same ordered pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000
open scoped Classical
namespace Article169.A93N11
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A88N05 (abovePrimes region PrimeBand survivors)
open B89N05 (composites)
open B90N20 (Data actual)
open A92N20 (repair extension)
variable {N : ℕ}

def outer (N : ℕ) := abovePrimes N 0.41175
def mid (N : ℕ) := abovePrimes N 0.41176401384
def strip (N : ℕ) := outer N \ mid N
def shell (N : ℕ) := region (outer N) (outer N) N \ region (mid N) (mid N) N
def hits (N : ℕ) (s : Finset (ℕ × ℕ)) :=
  s.filter fun x ↦ ∀ p ∈ B89N05.cutPrimes N, ¬ p ∣ N - x.1*x.2
def excess (N : ℕ) := composites N \ A90N13.inner N 0.41176401384

theorem base_eq (hn : threshold ≤ N) :
    region (outer N) (outer N) N = Product85.region N :=
  (C89N05.region_eq_band hn le_rfl).trans (A86N05.at_base hn)

theorem nested (hn : threshold ≤ N) : mid N ⊆ outer N := by
  intro p hp
  obtain ⟨hr,pr,h⟩ := mem_filter.mp hp
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  exact mem_filter.mpr ⟨hr,pr,(rpow_le_rpow_of_exponent_le hN
    (by norm_num : (0.41175:ℝ) ≤ 0.41176401384)).trans_lt h⟩

theorem split_shell (hn : threshold ≤ N) :
    shell N = region (strip N) (outer N) N ∪ region (mid N) (strip N) N ∧
    Disjoint (region (strip N) (outer N) N) (region (mid N) (strip N) N) := by
  constructor
  · ext x
    have h₁ : x.1 ∈ mid N → x.1 ∈ outer N := fun h ↦ nested hn h
    simp only [shell,strip,region,mem_sdiff,mem_filter,mem_product,mem_union]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
      by_cases h : x.1 ∈ mid N
      · exact Or.inr ⟨⟨h,hb,fun k ↦ hd ⟨⟨h,k⟩,hc⟩⟩,hc⟩
      exact Or.inl ⟨⟨⟨ha,h⟩,hb⟩,hc⟩
    · rintro (⟨⟨⟨ha,h⟩,hb⟩,hc⟩|⟨⟨ha,hb,h⟩,hc⟩)
      · exact ⟨⟨⟨ha,hb⟩,hc⟩,fun k ↦ h k.1.1⟩
      exact ⟨⟨⟨h₁ ha,hb⟩,hc⟩,fun k ↦ h k.1.2⟩
  · apply disjoint_left.mpr
    intro x hs ht
    exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hs).1).1).2
      (mem_product.mp (mem_filter.mp ht).1).1

theorem band_strip (hn : threshold ≤ N) : PrimeBand (strip N) N := by
  have h : PrimeBand (outer N) N := A88N05.band_above hn (by norm_num)
  refine ⟨fun p hp ↦ h.point p (mem_sdiff.mp hp).1,?_⟩
  intro r hr s hs t ht hrt hts
  obtain ⟨hs,ho⟩ := mem_sdiff.mp hs
  refine mem_sdiff.mpr ⟨h.between r (mem_sdiff.mp hr).1 s hs t ht hrt hts,fun hm ↦ ho ?_⟩
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.1,
    (mem_filter.mp hm).2.2.trans_le (Nat.cast_le.mpr hts)⟩

theorem volume (hn : threshold ≤ N) :
    0.00011571158 * ((N:ℝ)/log N) ≤ ((shell N).card:ℝ) ∧
    ((shell N).card:ℝ) ≤ 0.00011571828 * ((N:ℝ)/log N) := by
  have hs := nested hn
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show region (mid N) (mid N) N ⊆ region (outer N) (outer N) N from
      filter_subset_filter _ (product_subset_product hs hs)))
  rw [Nat.cast_add] at hc
  let x : ℝ := (1-0.41175)/0.41175
  let y : ℝ := (1-0.41176401384)/0.41176401384
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y]
  have hl := log_le_sub_one_of_pos (div_pos hy hx)
  have hu := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne'] at hl
  rw [log_div hx.ne' hy.ne'] at hu
  have ht : 210 / log N ≤ 210 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  rw [show 210 / log N = 120 / log N + 90 / log N by ring] at ht
  have he : y/x - 1 ≤ -0.0000578557902 := by norm_num [x,y]
  have hf : x/y - 1 ≤ 0.000057859138 := by norm_num [x,y]
  have h₁ : 0.00011571158 ≤ (2*log x - 120/log N) - (2*log y + 90/log N) := by
    linarith only [hl,he,ht]
  have h₂ : (2*log x + 90/log N) - (2*log y - 120/log N) ≤ 0.00011571828 := by
    linarith only [hu,hf,ht]
  have nn := div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)
  have lo := A86N05.band_lower hn (a:=0.41175) le_rfl (by norm_num)
  have li := A86N05.band_lower hn (a:=0.41176401384) (by norm_num) (by norm_num)
  rw [← C89N05.region_eq_band hn le_rfl] at lo
  rw [← C89N05.region_eq_band hn (by norm_num : (0.41175:ℝ) ≤ 0.41176401384)] at li
  simp only [shell,outer,mid] at hc ⊢
  dsimp only [x,y] at h₁ h₂
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ nn,hc,lo,
      C89N05.region_card hn (a:=0.41176401384) (by norm_num) (by norm_num)]
  · linarith only [mul_le_mul_of_nonneg_right h₂ nn,hc,li,
      C89N05.region_card hn (a:=0.41175) le_rfl (by norm_num)]

#print axioms volume

def L (N : ℕ) := 5.545175999999 * CN N / log N
def U (N : ℕ) := (8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N

theorem rectangle (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    L N * (region S T N).card ≤ ((hits N (region S T N)).card:ℝ) + H N / 10^241 ∧
    ((hits N (region S T N)).card:ℝ) ≤ U N * (region S T N).card + H N / 10^241 := by
  have ho : PrimeBand (outer N) N := A88N05.band_above hn (by norm_num)
  have hr := hs.trans (A88N05.band_ready _ hn ho).range
  have hl : B90N03.Lower.Compatible S T N := fun q hq ↦
    ⟨fun _ h ↦ B90N03.Lower.units hn le_rfl (hs h) hq,
     fun _ h ↦ B90N03.Lower.units hn le_rfl (ht h) hq⟩
  have unit (r : ℕ) (h : r ∈ outer N) : ∀ q, B89N05.weight N q ≠ 0 → r.Coprime q := by
    have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
    have hv := log_le_log (rpow_pos_of_pos hN _) (Fine89.prime_cut hn le_rfl h)
    rw [log_rpow hN] at hv
    exact (B89N05.Flex.eligible hn (ho.point r h).1 hv).2
  have hu : B89N05.Flex.Compatible S T N := fun q hq ↦
    ⟨fun r h ↦ unit r (hs h) q hq,fun r h ↦ unit r (ht h) q hq⟩
  have id : ((hits N (region S T N)).card:ℝ) =
      ∑ x ∈ region S T N, siftInd (B89N05.cutPrimes N) (N - x.1*x.2) := by
    unfold hits siftInd
    rw [sum_boole]
  rw [id]
  constructor
  · refine (B90N03.Lower.switched S T hn he hb hr hl).trans (add_le_add ?_ le_rfl)
    refine sum_le_sum fun x hx ↦ ?_
    rw [B90N03.Lower.payment_eq S T hn hx]
    refine (B90N03.Lower.lower hn _).trans ?_
    unfold siftInd
    split
    · rename_i h
      exact (ite_eq_left (fun p hp ↦ h p (U09.small_mono N
        (by norm_num : (0.166666:ℝ) ≤ 0.16666666666666666666) hp))).ge
    split <;> norm_num
  · exact (sum_le_sum fun _ hx ↦ B89N05.Flex.dominates S T hn hx).trans
      (B89N05.Flex.switched S T hn he hb hr hu)

theorem hit_bounds (hn : threshold ≤ N) (he : Even N) :
    0.00064164107 * H N < ((hits N (shell N)).card:ℝ) ∧
    ((hits N (shell N)).card:ℝ) < 0.0009257501 * H N := by
  have h₁ := rectangle hn he (S:=strip N) (T:=outer N) sdiff_subset (Subset.refl _)
    (A88N05.band_above hn (by norm_num))
  have h₂ := rectangle hn he (nested hn) (T:=strip N) sdiff_subset (band_strip hn)
  obtain ⟨hs,hd⟩ := split_shell hn
  have hc : ((shell N).card:ℝ) =
      (region (strip N) (outer N) N).card + ((region (mid N) (strip N) N).card:ℝ) := by
    rw [hs,card_union_of_disjoint hd,Nat.cast_add]
  have hh : ((hits N (shell N)).card:ℝ) =
      (hits N (region (strip N) (outer N) N)).card +
      ((hits N (region (mid N) (strip N) N)).card:ℝ) := by
    unfold hits
    rw [hs,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),Nat.cast_add]
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have lo := mul_le_mul_of_nonneg_left (volume hn).1 (show 0 ≤ L N by unfold L; positivity)
  have hi := mul_le_mul_of_nonneg_left (volume hn).2 (show 0 ≤ U N by unfold U; positivity)
  rw [hc,mul_add,show L N * (0.00011571158 * ((N:ℝ)/log N)) =
      5.545175999999 * 0.00011571158 * H N by unfold L H; ring] at lo
  rw [hc,mul_add,show U N * (0.00011571828 * ((N:ℝ)/log N)) =
      (8.000033195 + 8.000033195 * (1/10^40)) * 0.00011571828 * H N by unfold U H; ring] at hi
  rw [hh]
  constructor
  · linarith only [lo,h₁.1,h₂.1,P13.hpos (above hn)]
  · linarith only [hi,h₁.2,h₂.2,P13.hpos (above hn)]

#print axioms hit_bounds
open C86N05 (rem)

/-- The complementary prime and one orientation bit determine the pair. -/
theorem outer_card (N : ℕ) : (survivors (outer N) (outer N) N).card ≤ 2 * D12 N := by
  let T := (primes N).filter fun p => Two (N-p)
  let f (x : ℕ × ℕ) := (rem N x, decide (x.1 < x.2))
  have info {r q : ℕ} (h : (r,q) ∈ survivors (outer N) (outer N) N) :
      r.Prime ∧ q.Prime ∧ r*q ≤ N ∧ (N-r*q).Prime := by
    obtain ⟨hx,hp⟩ := mem_filter.mp h
    obtain ⟨hx,hN⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    exact ⟨(mem_filter.mp hr).2.1,(mem_filter.mp hq).2.1,hN,hp⟩
  have h : (survivors (outer N) (outer N) N).card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨r,q⟩ hx
      obtain ⟨hr,hq,hu,hp⟩ := info hx
      have hpos := Nat.mul_pos hr.pos hq.pos
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩,Or.inr ?_⟩,mem_univ _⟩
      change ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ N-(N-r*q) = a*b
      rw [Nat.sub_sub_self hu]
      rcases le_total r q with h|h
      · exact ⟨r,q,hr,hq,h,rfl⟩
      exact ⟨q,r,hq,hr,h,Nat.mul_comm r q⟩
    rintro ⟨r,q⟩ hx ⟨s,t⟩ hy hf
    obtain ⟨hr,hq,hu,_⟩ := info hx
    obtain ⟨hs,ht,hv,_⟩ := info hy
    have he : N-r*q = N-s*t := congrArg Prod.fst hf
    have hd : decide (r < q) = decide (s < t) := congrArg Prod.snd hf
    have hord : r < q ↔ s < t := by simpa using congrArg (fun b : Bool => b = true) hd
    have heq : r*q = s*t := by omega
    have dvd : r ∣ s*t := heq ▸ dvd_mul_right r q
    rcases hr.dvd_mul.mp dvd with h|h
    · have e := (Nat.prime_dvd_prime_iff_eq hr hs).mp h
      subst s
      exact Prod.ext rfl (Nat.mul_left_cancel hr.pos heq)
    have e := (Nat.prime_dvd_prime_iff_eq hr ht).mp h
    subst t
    rw [Nat.mul_comm s r] at heq
    have hqs := Nat.mul_left_cancel hr.pos heq
    exact Prod.ext (by change r = s; omega) (by change q = r; omega)
  rw [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h
  exact h


theorem prime_cap (hn : threshold ≤ N) :
    (((survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N).card):ℝ) ≤
      2 * (D b170 N:ℝ) + H N / 10^100 := by
  have hs : survivors (mid N) (mid N) N ⊆ survivors (outer N) (outer N) N :=
    filter_subset_filter _ (filter_subset_filter _ (product_subset_product (nested hn) (nested hn)))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_sdiff_add_card_eq_card hs).le.trans (outer_card N))
  rw [P01.split b170] at hc
  push_cast at hc
  have hl := D89N06.bridge_finer hn (a:=0.41176401384) (b:=b170)
    (by norm_num [b170]) (by norm_num [b170])
  change 2 * (B b170 N:ℝ) ≤ ((survivors (mid N) (mid N) N).card:ℝ) + _ at hl
  linarith only [hc,hl]

theorem partition (hn : threshold ≤ N) :
    ((excess N).card:ℝ) ≤ ((hits N (shell N)).card:ℝ) ∧
    ((hits N (shell N)).card:ℝ) ≤
      (excess N).card + 2 * (D b170 N:ℝ) + H N / 10^98 := by
  let P := survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N
  constructor
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hc,hi⟩ := mem_sdiff.mp hx
    obtain ⟨hh,_,hf⟩ := mem_filter.mp hc
    have hb := (mem_sdiff.mp hh).1
    rw [← base_eq hn] at hb
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,fun h ↦ hi (mem_inter.mpr ⟨hc,h⟩)⟩,hf⟩
  have hs : hits N (shell N) ⊆ (excess N ∪ P) ∪ Product85.tiny N 1 := by
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    obtain ⟨ho,hi⟩ := mem_sdiff.mp hx
    have hb := ho
    rw [base_eq hn] at hb
    by_cases ht : N-x.1*x.2 ≤ 1
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,ht⟩)
    apply mem_union_left
    by_cases hp : (N-x.1*x.2).Prime
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ho,hp⟩,
        fun h ↦ hi (mem_filter.mp h).1⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨hb,fun h ↦ hp (mem_filter.mp h).2⟩,lt_of_not_ge ht,hf⟩,fun h ↦ hi (mem_inter.mp h).2⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (Product85.tiny_le N 1))))
  push_cast at hc
  unfold P at hc
  linarith only [hc,prime_cap hn,A92N20.four_small hn,P13.hpos (above hn)]

#print axioms partition

/-- The entire discrepancy is an integer count in a narrow interval. -/
def window (s : Data) : Prop :=
  0.000641641 * s.h < s.comp - s.inner + 2 * s.d ∧ s.comp - s.inner < 0.0009257501 * s.h

theorem count_eq (N : ℕ) :
    ((excess N).card:ℝ) = (actual N).comp - (actual N).inner := by
  have hs : A90N13.inner N 0.41176401384 ⊆ composites N := inter_subset_left
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hc
  exact eq_sub_of_add_eq hc

theorem actual_window (hn : threshold ≤ N) (he : Even N) : window (actual N) := by
  unfold window
  rw [← count_eq]
  change 0.000641641 * H N < ((excess N).card:ℝ) + 2 * (D b170 N:ℝ) ∧
    ((excess N).card:ℝ) < 0.0009257501 * H N
  obtain ⟨hl,hu⟩ := hit_bounds hn he
  obtain ⟨ha,hb⟩ := partition hn
  exact ⟨by linarith only [hl,hb,P13.hpos (above hn)],ha.trans_lt hu⟩

def restriction (s : Data) : Prop :=
  A92N20.restrictions s ∧ window s ∧ 0.000634762484 * s.h < s.comp - s.inner

theorem failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) : restriction (actual N) := by
  have hw := actual_window hn he
  have hd' : (actual N).d ≤ (3439258:ℝ)/10^12 * (actual N).h := hd
  exact ⟨(A92N20.project_failure hn he hd).2.2.2.2,hw,by linarith only [hw.1,hd']⟩

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : ((excess N).card:ℝ) ≤ 0.000634762484 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rw [count_eq] at h
  exact lt_of_not_ge fun hd ↦ (failure hn he hd).2.2.not_ge h

theorem reject (f g : ℝ) : ¬ window (repair f g) := by
  norm_num [window,repair,B90N20.witness]

theorem strict_gain {f g : ℝ} (hp : A92N20.polygon f g) :
    A92N20.feasible (repair f g) Model92.corrected (extension f) ∧
    Model92.equalities (repair f g) Model92.corrected (extension f) ∧
    A92N20.restrictions (repair f g) ∧ ¬ restriction (repair f g) := by
  have hf := Model92.corrected_polygon hp
  refine ⟨hf,(Model92.saturated f g).2.2,?_,fun h ↦ reject f g h.2.1⟩
  obtain ⟨_,_,hd,_,_,_,_,_,hs⟩ := hf
  exact A92N20.eliminate hs hd.2.2.1

theorem reject_mixed : ¬ window Mixed92.costs := by
  norm_num [window,Mixed92.costs,repair,B90N20.witness]

#print axioms count_eq
#print axioms actual_window
#print axioms failure
#print axioms point
#print axioms strict_gain
#print axioms reject_mixed

/-- Actual integer version. The prime contribution counts both orientations. -/
theorem integer_count (hn : threshold ≤ N) (he : Even N) :
    (excess N).card + (A90N13.inner N 0.41176401384).card = (composites N).card ∧
    0.000641641 * H N < (((excess N).card + 2 * D b170 N : ℕ):ℝ) ∧
    ((excess N).card:ℝ) < 0.0009257501 * H N := by
  refine ⟨card_sdiff_add_card_eq_card inter_subset_left,?_⟩
  have hw := actual_window hn he
  unfold window at hw
  rw [← count_eq] at hw
  push_cast
  exact hw

open B90N20 (witness sample density anchor)
open Projection91 (conditions exampleData)
open A92N04 (joint linked capped)
open Model92 (corrected equalities)
open Mixed92 (costs detail)

/-- Only the composite count changes. This is a normalized scalar test. -/
def adjusted : Data := { costs with comp := 1.6508 }

set_option maxHeartbeats 18000000 in
theorem still_open :
    A92N20.feasible adjusted corrected detail ∧
    Reverse92.required adjusted corrected ∧ A92N01.consistent adjusted ∧
    equalities adjusted corrected detail ∧ Mixed92.restrictions adjusted corrected detail ∧
    restriction adjusted := by
  have h : A92N20.feasible adjusted corrected detail := by
    refine ⟨rfl,rfl,?_,?_,⟨2.4,1.6,?_⟩,?_,?_,?_,?_,?_,?_,?_,⟨2.4,1.6,0,0,?_⟩⟩
    all_goals
      norm_num [Data.failure,Data.tests,Data.legacy,Data.bounds,Data.waves,Data.linearBounds,
        Data.bills,Data.cost,Data.loss,Data.receipts,Data.oldReceipts,Data.gap,
        Data.due,Data.best,density,anchor,conditions,A92N20.arithmetic,repair,extension,
        adjusted,costs,detail,witness,corrected,sample,exampleData,C89N08.mainRate,R,
        max_def,min_def,not_or]
  obtain ⟨_,_,hd,_,_,_,_,_,hs⟩ := id h
  refine ⟨h,?_,?_,?_,?_,A92N20.eliminate hs hd.2.2.1,?_,?_⟩
  all_goals
    norm_num [adjusted,costs,detail,repair,extension,witness,corrected,sample,exampleData,
      Reverse92.required,A92N01.consistent,equalities,Mixed92.restrictions,joint,linked,capped,
      A92N04.room,window,Data.gap,Data.receipts,max_def,min_def]

#print axioms integer_count
#print axioms still_open
end Article169.A93N11
