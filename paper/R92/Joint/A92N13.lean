import B90N14
import A92N03
import A92N06
import A92N07
import A92N10
import A92N16
import A92N18
import A92N19
import A92N08
import Reverse92
import B90N12
import A90N19
import B90N13

/-! The rough mass and the complementary refund count the same ordered
pairs. Keep the order bit only on the two-prime side. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A92N13
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09 (edge refund)
open A90N09.Coupled (band pairWave)
open B90N09 (mass primeMass box good rough rank)
open C86N05 (rem)
open private Article169.A90N13.ordered_unique from A90N13
variable {N : ℕ}

def debris (N : ℕ) := ∑ x ∈ box N \ good N, rough N x

theorem split (N : ℕ) : debris N + primeMass N = mass N :=
  sum_sdiff (f:=rough N) (show good N ⊆ box N from filter_subset _ _)

theorem debris_le (hn : threshold ≤ N) : debris N ≤ refund N edge :=
  sum_le_sum fun _ hx => A90N09.Joint.Flex.dominates (band N) (band N) hn (mem_sdiff.mp hx).1

theorem fibers {S : Finset (ℕ × ℕ)} {T : Finset ℕ} (hs : S ⊆ box N)
    (ht : ∀ x ∈ S, rem N x ∈ T) : S.card ≤ 2 * T.card := by
  suffices S.card ≤ (T ×ˢ (univ : Finset Bool)).card by
    rw [card_product,card_univ,Fintype.card_bool,mul_comm] at this
    exact this
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => (rem N x, decide (x.1 ≤ x.2)))
  · exact fun x hx => mem_product.mpr ⟨ht x hx,mem_univ _⟩
  rintro ⟨r,q⟩ hx ⟨s,t⟩ hy e
  obtain ⟨hx,hl⟩ := mem_filter.mp (hs hx)
  obtain ⟨hy,hu⟩ := mem_filter.mp (hs hy)
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  obtain ⟨hs,ht⟩ := mem_product.mp hy
  have pr : r.Prime := (mem_filter.mp hr).2.1
  have pq : q.Prime := (mem_filter.mp hq).2.1
  have ps : s.Prime := (mem_filter.mp hs).2.1
  have pt : t.Prime := (mem_filter.mp ht).2.1
  have he : N-r*q = N-s*t := congrArg Prod.fst e
  have hb : decide (r ≤ q) = decide (s ≤ t) := congrArg Prod.snd e
  change r*q ≤ N at hl
  change s*t ≤ N at hu
  have hp : r*q = s*t := by omega
  by_cases h : r ≤ q
  · have h' : s ≤ t := of_decide_eq_true (hb.symm.trans (decide_eq_true h))
    exact Article169.A90N13.ordered_unique pr pq ps pt h h' hp
  have h' : ¬ s ≤ t := fun hs => h (of_decide_eq_true (hb.trans (decide_eq_true hs)))
  have hh := Article169.A90N13.ordered_unique pq pr pt ps (le_of_not_ge h) (le_of_not_ge h')
    (by rw [mul_comm q,mul_comm t,hp])
  exact congrArg Prod.swap hh

theorem multiplicity (N : ℕ) : (good N).card ≤ 2 * D12 N := by
  let T := (primes N).filter fun p => Two (N-p)
  apply fibers (N:=N) (T:=T) (filter_subset _ _)
  · rintro ⟨r,q⟩ hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    have pr : r.Prime := (mem_filter.mp hr).2.1
    have pq : q.Prime := (mem_filter.mp hq).2.1
    change r*q ≤ N at hl
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.sub_lt ((Nat.mul_pos pr.pos pq.pos).trans_le hl) (Nat.mul_pos pr.pos pq.pos)),hp⟩,?_⟩
    change Two (N-(N-r*q))
    rw [Nat.sub_sub_self hl]
    rcases le_total r q with h|h
    · exact Or.inr ⟨r,q,pr,pq,h,rfl⟩
    exact Or.inr ⟨q,r,pq,pr,h,mul_comm _ _⟩
theorem prime_upper (N : ℕ) : primeMass N ≤ 2 * (D12 N:ℝ) := by
  have h : primeMass N ≤ ∑ _x ∈ good N, (1:ℝ) := by
    refine sum_le_sum fun x hx => ?_
    unfold rough siftInd
    split <;> norm_num
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (by exact_mod_cast multiplicity N)

theorem squeeze (hn : threshold ≤ N) (he : Even N) :
    3.954099 * H N ≤ 2 * (D12 N:ℝ) + debris N ∧
    2 * (B b170 N:ℝ) + debris N ≤ mass N + H N / 10^98 ∧
    debris N ≤ refund N edge := by
  exact ⟨by linarith only [B90N09.mass_lower hn he,split N,prime_upper N],
    by linarith only [B90N09.prime_lower hn,split N],debris_le hn⟩

theorem discount (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    3.954092121484 * H N ≤ 2 * (B b170 N:ℝ) + debris N ∧
    0.407458094115564081072 * H N + 16/3 * A78N17.plus00 N +
      4 * rank N 5 + B90N09.slack N < pairWave N 4 := by
  have h := (squeeze hn he).1
  rw [P01.split b170,Nat.cast_add] at h
  have hw := B90N09.corrected hn
  rw [B90N09.spill_four hn] at hw
  exact ⟨by linarith only [h,hd],by linarith only [hw,(Close91.forced hn he hd).1]⟩

open B90N20 (actual witness)
def linked (s : B90N20.Data) := 3.954099 * s.h ≤ 2 * (s.d + s.b) + s.refund

theorem linked_actual (hn : threshold ≤ N) (he : Even N) : linked (actual N) := by
  have h := (squeeze hn he).1
  rw [P01.split b170,Nat.cast_add] at h
  exact h.trans (add_le_add le_rfl (debris_le hn))

theorem rejects : ¬ linked witness := by norm_num [linked,witness]

theorem slice (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hb : (B b170 N:ℝ) ≤ 1.2 * H N) :
    1.554092121484 * H N ≤ debris N ∧ 1.554092121484 * H N ≤ refund N edge := by
  have h : 1.554092121484 * H N ≤ debris N := by
    linarith only [(discount hn he hd).1,hb]
  exact ⟨h,h.trans (debris_le hn)⟩

#print axioms multiplicity
#print axioms squeeze
#print axioms discount
#print axioms linked_actual
#print axioms rejects
#print axioms slice

open A90N13 (compositeRows badRows inner)
open B89N05 (composites)

def residue (N : ℕ) := ((box N \ good N).filter fun x => rough N x ≠ 0)
def genuine (N : ℕ) := (residue N).filter fun x => 1 < rem N x

theorem residue_card (N : ℕ) : debris N = ((residue N).card:ℝ) := by
  rw [residue,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold rough siftInd
  split <;> norm_num

theorem inc (hn : threshold ≤ N) : genuine N ⊆ inner N 0.41176401384 := by
  intro x hx
  obtain ⟨hx,h1⟩ := mem_filter.mp hx
  obtain ⟨hx,hr⟩ := mem_filter.mp hx
  obtain ⟨hx,hnp⟩ := mem_sdiff.mp hx
  have hbox : x ∈ Product85.region N := by
    unfold B90N09.box A90N09.Coupled.band at hx
    rw [C89N05.region_eq_band hn (by norm_num [edge])] at hx
    exact (mem_filter.mp hx).1
  have hs : band N ⊆ A88N05.abovePrimes N 0.41176401384 := by
    intro p hp
    obtain ⟨ht,hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ht,hp,(Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by have := above hn; omega))
      (by norm_num [edge])).trans_lt he⟩
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbox,?_⟩,h1,?_⟩,
    filter_subset_filter _ (product_subset_product hs hs) hx⟩
  · intro h
    exact hnp (mem_filter.mpr ⟨hx,(mem_filter.mp h).2⟩)
  intro p hp hd
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hp
  have hq : p ∈ A90N09.Joint.cutPrimes N :=
    mem_filter.mpr ⟨hp,lt_trans hl (by norm_num),hu⟩
  exact hr (ite_eq_right fun h => h p hq hd)

theorem genuine_lower (hn : threshold ≤ N) :
    debris N ≤ ((genuine N).card:ℝ) + H N / 10^98 := by
  let S := residue N \ genuine N
  have h : S.card ≤ 2 * (range 2).card := by
    apply fibers (N:=N) (fun _ hx => (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1)
    intro x hx
    obtain ⟨hx,hg⟩ := mem_sdiff.mp hx
    exact mem_range.mpr (by
      have h : ¬ 1 < rem N x := fun he => hg (mem_filter.mpr ⟨hx,he⟩)
      omega)
  rw [card_range] at h
  have h' : (residue N).card ≤ (genuine N).card + 4 := by
    have ht : S.card + (genuine N).card = (residue N).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  rw [residue_card]
  have h'' : ((residue N).card:ℝ) ≤ (genuine N).card + (4:ℝ) := by exact_mod_cast h'
  linarith only [h'',Product86.cutoff_small hn,Nat.cast_nonneg (α:=ℝ) (A86N09.z N)]

theorem distinct (hn : threshold ≤ N) :
    (genuine N).card ≤ 2 * (compositeRows N).card := by
  apply fibers (N:=N)
  · exact fun _ hx => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  exact fun x hx => mem_image.mpr ⟨x,(mem_inter.mp (inc hn hx)).1,rfl⟩

theorem composite_floor (hn : threshold ≤ N) (he : Even N) :
    3.954098999999999999 * H N ≤ 2 * (D12 N:ℝ) + (inner N 0.41176401384).card ∧
    1.977049499999999999 * H N ≤ (D12 N:ℝ) + (compositeRows N).card := by
  have hu : ((genuine N).card:ℝ) ≤ 2 * ((compositeRows N).card:ℝ) := by
    exact_mod_cast distinct hn
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (inc hn))
  constructor <;> linarith only [hu,hi,genuine_lower hn,(squeeze hn he).1,P13.hpos (above hn)]

theorem support (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    1.977046060741999999 * H N ≤ ((badRows N ∪ compositeRows N).card:ℝ) := by
  rw [card_union_of_disjoint (A90N13.disjoint_bad N).symm,Nat.cast_add]
  change _ ≤ (B b170 N:ℝ) + _
  have h := (composite_floor hn he).2
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,hd]

#print axioms inc
#print axioms genuine_lower
#print axioms distinct
#print axioms composite_floor
#print axioms support

open B90N12 (multiple)
open A88N04 (three)
open C86N04 (four)
open Cut87 (bill)
open A90N13 (leftover)
open Close86 (gap)
open private Article169.A80N07.off_subset from A80N07

def genuineRows (N : ℕ) := (genuine N).image (rem N)
def panel (N : ℕ) := (three N ∪ multiple N) ∪ four N
def primeRows (N : ℕ) := panel N ∪ badRows N
def unionRows (N : ℕ) := primeRows N ∪ genuineRows N

theorem image_floor (hn : threshold ≤ N) (he : Even N) :
    1.977049499999999999 * H N ≤ (D12 N:ℝ) + (genuineRows N).card := by
  have hm : (genuine N).card ≤ 2 * (genuineRows N).card := by
    apply fibers (N:=N)
    · exact fun _ hx => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    exact fun x hx => mem_image_of_mem _ hx
  have hu : ((genuine N).card:ℝ) ≤ 2 * ((genuineRows N).card:ℝ) := by exact_mod_cast hm
  linarith only [hu,genuine_lower hn,(squeeze hn he).1,P13.hpos (above hn)]

theorem multiple_bad (hn : threshold ≤ N) : Disjoint (multiple N) (badRows N) := by
  refine disjoint_left.mpr fun p hp hb => ?_
  obtain ⟨hf,hb2,_⟩ := mem_filter.mp hp
  obtain ⟨hv,hs⟩ := mem_inter.mp (Support77.clean hn hf)
  have hr : p ∈ Reverse92.retained N := mem_sdiff.mpr ⟨hb,(mem_sdiff.mp hs).2⟩
  have hz := (Reverse92.marked_zero hn hr).2.2
  have hm : (Base60.off N p).card ≤ A90N18.marksAt N p A90N18.Y := by
    apply card_le_card
    intro q hq
    exact mem_filter.mpr ⟨Article169.A80N07.off_subset hn hf hq,
      (A90N19.side_size hn hq).trans (by norm_num [A90N18.Y])⟩
  rw [← BQ01.card hv,hz] at hm
  omega

theorem panel_four (N : ℕ) : Disjoint (three N ∪ multiple N) (four N) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨_,hb,hl⟩ := mem_filter.mp hq
  rcases mem_union.mp hp with ht|hm
  · have h : (N-p).primeFactorsList.length = 3 := (mem_filter.mp ht).2
    omega
  have h := (mem_filter.mp hm).2.1
  omega

theorem panel_bad (hn : threshold ≤ N) : Disjoint (panel N) (badRows N) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  rcases mem_union.mp hp with ht|hf
  · rcases mem_union.mp ht with h|h
    · exact disjoint_left.mp (A90N13.disjoint_three N) h hq
    exact disjoint_left.mp (multiple_bad hn) h hq
  have h4 : (N-p).primeFactorsList.length = 4 := (mem_filter.mp hf).2.2
  obtain ⟨_,r,q,hr,hq,_,e,_⟩ := mem_filter.mp hq
  rw [e,(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq] at h4
  simp [Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq] at h4

theorem separated (hn : threshold ≤ N) : Disjoint (primeRows N) (genuineRows N) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  apply A90N13.composite_nonprime (mem_image.mpr ⟨x,(mem_inter.mp (inc hn hx)).1,rfl⟩)
  rcases mem_union.mp hp with ht|hb
  · rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with h|h
      · exact A90N13.three_prime hn h
      obtain ⟨hv,hc⟩ := mem_inter.mp (Support77.clean hn (mem_filter.mp h).1)
      exact (Exceptions.conditions hc (mem_filter.mp hv).2).1
    exact (B89N04.factor hn h).1
  exact (mem_filter.mp (mem_filter.mp hb).1).2

theorem prime_card (hn : threshold ≤ N) :
    (primeRows N).card =
      (three N).card + (multiple N).card + (four N).card + B b170 N := by
  have ht : three N ⊆ Panel87.remaining N := filter_subset _ _
  rw [primeRows,card_union_of_disjoint (panel_bad hn),panel,card_union_of_disjoint (panel_four N),
    card_union_of_disjoint (B90N12.apart hn ht)]
  rfl

def credits (N : ℕ) := 2 * A78N17.plus00 N + (500/89) *
    (A90N14.credit N + A88N14.unusedError N) + (leftover N).card

theorem credits_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credits N := by
  unfold credits
  linarith only [A78N17.plus_nonneg N,A90N14.credit_nn hn he,A88N14.unused_nn N,
    Nat.cast_nonneg (α:=ℝ) (leftover N).card]

theorem gross (hn : threshold ≤ N) (he : Even N) :
    0.83678569877006969559 * H N + 0.178 * credits N <
      bill N (three N) + bill N (four N) +
      0.178 * ((B b170 N:ℝ) + (multiple N).card + gap N) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at h
  have hr := B90N12.reserve hn he
  unfold Bill88.reserve at hr
  unfold credits
  linarith only [h,hr,B90N04.direct hn he,A90N14.joint hn he]

def late (N : ℕ) := ∑ p ∈ four N, C86N02.latePay N p
theorem late_nn (N : ℕ) : 0 ≤ late N :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => BG01.pay_nonneg _ _

theorem density (hn : threshold ≤ N) (he : Even N) :
    4.701043251517245480 * H N + credits N + 500/89 * late N <
      ((primeRows N).card:ℝ) + gap N ∧
    4.643888773989155593 * H N + credits N + ((four N).card:ℝ)/2 <
      ((primeRows N).card:ℝ) + gap N := by
  have hf : bill N (four N) + late N = 0.178 * (four N).card := by
    rw [bill,late,← sum_add_distrib,mul_comm (0.178:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => (B89N04.price_identity hn hp).1
  have ht : three N ⊆ Panel87.remaining N := filter_subset _ _
  rw [prime_card hn]
  push_cast
  constructor <;> linarith only [gross hn he,Reduce88.subset_price hn ht,hf,
    B90N13.half_four hn he,P13.hpos (above hn)]

theorem slice_density (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hb : (B b170 N:ℝ) ≤ 1.2 * H N) :
    5.478089312259245479 * H N + credits N + 500/89 * late N < ((unionRows N).card:ℝ) := by
  rw [unionRows,card_union_of_disjoint (separated hn),Nat.cast_add]
  have h := image_floor hn he
  rw [P01.split b170,Nat.cast_add] at h
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  linarith only [h,hg,hd,hb,(density hn he).1]

#print axioms multiple_bad
#print axioms separated
#print axioms prime_card
#print axioms gross
#print axioms density
#print axioms slice_density

open A90N18 (Y M)
open private Article169.A78N17.part from A78N17
open private Article169.R70A16.tri01_local from R70A16

/-- Use the same root density and error allowance for the small-prime
sum, first band, corrected pair moment. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    6.52253193731175846 * H N + 5.95228075823478884 * (H N / log N) +
      4/3 * A78N17.plus00 N <
    2 * ((V20.survivors N).card:ℝ) - M N Y +
      (A90N08.pairs N - J12a.bandCount N 0)/3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (Sift.positive_density he Sift.ordinary).le
  have h := A90N18.joint_product hn he A90N18.Y_lt.le
  have g := mul_le_mul_of_nonneg_right (A92N18.grid hn) hb
  have f := A92N18.first hn he
  unfold BE11.base at h g f
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h,g,f,h1,h3,A92N06.pair_price hn he,B90N06.corrected hn he,
    D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def gain (N : ℕ) :=
  2/3 * A78N17.plus00 N + 2.97614037911739442 * (H N / log N) +
  A92N19.pool N / 6 + A92N16.recovery N (B90N16.tailS N) (Tail90.tailT N) / 6 +
  ((A92N07.marked N).card:ℝ)/2 + (B90N16.spare N).card

theorem gain_nn (hn : threshold ≤ N) : 0 ≤ gain N := by
  unfold gain
  linarith only [A78N17.plus_nonneg N,A92N19.pool_nn N,
    A92N16.recovery_nn hn (B90N16.tailS N) (Tail90.tailT N),
    Nat.cast_nonneg (α:=ℝ) (B90N16.spare N).card,Nat.cast_nonneg (α:=ℝ) (A92N07.marked N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

section
open Anchor57 (start)
open A90N18 (marksAt wing core)
open A90N08 (pairAt more pair_eq)
open B90N08 (cross crossAt units)
open A92N19 (pay pool)
open Tail90 (tailT)
open Clip90 (saved)
open A92N08 (hit crowded)
open private Article169.Anchor90.occupancy from Anchor90
open private Article169.A92N19.small from A92N19

/-- A paid row either has no anchor or at most four marks. In both
cases its payment survives the restricted quartic charge. -/
theorem paid_row {p : ℕ} (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + crossAt N p / 6 + pay N p ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by
  by_cases ha : (start N p).card = 0
  · have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    simp [pay,A92N19.credit,Anchor90.excess,ha,hi,pairAt,crossAt,units,hit,add_comm]
  by_cases hm : marksAt N p Y = 3 ∨ marksAt N p Y = 4
  · have hd := (Article169.Anchor90.occupancy hn hp).1
    have ht := Article169.A92N19.small (marksAt N p Y) (by simp [hm]) (start N p).card
      (mem_range.mpr (by omega)) (more N p) (mem_range.mpr (by omega)) hd
    have hw : p ∉ wing N Y := fun h => by have := (mem_filter.mp h).2; omega
    have hz : p ∉ tailT N := fun h => hw (mem_filter.mp h).1
    rw [ite_eq_right hw,ite_eq_right hz]
    have hr := Nat.cast_le (α:=ℝ) |>.mpr ht
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hr
    have hn' : 0 ≤ hit N p := by unfold hit; split <;> norm_num
    unfold pairAt crossAt pay Anchor90.excess
    linarith only [hr,hn']
  have hz : pay N p = 0 := by simp [pay,A92N19.credit,ha,hm]
  rw [hz,add_zero]
  exact A92N08.row hn hp

theorem aggregate (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + cross N / 6 + pool N ≤
      J12a.bandCount N 0 + 3 * saved N Y + 7 * Quartic70.fourth N +
      ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp => paid_row hn hp
  unfold Anchor90.excess at h
  unfold saved cross crowded pool
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h
end

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.764559093153385 * H N + gain N < (D12 N:ℝ) := by
  have hs : ((B90N16.spare N).card:ℝ) + ((B90N07.cleanTwo N).card:ℝ) = (D12 N:ℝ) := by
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  unfold gain
  linarith only [hs,joint hn he,A92N07.charged hn,Clip90.split N Y,aggregate hn,A92N08.crowded_le hn,A92N08.short_bound hn he,
    B90N08.cross_lower hn he,A92N16.wing_bound hn he,Fine91.core_cap hn he,
    A92N16.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

theorem log_cut :
    log ((1-0.476125804339315)/0.476125804339315) ≤ 0.09556945673692 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476125804339315) (by norm_num) 11
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.000003439258002 * H N + gain N + refund N 0.476125804339315 / 2 <
      (D 0.90885523334252 N:ℝ) := by
  have h := signed hn he
  rw [P01.split 0.90885523334252,Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90885523334252)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem one_plus_1p90885523334252 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90885523334252 N := by
  rw [← Nero.e] at hn
  have h : 0.000003439258002 * H N < (D 0.90885523334252 N:ℝ) := by
    linarith only [count hn he,gain_nn hn,A90N09.refund_nn hn 0.476125804339315]
  exact Chen89.standard hn (by norm_num) h

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.764555653895385 * H N + gain N < (B b170 N:ℝ) ∧
    0.409600413792341392 * H N + 8 * gain N + 4 * rank N 5 + B90N09.slack N <
      pairWave N 4 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  have h' := B90N09.corrected hn
  rw [B90N09.spill_four hn] at h'
  constructor <;> linarith only [h,h',hd]

#print axioms joint
#print axioms gain_nn
#print axioms signed
#print axioms count
#print axioms one_plus_1p90885523334252
#print axioms forced


theorem sharp_refund (hn : threshold ≤ N) (he : Even N) :
    3.95568236462536198 * H N ≤ 2 * (B b170 N:ℝ) + debris N := by
  have h := A92N03.rejected hn he
  rw [add_assoc,B90N03.split_mass] at h
  exact h

theorem sharp_rows (hn : threshold ≤ N) (he : Even N) :
    1.977841182312680989 * H N ≤ (B b170 N:ℝ) + (genuineRows N).card := by
  have hm : (genuine N).card ≤ 2 * (genuineRows N).card := by
    apply fibers (N:=N)
    · exact fun _ hx => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    exact fun x hx => mem_image_of_mem _ hx
  have hu : ((genuine N).card:ℝ) ≤ 2 * ((genuineRows N).card:ℝ) := by exact_mod_cast hm
  linarith only [hu,genuine_lower hn,sharp_refund hn he,P13.hpos (above hn)]

theorem prefix_price (hn : threshold ≤ N) :
    bill N (three N) + 0.0495 * (A92N10.removed N).card ≤ 0.178 * (three N).card := by
  have hs : Reduce88.survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset (filter_subset _ _)
  obtain ⟨h,k⟩ := A92N10.exact_split N
  unfold Bill88.net at h
  linarith only [h,k,Reduce88.subset_price hn hs,A92N10.prefix_cap hn]

def correction (N : ℕ) := credits N + (500/89) *
  (late N + 0.0495 * (A92N10.removed N).card + B90N14.directExtra N)

theorem correction_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ correction N := by
  unfold correction
  linarith only [late_nn N,credits_nn hn he,Nat.cast_nonneg (α:=ℝ) (A92N10.removed N).card,
    show 0 ≤ B90N14.directExtra N from le_max_left _ _]

theorem full_price (hn : threshold ≤ N) (he : Even N) :
    4.701043251517245480 * H N + correction N < ((primeRows N).card:ℝ) + gap N := by
  have hf : bill N (four N) + late N = 0.178 * (four N).card := by
    rw [bill,late,← sum_add_distrib,mul_comm (0.178:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => (B89N04.price_identity hn hp).1
  have h := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at h
  have hr := B90N12.reserve hn he
  unfold Bill88.reserve at hr
  unfold correction credits
  rw [prime_card hn]
  push_cast
  linarith only [h,hr,B90N14.strongest hn he,A90N14.joint hn he,hf,prefix_price hn,
    P13.hpos (above hn)]

theorem joint_slice (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hb : (B b170 N:ℝ) ≤ 1.2 * H N) :
    1.55568236462536198 * H N ≤ refund N edge ∧
    1.555682364625361979 * H N ≤ ((inner N 0.41176401384).card:ℝ) ∧
    5.478884433829926469 * H N + correction N < ((unionRows N).card:ℝ) := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  rw [unionRows,card_union_of_disjoint (separated hn),Nat.cast_add]
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (inc hn))
  refine ⟨?_,?_,?_⟩
  · linarith only [sharp_refund hn he,hb,debris_le hn]
  · linarith only [sharp_refund hn he,hb,hi,genuine_lower hn,P13.hpos (above hn)]
  linarith only [hg,hb,sharp_rows hn he,full_price hn he]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 4 ≤ 0.409600413792341392 * H N + 8 * gain N +
        4 * rank N 5 + B90N09.slack N ∨
      ((primeRows N).card:ℝ) ≤ 4.701043251517245480 * H N + correction N ∨
      ((unionRows N).card:ℝ) + (B b170 N:ℝ) ≤ 6.678884433829926469 * H N + correction N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  rcases h with h|h|h
  · exact (forced hn he hd).2.not_ge h
  · linarith only [hg,h,full_price hn he]
  rw [unionRows,card_union_of_disjoint (separated hn),Nat.cast_add] at h
  linarith only [hg,h,full_price hn he,sharp_rows hn he]

#print axioms paid_row
#print axioms aggregate
#print axioms sharp_refund
#print axioms sharp_rows
#print axioms correction_nn
#print axioms full_price
#print axioms joint_slice
#print axioms point

end Article169.A92N13
