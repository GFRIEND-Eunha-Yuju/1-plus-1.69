import A95N19
import A95N06
import A95N18
import A95N14
import A95N11
import A95N10
import High95

/-! R95. Remove a whole angular sector from the two-factor obstruction.
The cost is its lower sieve price. The excess is covered by the signed
row rebates, so we do not need the upper sieve price of this sector. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.B95N18
open Finset Real Annulus94
open A88N05 (region)
open A94N19 (back screened row)
open A95N11 (net rate rebate)
open A95N14 (slice right)
open Square94 (part rest simple repeated)
open Distinct94 (W outputs accepted)
open Composite94 (saved wide)
open Cover94 (primeBox)
open C86N05 (rem)
open A93N10 (hits)
variable {N : ℕ}

def wing (N : ℕ) := region (slice N) (tall N) N
def lost (N : ℕ) := (wing N).filter (screened N)
def outside (N : ℕ) := simple N \ (W N).image (rem N)
def core (N : ℕ) := part N 2 \ right N

theorem wing_sub (N : ℕ) : wing N ⊆ Extent94.box N := by
  intro x hx
  obtain ⟨h,e⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hr).1,hq⟩,e⟩

theorem wing_cost (hn : threshold ≤ N) :
    rate * (CN N / log N) * (wing N).card ≤ 0.270213444573393789161 * H N := by
  have hs : wing N ⊆ A95N14.box N := by
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,Cover94.tall_sub hn hq⟩,e⟩
  have h := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans (A95N14.volume hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h' := mul_le_mul_of_nonneg_left h (by unfold rate; positivity : 0 ≤ rate * (CN N / log N))
  rw [show rate * (CN N / log N) * (0.048729449558445 * ((N:ℝ)/log N)) =
    rate * 0.048729449558445 * H N by unfold H; ring] at h'
  unfold rate at h' ⊢
  linarith only [h',P13.hpos (above hn)]

/-- The excess over the lower price is covered by the row rebate on
this sector alone. The clipped prime lower bounds are retained. -/
theorem local_charge (N : ℕ) :
    ((lost N).card:ℝ) + Clip94.kept N (slice N) (tall N) ≤
      rate * (CN N / log N) * (wing N).card + (∑ x ∈ wing N, back N x) +
        rebate N (slice N) (tall N) := by
  have h := sum_le_sum (s:=slice N) fun r _ =>
    le_max_right 0 (Clip94.choose N (tall N) r - row N (tall N) (net N) r)
  rw [sum_sub_distrib,A94N19.rows] at h
  change Clip94.kept N (slice N) (tall N) - (∑ x ∈ wing N, net N x) ≤
    rebate N (slice N) (tall N) at h
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold lost
  linarith only [h]

def residue (N : ℕ) :=
  (∑ x ∈ Extent94.box N \ wing N, back N x) +
  rebate N (small N \ slice N) (tall N) + Clip94.kept N (slice N) (tall N)

theorem residue_nn (N : ℕ) : 0 ≤ residue N :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (A95N11.rebate_nn N _ _))
    (sum_nonneg fun _ _ => le_max_left _ _)

theorem charge (hn : threshold ≤ N) :
    ((lost N).card:ℝ) + residue N ≤
      0.270213444573393789161 * H N + saved N + A95N11.gain N := by
  have hs := sum_sdiff (f:=back N) (wing_sub N)
  have hr : rebate N (small N \ slice N) (tall N) + rebate N (slice N) (tall N) =
      rebate N (small N) (tall N) :=
    sum_sdiff (show slice N ⊆ small N from filter_subset _ _)
  have hg : rebate N (small N) (tall N) ≤ A95N11.gain N := le_max_left _ _
  unfold residue saved
  linarith only [hs,hr,hg,local_charge N,wing_cost hn]

#print axioms charge

/-- Outside the wide image we can retain all the simple rows not
charged to the discarded angular sector. -/
theorem wide_count (hn : threshold ≤ N) :
    (wide N).card + (primeBox N).card + (outside N).card ≤
      (simple N).card + (repeated N).card + (outputs N \ accepted N).card := by
  have dw : Disjoint (wide N) (primeBox N) :=
    disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have hd : Disjoint ((W N).image (rem N)) (outside N) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have hs : (W N).image (rem N) ∪ outside N ⊆ outputs N := by
    apply union_subset (image_mono (f:=rem N) (show W N ⊆ W N ∪ Distinct94.T N from subset_union_left))
    intro m hm
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).1
  have h := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injOn
    ((Composite94.residue_injective hn).mono (Distinct94.W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw] at h
  have ha := card_sdiff_add_card_eq_card (show accepted N ⊆ outputs N from filter_subset _ _)
  have hb : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  omega

theorem right_cover (hn : threshold ≤ N) :
    right N ⊆ (lost N).image (rem N) ∪ outside N := by
  intro m hm
  obtain ⟨hr,hh⟩ := mem_filter.mp hm
  obtain ⟨hc,hq⟩ := mem_filter.mp hr
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  by_cases hw : m ∈ (W N).image (rem N)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    have hw := (mem_union.mp hx).resolve_right fun h => hp (mem_filter.mp h).2
    obtain ⟨hb,hs⟩ := mem_filter.mp hw
    obtain ⟨hu,he⟩ := mem_filter.mp hb
    obtain ⟨hr,ht⟩ := mem_product.mp hu
    unfold rem at hh
    rw [Nat.sub_sub_self he] at hh
    have hz := A95N14.high_z hn (hh x.1 (Wide94.facts hn hr).1 (dvd_mul_right _ _))
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hz⟩,ht⟩,he⟩,hs⟩,rfl⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,hq⟩,hw⟩)

theorem split (hn : threshold ≤ N) :
    (part N 2).card + (outside N \ right N).card + (right N \ part N 2).card ≤
      (core N).card + (lost N).card + (outside N).card := by
  have hs : right N \ outside N ⊆ (lost N).image (rem N) := by
    intro m hm
    exact (mem_union.mp (right_cover hn (mem_sdiff.mp hm).1)).resolve_right (mem_sdiff.mp hm).2
  have h := (card_le_card hs).trans card_image_le
  have h₁ := card_sdiff_add_card_inter (part N 2) (right N)
  have h₂ := card_sdiff_add_card_inter (right N) (part N 2)
  have h₃ := card_sdiff_add_card_inter (outside N) (right N)
  have h₄ := card_sdiff_add_card_inter (right N) (outside N)
  rw [inter_comm] at h₂ h₄
  unfold core
  omega

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) + A95N10.refund N <
    ((part N 2).card:ℝ) + 6.4281969277740177009 * H N := by
  rw [Square94.pieces hn,show Icc (2:ℕ) 6 = {2,3,4,5,6} by decide]
  norm_num [sum_insert]
  linarith only [A95N10.upper hn he,High95.four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

#print axioms split
#print axioms high

/-- Prime hits, direct small factors and spare rows, and the unused
three-factor budget. These contributions occur in both bounds. -/
def common (N : ℕ) : ℝ :=
  ((hits N).card:ℝ) + (A95N18.low N).card + (B90N16.spare N).card + A95N10.refund N

def credit (N : ℕ) := common N + residue N +
  (outside N \ right N).card + (right N \ part N 2).card

theorem common_nn (hn : threshold ≤ N) : 0 ≤ common N :=
  add_nonneg (by positivity) (A95N10.refund_nn hn)

theorem credit_ge (N : ℕ) : common N ≤ credit N := by
  unfold credit
  linarith only [residue_nn N, Nat.cast_nonneg (α:=ℝ) (outside N \ right N).card,
    Nat.cast_nonneg (α:=ℝ) (right N \ part N 2).card]

theorem full (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (0.51857674576062431108937 * H N + common N +
      saved N + A95N11.gain N + A94N19.gain N / 2 - (part N 2).card) < (D b170 N:ℝ) := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  unfold common
  linarith only [hs,A95N11.count hn he,A95N18.supplement_lower hn,
    high hn he,P13.hpos (above hn)]

/-- The unrestricted part 2 margin with the signed savings of A95N18
and the two orientations of the wide rebate. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (0.51857674576062118614425 * H N +
      Composite94.credit N / 2 + A95N18.gain N + A95N11.gain N + A95N10.refund N -
        (part N 2).card) < (D b170 N:ℝ) := by
  have h := full hn he
  unfold common at h
  unfold Composite94.credit A95N18.gain
  linarith only [h]

theorem core_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (0.248042471282952963181 * H N + credit N -
      (core N).card) < (D b170 N:ℝ) := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  have hw := Nat.cast_le (α:=ℝ) |>.mpr (wide_count hn)
  have hsp := Nat.cast_le (α:=ℝ) |>.mpr (split hn)
  push_cast at hs hw hsp
  unfold credit common
  linarith only [hs,hw,hsp,A95N11.wide_bound hn he,charge hn,high hn he,
    A95N18.supplement_lower hn,Distinct94.tail hn,Square94.tiny hn,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (hc : ((core N).card:ℝ) ≤ 0.248042471282952963181 * H N + credit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [core_margin hn he,hc]

#print axioms signed
#print axioms core_margin
#print axioms point

/-- This version leaves all of parts 3 to 6 available for subsequent estimates. -/
def direct (N : ℕ) : ℝ :=
  ((hits N).card:ℝ) + (A95N18.low N).card + (B90N16.spare N).card +
    residue N + (outside N \ right N).card

theorem direct_nn (N : ℕ) : 0 ≤ direct N := by
  have h := residue_nn N
  unfold direct
  positivity

theorem angular (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (6.676239399056970664081 * H N + direct N -
      ((rest N).card:ℝ) + (right N).card) < (D b170 N:ℝ) := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  have hw := Nat.cast_le (α:=ℝ) |>.mpr (wide_count hn)
  have hsp := Nat.cast_le (α:=ℝ) |>.mpr (split hn)
  have h₁ := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (part N 2) (right N))
  have h₂ := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (right N) (part N 2))
  rw [inter_comm] at h₂
  unfold core at hsp
  push_cast at hs hw hsp h₁ h₂
  unfold direct
  linarith only [hs,hw,hsp,h₁,h₂,A95N11.wide_bound hn he,charge hn,
    A95N18.supplement_lower hn,Distinct94.tail hn,Square94.tiny hn,P13.hpos (above hn)]

/-- The part of the signed Chen estimate beyond its numerical floor. -/
def bonus (N : ℕ) := Best93.credit N - 0.00000007839166666666 * H N +
  Best94.gain N + 0.00000769681656559417 * (H N / log N)

theorem bonus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ bonus N := by
  unfold bonus
  linarith only [Best94.gain_nn hn he,A94N09.credit_floor hn,
    (A94N09.diagonal_gain hn he).1,A94N09.scale_ge hn,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The two-angle remainder is A95N14.residual. The two D terms come
from the independent direct and Chen inequalities respectively. -/
theorem two_angles (hn : threshold ≤ N) (he : Even N) :
    4.1990741680220046400009 * H N + direct N + bonus N + A95N14.refund N +
      (A95N14.both N).card + 2 * ((3439258:ℝ)/10^12 * H N - (D b170 N:ℝ)) <
      ((A95N14.residual N).card:ℝ) := by
  have h := A95N06.signed hn he
  rw [P01.split b170,← A90N13.bad_split,Nat.cast_add,Nat.cast_add] at h
  unfold bonus
  linarith only [h,A95N14.left_off hn he,A95N14.accounting N,angular hn he,
    A93N10.leftover_bound hn,P13.hpos (above hn)]

theorem residual_bound (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      4.1990741680220046400009 * H N < ((A95N14.residual N).card:ℝ) := by
  apply or_iff_not_imp_left.mpr
  intro hd
  linarith only [two_angles hn he,le_of_not_gt hd,direct_nn N,bonus_nn hn he,
    A95N14.refund_nn hn,Nat.cast_nonneg (α:=ℝ) (A95N14.both N).card]

#print axioms angular
#print axioms two_angles
#print axioms residual_bound

/-- An explicit two-prime rectangle with no reference to part or rest. -/
def pairs (N : ℕ) := (wide N).filter fun x =>
  (x.1:ℝ) ≤ (N:ℝ)^(0.4:ℝ) ∧ Squarefree (rem N x) ∧ (rem N x).primeFactorsList.length = 2

theorem high_pair (hn : threshold ≤ N) {x : ℕ × ℕ} (hu : x.1*x.2 ≤ N)
    (hp : x.1.Prime) (hr : (N:ℝ)^(0.4:ℝ) < (x.1:ℝ)) (hq : x.2 ∈ A93N11.outer N) :
    A95N14.high N (N-rem N x) := by
  unfold rem
  rw [Nat.sub_sub_self hu]
  intro p pp hd
  obtain ⟨_,pq,hq⟩ := mem_filter.mp hq
  rcases pp.dvd_mul.mp hd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq pp hp).mp h]
    exact hr
  rw [(Nat.prime_dvd_prime_iff_eq pp pq).mp h]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.4:ℝ) ≤ 0.41175)).trans_lt hq

theorem core_eq (hn : threshold ≤ N) : core N = (pairs N).image (rem N) := by
  apply Subset.antisymm
  · intro m hm
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hm
    obtain ⟨hr,hl⟩ := mem_filter.mp hm
    have hh : ¬ A95N14.high N (N-m) := fun h => ho (mem_filter.mpr ⟨hr,h⟩)
    obtain ⟨hc,hf⟩ := mem_filter.mp hr
    rcases mem_union.mp (Ceiling94.cover N hc) with hw | ht
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      obtain ⟨ha,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
      obtain ⟨hr,hq⟩ := mem_product.mp ha
      have h := le_of_not_gt fun h => hh (high_pair hn hu (Wide94.facts hn hr).1 h
        (Cover94.tall_sub hn hq))
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h,hf,hl⟩,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hu⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    obtain ⟨hr,hq⟩ := mem_product.mp ha
    obtain ⟨_,pr,hs⟩ := mem_filter.mp hr
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    exact (hh (high_pair hn hu pr ((rpow_le_rpow_of_exponent_le hN
      (by norm_num : (0.4:ℝ) ≤ 0.41175)).trans_lt hs) hq)).elim
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hw,hr,hf,hl⟩ := mem_filter.mp hx
  have ht : rem N x ∈ rest N := by
    rw [A95N19.exact_cover hn]
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hw,hf⟩,rfl⟩)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,hl⟩,fun h => ?_⟩
  have hh := (mem_filter.mp h).2
  obtain ⟨ha,hu⟩ := mem_filter.mp (mem_filter.mp hw).1
  unfold rem at hh
  rw [Nat.sub_sub_self hu] at hh
  exact hr.not_gt (hh x.1 (Wide94.facts hn (mem_product.mp ha).1).1 (dvd_mul_right _ _))

theorem core_card (hn : threshold ≤ N) : (core N).card = (pairs N).card := by
  rw [core_eq hn,card_image_of_injOn ((Composite94.residue_injective hn).mono
    (show pairs N ⊆ Extent94.box N from (filter_subset _ _).trans (filter_subset _ _)))]

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (0.248042471282952963181 * H N + credit N -
      (pairs N).card) < (D b170 N:ℝ) := by
  rw [← core_card hn]
  exact core_margin hn he

#print axioms credit_ge
#print axioms core_card
#print axioms reduced

end Article169.B95N18
