import Pair77
import Sieve77
import Surplus77

/-! Net the anchor and two label credits against the logarithmic charge
before applying any single-prime upper test. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000
open scoped Classical
namespace Article169.A78N17
open Finset Real Sift Charge55 Filter
variable {N i q : ℕ}

section Net
open Base57 Tables
open Range52 (edge)
open BE15 (slope offset)
open private Article169.BG10.block Article169.BG10.inside Article169.BG10.weight from Route57.G10
open private Article169.R66A03.budget from R66A03
open private Article169.BE15.level_lt from Route56.E15
open private Article169.R66A14.gap Article169.R66A14.range_gap Article169.R66A14.edge from R66A14

def net (N q : ℕ) := pay N q -
    (if level N q = 0 then 0.0115 + B76N04.gap N q else 0) -
    (if level N q = 1 then 0.175 else 0) -
    (if level N q = 2 then 0.16 else 0)

private def topY (i : ℕ) : ℚ := if i = 1 then 0.1195 else if i = 2 then 0.1345 else 0.2945

private theorem zero_net (hn : threshold ≤ N) (hq : q ∈ J12a.band N 0) :
    net N q = 0.178 := by
  simp only [net,(mem_filter.mp hq).2,(Article169.BG10.weight hn (mem_filter.mp hq).1).1,
    y,B76N04.gap]
  norm_num
  ring

private theorem net_band (hn : threshold ≤ N) (hi : i ≠ 0) (hq : q ∈ J12a.band N i) :
    net N q = (topY i:ℝ) - V04.size N q := by
  simp only [net,(mem_filter.mp hq).2,(Article169.BG10.weight hn (mem_filter.mp hq).1).1,
    y,topY,ite_eq_right hi]
  split_ifs <;> norm_num <;> first | omega | ring

private theorem bounded (hn : threshold ≤ N) (hq : q ∈ G19.late N) :
    0 ≤ net N q ∧ net N q ≤ 0.178 := by
  let i := level N q
  have hm : q ∈ J12a.band N i := mem_filter.mpr ⟨hq,rfl⟩
  by_cases h : i = 0
  · rw [h] at hm
    rw [zero_net hn hm]
    norm_num
  rw [net_band hn h hm]
  have hi : i < 16 := Article169.BE15.level_lt hn hq
  have ht : ∀ j ∈ range 16, j ≠ 0 →
      (edges.getD (j+1) 0) ≤ topY j ∧ topY j - (edges.getD j 0) ≤ 0.178 := by
    decide +kernel
  obtain ⟨hl,hu⟩ := ht i (mem_range.mpr hi) h
  have hc : (edges.getD i 0:ℚ) ≤ (V04.size N q:ℝ) :=
    (V18.le_level_iff (by omega : 1 ≤ i) (by omega)).mp (le_refl i)
  have hd : V04.size N q < ((edges.getD (i+1) 0:ℚ):ℝ) :=
    lt_of_not_ge fun h' ↦ (show level N q < i+1 from Nat.lt_succ_self i).not_ge
      ((V18.le_level_iff (by omega : 1 ≤ i+1) (by omega)).mpr h')
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
  norm_num at hu' hc
  exact ⟨sub_nonneg.mpr (hd.le.trans (Rat.cast_le.mpr hl)),by linarith only [hu',hc]⟩

private def endpoint (i : ℕ) : ℚ := edges.getD i 0
private def span (i : ℕ) : ℚ := endpoint (i+1) - endpoint i
private def center (i : ℕ) : ℚ := span i / BL09.width i
private def height (i : ℕ) : ℚ := topY i * offset i + slope i * (center i)^2
private def fall (i : ℕ) : ℚ := offset i + slope i * (2 * center i - topY i)
private def budget (i : ℕ) : ℚ :=
  height i * (BL09.width i + 3/10^12) - fall i * (span i - 1/10^12)

private theorem signs : ∀ i ∈ range 16, 0 ≤ slope i ∧ 0 ≤ height i ∧ 0 ≤ fall i ∧
    fall i * endpoint (i+1) ≤ height i := by
  decide +kernel


private def per (i : ℕ) := if i = 0 then 0.178 * Article169.R66A03.budget 0 else budget i
private theorem numeric : (∑ i ∈ range 16, (per i : ℝ)) ≤ 0.111230866739787839 := by
  have h : (∑ i ∈ range 16, per i) ≤ 0.111230866739787839 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

private theorem tangent (hn : threshold ≤ N) (hi : i < 16) (hne : i ≠ 0) (hq : q ∈ J12a.band N i) :
    net N q * BD19.multiplier N q ≤
      (height i:ℝ) - (fall i:ℝ) * V04.size N q := by
  have hs : (0:ℝ) ≤ slope i := by exact_mod_cast (signs i (mem_range.mpr hi)).1
  have h := mul_le_mul_of_nonneg_left (BE15.factor hn hi hq)
    (bounded hn (mem_filter.mp hq).1).1
  refine h.trans ?_
  change net N q * ((offset i:ℝ) + (slope i:ℝ) * V04.size N q) ≤ _
  rw [net_band hn hne hq]
  unfold height fall
  push_cast
  linarith only [mul_nonneg hs (sq_nonneg (V04.size N q - (center i:ℝ)))]

private theorem band (hn : threshold ≤ N) (hi : i < 16) (hne : i ≠ 0) :
    (∑ q ∈ J12a.band N i, net N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤
      (budget i : ℝ) := by
  obtain ⟨ha,hab⟩ := BL09.endpoints hi
  obtain ⟨_,hc,hd,hend⟩ := signs i (mem_range.mpr hi)
  have hc' : (0:ℝ) ≤ height i := by exact_mod_cast hc
  have hd' : (0:ℝ) ≤ fall i := by exact_mod_cast hd
  have hend' : (fall i:ℝ) * edge (i+1) ≤ (height i:ℝ) := by
    change (fall i:ℝ) * (endpoint (i+1):ℝ) ≤ _
    exact_mod_cast hend
  let S := Article169.BG10.block N (edge i) (edge (i+1))
  have hsub : J12a.band N i ⊆ S := BL09.band_subset hn hi
  have h0 : (∑ q ∈ S, 1 / ((q:ℝ)-1)) ≤ (BL09.width i:ℝ) + 3/10^12 := by
    refine (BL09.interval_sharp hn ha hab).trans ?_
    linarith only [BD11.band_lower hn hi, BL09.band_numeric hn hi]
  have h1 : (span i:ℝ) - 1/10^12 ≤ ∑ q ∈ S, V04.size N q / ((q:ℝ)-1) := by
    rw [span, Rat.cast_sub]
    exact BG10.moment_lower hn ha hab
  let f (q : ℕ) := (height i:ℝ) * (1/((q:ℝ)-1)) -
    (fall i:ℝ) * (V04.size N q / ((q:ℝ)-1))
  have fe (q : ℕ) : f q =
      ((height i:ℝ) - (fall i:ℝ) * V04.size N q) / ((q:ℝ)-1) := by
    unfold f
    ring
  calc
    _ ≤ ∑ q ∈ J12a.band N i, f q := by
      refine sum_le_sum fun q hq => ?_
      rw [fe]
      exact div_le_div_of_nonneg_right (tangent hn hi hne hq) (Article169.BG10.inside hn (hsub hq)).1
    _ ≤ ∑ q ∈ S, f q := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
      rw [fe]
      obtain ⟨hp,hx⟩ := Article169.BG10.inside hn hq
      exact div_nonneg (sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_left hx hd').trans hend')) hp
    _ ≤ (budget i:ℝ) := by
      unfold f budget
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      push_cast
      exact sub_le_sub (mul_le_mul_of_nonneg_left h0 hc') (mul_le_mul_of_nonneg_left h1 hd')


private theorem net_bound (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, net N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤ (per i : ℝ) := by
  by_cases h : i = 0
  · subst i
    rw [per,ite_eq_left rfl,Rat.cast_mul,show ((0.178:ℚ):ℝ) = 0.178 by norm_num]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (R66A03.band_mass hn hi) (by norm_num : (0:ℝ) ≤ 0.178))
    rw [mul_sum]
    exact sum_le_sum fun q hq ↦ by rw [zero_net hn hq,mul_div_assoc]
  rw [per,ite_eq_right h]
  exact band hn hi h

theorem prime_mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, net N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤ 0.111230866739787839 := by
  have hlev (q : ℕ) (hq : q ∈ G19.late N) : level N q < 16 :=
    (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
      (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  refine le_trans ?_ ((sum_le_sum fun i hi => net_bound hn (mem_range.mp hi)).trans numeric)
  simp only [J12a.band, sum_filter]
  rw [sum_comm (s := range 16)]
  exact le_of_eq (sum_congr rfl fun q hq => by simp [hlev q hq])


def singleCost (N : ℕ) := ∑ q ∈ G19.late N, excess N (BL18.radius N) q
def netCost (N : ℕ) := ∑ q ∈ G19.late N, net N q * S14.count N q

theorem net_eq (N : ℕ) :
    netCost N = Base57.marked N -
      (0.0115 * J12a.bandCount N 0 + B76N04.anchorExtra N) -
      0.175 * J12a.bandCount N 1 - 0.16 * J12a.bandCount N 2 := by
  rw [B76N04.transpose, Band55.count_band, Band55.count_band, Band55.count_band]
  simp only [netCost,Base57.marked,J12a.band,sum_filter,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  unfold net
  split_ifs <;> ring

theorem price_net (hn : threshold ≤ N) (he : Even N) :
    netCost N ≤ 0.111230866739787839 * (T09.X N * Q11.density (small N ordinary)) +
      0.178 * singleCost N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_right (prime_mass hn) hm
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [netCost,singleCost,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hl,hu⟩ := bounded hn hq
  refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N)) hl).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  unfold Charge55.scalar BD19.multiplier
  ring

end Net
open private Article169.A77N04.coreFee Article169.A77N04.tailFee Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs Article169.A77N04.innerRows Article169.A77N04.cell
  Article169.A77N04.cell_key Article169.A77N04.cell_sum Article169.A77N04.support
  Article169.A77N04.up Article169.A77N04.levy Article169.A77N04.mixed
  Article169.A77N04.two Article169.A77N04.three from A77N04
open private Article169.R66A14.ids Article169.R66A14.idx from R66A14
open private Article169.BE15.level_lt from Route56.E15
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17
open private Article169.A77N17.root_lower from A77N17
section Joint
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "labels" => Article169.R66A14.ids
theorem joint (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (Article169.A77N04.coreFee N + Next75A17.tripleErr N + Article169.A77N04.tailFee N) ≤ 1.00000000000001 * R70A12.markedErr N := by
  let U := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  have hd : Disjoint (Article169.A77N04.innerRows N) ((labels).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else Article169.A77N04.up t
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (flag t) N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := Article169.Next75A17.mixed_abs_sum (s := A ∪ U) (D := BE07.radius N) hn (fun t ht ↦ (jointInfo t ht).1)
    (fun t ht ↦ (jointInfo t ht).2.1) (fun t ht ↦ (jointInfo t ht).2.2) flag (by norm_num) hb
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A77N04.levy N t) ≤
      1.00000000000001 * R70A12.markedErr N := by
    refine le_trans ?_ (h.trans_eq ?_)
    · refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
      · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
        exact le_rfl
      · rw [show flag t = Article169.A77N04.up t by simp [flag,nd t ht]]
        exact le_rfl
    · unfold R70A12.markedErr
      ring
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U at h
  rw [sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (le_of_eq ?_)) h
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = false by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
      rfl
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = true by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
      rfl
    · exact sum_congr rfl fun _ hi ↦ (Article169.A77N04.cell_sum N hi).symm


end Joint

section Root
open GoldbachBelowTwo.Sieve Kernel53 Ideal53 Ux17 R70A12
open private Article169.R66A01.Q Article169.R66A01.v Article169.R66A01.outer
  Article169.R66A01.acc Article169.R66A01.c Article169.R66A01.poly from R66A01
open private Article169.R70A08.c_lower from R70A08
open private Article169.R70A12.pre_bound from R70A12
attribute [local irreducible] Mertens52.eps
private theorem value :
    0.05526407977661 ≤ Article169.R66A01.Q (Article169.R66A01.v (5.74385099998851-1-1)) := by
  have h : (5526407977661/10^14 : ℚ) ≤
      ∑ i ∈ range 24, Article169.R66A01.acc Article169.R66A01.c i * (174385099998851/374385099998851 : ℚ)^i := by decide +kernel
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  unfold Article169.R66A01.Q Article169.R66A01.poly
  rw [show Article169.R66A01.v (5.74385099998851-1-1) = 174385099998851/374385099998851 by norm_num [Article169.R66A01.v]]
  exact le_trans (by norm_num) h'

/-- The positive nested delay integral retained at the full ordinary level. -/
private theorem correction :
    0.05526407977661 ≤ ∫ t in (3:ℝ)..(5.74385099998851-1), (1/t) *
      ∫ u in (2:ℝ)..(t-1), log (u-1)/u :=
  value.trans (Article169.R66A01.outer (by norm_num))

def radius (N : ℕ) := (N:ℝ) ^ (0.499899999999:ℝ)

private theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N ordinary (radius N) = radius N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact max_eq_right (rpow_le_rpow_of_exponent_le hN (by norm_num [ordinary]))

private theorem parameter (hn : threshold ≤ N) :
    log (Kernel53.level N ordinary (radius N)) / log (Core53.z N ordinary) = 5.74385099998851 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp,
    mul_div_mul_right _ _ (log_pos hN).ne']
  norm_num [ordinary]


private theorem logarithm : 1.5568492531052 ≤ log (5.74385099998851-1) := by
  have h2 : 0.69314718055994 ≤ log 2 := by
    have h := Real.sum_range_le_log_div (show 0 ≤ (1/3:ℝ) by norm_num) (by norm_num) 15
    rw [show (1+1/3)/(1-1/3:ℝ) = 2 by norm_num] at h
    norm_num [sum_range_succ] at h
    linarith only [h]
  let x : ℝ := 74385099998851/874385099998851
  have h := Real.sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 7
  rw [show (1+x)/(1-x) = (5.74385099998851-1)/2^2 by norm_num [x],
    log_div (by norm_num) (by norm_num), log_pow] at h
  norm_num [sum_range_succ, x] at h
  linarith only [h, h2]

private theorem root_buch : 0.99977892596720 ≤ buchstabf cBuchstab 5.74385099998851 := by
  rw [buchstabf_eq_on_4_6 _ (by norm_num) (by norm_num)]
  exact le_trans (by norm_num)
    (mul_le_mul (div_le_div_of_nonneg_right Article169.R70A08.c_lower (by norm_num : (0:ℝ) ≤ 5.74385099998851))
      (add_le_add logarithm correction) (by norm_num) (div_nonneg cBuchstab_pos.le (by norm_num)))

private theorem root_factor (hn : threshold ≤ N) :
    0.99977892596719 ≤ Kernel53.factor false N ordinary (radius N) := by
  have he : 25000 * Mertens52.eps ≤ 1 / 10^14 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 9995))
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, parameter hn]
  linarith only [root_buch, he]

private theorem root_tail (hn : threshold ≤ N) :
    |test false N 1 ordinary (radius N) (realAP N) -
      Ux17.center false N 1 ordinary (radius N)| ≤ totalErr N - markedErr N := by
  let P := (modulus (small N ordinary)).divisors
  let w := Kernel53.coeff false N ordinary (radius N)
  let R := P.filter fun q ↦ w q ≠ 0
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hs : Ideal53.separated N 1 ordinary := fun _ _ ↦ Nat.coprime_one_left _
  have hb : T04.width N ordinary (radius N) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have h0 : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    change T17.pre N ordinary * Kernel53.level N ordinary (radius N) ≤ _
    rw [level_eq hn,radius]
    refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
    rw [← rpow_add h0]
    norm_num
  have hsub : R ⊆ Wider51.slice N \ marked N := by
    intro q hq
    obtain ⟨hp, hw'⟩ := mem_filter.mp hq
    have hd := (Nat.mem_divisors.mp hp).1
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hle := (T17.coeff_bounds (D := radius N) hn ho false hp).2 hw'
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp,
      Nat.le_floor (hle.le.trans hb)⟩, Nat.Coprime.of_dvd_left hd hpc⟩,
      fun h ↦ (mem_filter.mp h).2 hd⟩
  rw [test_eq hs, totalErr, markedErr, ← sum_sdiff_eq_sub
    (show marked N ⊆ Wider51.slice N from filter_subset _ _)]
  simp only [Nat.lcm_one_left]
  calc
    _ ≤ ∑ q ∈ P, |w q * Ux17.E N q| := abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ R, |w q * Ux17.E N q| := by
      symm
      refine sum_subset (filter_subset _ _) fun q h hq ↦ ?_
      rw [show w q = 0 from not_ne_iff.mp (fun ne ↦ hq (mem_filter.mpr ⟨h,ne⟩)),
        zero_mul, abs_zero]
    _ ≤ ∑ q ∈ R, |Ux17.E N q| := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (T17.coeff_bounds (D := radius N) hn ho false (mem_filter.mp hq).1).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

theorem root_lower (hn : threshold ≤ N) (he : Even N) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) + markedErr N -
      1.00000000000001 * totalErr N ≤ Book52.sift N ordinary := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ totalErr N :=
    single_le_sum (f := fun q ↦ |Ux17.E N q|) (fun _ _ ↦ abs_nonneg _) hi
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h := (abs_le.mp (root_tail hn)).1
  rw [Ux17.center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [h,hm,(abs_le.mp hk).1,
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]


end Root

open private Article169.BQ16.diag_eq from Route60.Q16
open private Article169.BM17.in_early from Route57.M17
open private Article169.Next75A17.fee_bound Article169.Next75A17.same from Next75A17

/-- The favourable part of the discrepancy on the pure pair row. -/
def plus00 (N : ℕ) := ∑ t ∈ (J12a.band N 0).powersetCard 2, max (0:ℝ)
    (Kernel53.test false N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) -
       Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N))

theorem plus_nonneg (N : ℕ) : 0 ≤ plus00 N := sum_nonneg fun _ _ ↦ le_max_left _ _

theorem price00 (hn : threshold ≤ N) (he : Even N) :
    0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N - Article169.Next75A17.fee N 0 ≤
      BQ16.diag N 0 := by
  rw [Article169.BQ16.diag_eq N (by decide : 0 < 3)]
  let S := (J12a.band N 0).powersetCard 2
  have hs : S ⊆ Duo55.duo N := by
    intro t ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BM17.in_early (ht hx),hc⟩
  have herr : (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ Article169.Next75A17.fee N 0 :=
    Article169.Next75A17.fee_bound (fun _ hx ↦ mem_union_left _ (hs hx)) (Article169.Next75A17.same N 0)
  have hm : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    refine (mul_le_mul_of_nonneg_right (R70A08.factor00 hn)
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  refine (sub_le_sub (add_le_add hm le_rfl) herr).trans ?_
  unfold plus00
  unfold S
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold BG08.loss
  rcases max_choice (0:ℝ) (Kernel53.test false N (modulus t) ordinary (BE07.radius N t)
    (Kernel53.realAP N) - Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N))
    with h|h
  · rw [h]
    linarith only [neg_le_abs (Kernel53.test false N (modulus t) ordinary (BE07.radius N t)
      (Kernel53.realAP N) - Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N))]
  · rw [h]
    linarith only [le_abs_self (Kernel53.test false N (modulus t) ordinary (BE07.radius N t)
      (Kernel53.realAP N) - Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N))]


open Anchor57
theorem surplus_signed (hn : threshold ≤ N) (he : Even N) :
    0.961107005998015884 * (H N + 0.999999999999 * (H N / log N)) + 0.356 * plus00 N +
      0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N -
      0.17800000000000356 * totalErr N - 0.178 * Base58.triples N ≤ Unified77.total N := by
  rw [Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * plus00 N - Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,net_eq N,price_net hn he,hp,div_nonneg hp.le (log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint hn he,A77N04.gain_rows hn he,root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he, Band55.total_nonneg N]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.961107005998015884 * (H N + 0.999999999999 * (H N / log N)) -
      0.17800000000000356 * totalErr N - 0.178 * Base58.triples N ≤ Unified77.total N := by
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [surplus_signed hn he, ht, plus_nonneg N, Article169.A77N04.tail_nn N]

#print axioms root_lower
#print axioms price00
#print axioms joint
#print axioms lower

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.price_loss Article169.Next75A17.together from Next75A17
open private Article169.A77N17.reserve Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr single_price joint_error)
set_option maxHeartbeats 30000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.623451302300778458411801056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold cap Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, Article169.A77N17.reserve hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root_lower hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.Next75A17.price_loss N, Article169.Next75A17.together N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    65.064277384257460908 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem sieve_signed (hn : threshold ≤ N) (he : Even N) :
    65.064277384257460908 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      40.504052400000405040524 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N ≤
      Budget64.S N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  linarith only [directional hn he,A77N10.joint_error hn he,A77N10.partition N,h',
    (le_max_right _ _).trans h]


theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    65.064277384257460908 * H N - 40.504052400000585040524 * totalErr N ≤ Budget64.S N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [sieve_signed hn he, R70A12.marked_le N, hf,hp,hs, plus_nonneg N,
    A77N10.window_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem sieve_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.064277384257460907 * H N < Budget64.S N := by
  linarith only [floor_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    65.064277384257460907 * H N < Budget64.S N ∧
    Joint.Pooled N 1.626784549201286290 ∧ Budget64.rowFee N ≤ 1.626784549201286290 ∧
    Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hs := sieve_lower hn he hb
  have hj : Joint.Pooled N 1.626784549201286290 := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold Budget64.S at hs
    unfold R
    linarith only [hs,hp]
  exact ⟨hs,hj,(Budget64.exact_rows hn _).mp hj,Sieve77.pooled_of_error hn he
    (by linarith only [hp,Band55.small_error hn hb])⟩


#print axioms directional
#print axioms sieve_signed
#print axioms eventual

section Short
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.separated
  Article169.A77N16.separate0 Article169.A77N16.Good Article169.A77N16.join
  Article169.A77N16.early_good Article169.A77N16.good3 Article169.A77N16.shared_nn
  Article169.A77N16.raw Article169.A77N16.exact0 from A77N16
open private Article169.R71A12.family Article169.R71A12.subset from R71A12
open private Article169.A76N13.family Article169.A76N13.valid from A76N13
open private Article169.Dual69.early from Dual69
open private Article169.BQ14.apart from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13

private theorem common (hn : threshold ≤ N) (he : Even N) :
    Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N) ≤ 1.00000000000001 * totalErr N := by
  have hd (i : ℕ) (hi : 3 ≤ i) : Disjoint (Article169.R71A12.family N)
      (Article169.A76N13.family N i) := by
    refine Article169.A77N16.separated (Article169.BQ14.apart N).symm ?_
    refine disjoint_left.mpr fun q h g => ?_
    have hx := (mem_filter.mp (mem_sdiff.mp h).1).2
    have hy := (mem_filter.mp g).2
    omega
  have hh (i j : ℕ) (hi : i ≠ 0) (h : i ≠ j) : Disjoint (Article169.A76N13.family N i)
      (Article169.A76N13.family N j) :=
    Article169.A77N16.separated (Article169.BQ13.bands_disjoint hi) (Article169.BQ13.bands_disjoint h)
  have hz (i : ℕ) (hi : i ≠ 0) : Disjoint (Article169.A76N13.family N i) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ13.bands_disjoint hi)
  have hz' : Disjoint (Article169.R71A12.family N) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ14.apart N).symm
  have d4 := disjoint_union_left.mpr ⟨hd 4 (by decide),hh 3 4 (by decide) (by decide)⟩
  have d5 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 5 (by decide),hh 3 5 (by decide) (by decide)⟩,hh 4 5 (by decide) (by decide)⟩
  have d0 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hz',hz 3 (by decide)⟩,hz 4 (by decide)⟩,hz 5 (by decide)⟩
  have h4 : Article169.A77N16.Good N (Article169.A76N13.family N 4) := Article169.A76N13.valid hn (Or.inl rfl)
  have h5 : Article169.A77N16.Good N (Article169.A76N13.family N 5) := Article169.A76N13.valid hn (Or.inr rfl)
  have h0 : Article169.A77N16.Good N (Triple67.window N) := Article169.A77N16.early_good hn (fun _ h => Article169.Dual69.early h)
  have h := Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.early_good hn (Article169.R71A12.subset N)) (Article169.A77N16.good3 hn)) h4) h5) h0
  unfold Article169.A77N16.shared Article169.A77N16.loss
  rw [← sum_union (hd 3 (by decide)),← sum_union d4,← sum_union d5,← sum_union d0,
    show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num]
  refine BM17.mixed_abs_sum (D := BE07.radius N) hn h.1 h.2 false (by norm_num) ?_
  intro t _
  have hv := (T10.density_le hn he (le_refl ordinary)).trans
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
  exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
    ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))


/-- Combine before eliminating the actual 000 count. The upper triple
error is still free to pay for the three mixed terms of Pair77.spent. -/
theorem count_signed (hn : threshold ≤ N) (he : Even N) :
    6.021757528522214968 * H N + 6.029252810252200664 * (H N / log N) +
      2 * plus00 N + Next75A17.tripleErr N - 27.674 * totalErr N -
      Surplus77.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  unfold Surplus77.cost
  have hp := P13.hpos (above hn)
  linarith only [surplus_signed hn he, Unified77.book hn, Article169.A77N16.raw hn he,
    Article169.A77N16.exact0 hn he, common hn he, Article169.A77N16.shared_nn N,
    Article169.A77N04.tail_nn N, hp, div_nonneg hp.le (log_natCast_nonneg N),
    Band55.total_nonneg N]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.021757528522214968 * H N + 6.029252810252200664 * (H N / log N) -
      27.674 * totalErr N - Surplus77.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [count_signed hn he,plus_nonneg N,ht]

end Short
#print axioms count

section Pair
open BQ16
variable {j : ℕ}
open private Article169.BE07.cap_nonneg from Route56.E07
open private Article169.BQ16.keys Article169.BQ16.cross_eq Article169.BQ16.diag_eq
  Article169.BQ16.apart Article169.BQ16.inject Article169.BQ16.acts
  Article169.BQ16.early from Route60.Q16
open private Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri21_local from Side75A17
open private Article169.R70A16.loss from R70A16
private def pairCost (i j : ℕ) : ℚ := BE07.cap i j * BL09.width i * BL09.width j

private theorem base_nn (N : ℕ) (he : Even N) : 0 ≤ BE11.base N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

private theorem price_upper (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ Duo55.duo N) {c : ℝ} (_hc : 0 ≤ c)
    (hf : ∀ t ∈ S, Kernel53.factor true N ordinary (BE07.radius N t) ≤ c) :
    (∑ t ∈ S, Article169.BQ16.acts N t) ≤ BE11.base N * c *
      (∑ t ∈ S, 1 / ((modulus t).totient:ℝ)) + 1.00000000000001 * totalErr N := by
  let err (t : Finset ℕ) :=
    |Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) -
      Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)|
  have herr : (∑ t ∈ S, err t) ≤ 1.00000000000001 * totalErr N := by
    rw [show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht => BD08.fits_some hn (hs ht))
      (fun _ ht => BE07.support hn (hs ht)) true (by norm_num) ?_
    intro t _
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  refine le_trans ?_ (add_le_add le_rfl herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have h : Article169.BQ16.acts N t ≤
      Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N) + err t := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine h.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf t ht) (base_nn N he))
    (by positivity : 0 ≤ 1/((modulus t).totient:ℝ)))
  exact le_of_eq (by unfold Ideal53.price BE11.base; ring)

private theorem mass_nonneg (hn : threshold ≤ N) (_hi : i < 3) :
    0 ≤ Z10.mass (J12a.band N i) := by
  refine sum_nonneg fun q hq => div_nonneg zero_le_one (sub_nonneg.mpr ?_)
  exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le

private theorem cross_upper (hn : threshold ≤ N) (he : Even N)
    (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    cross N i j ≤ (pairCost i j:ℝ) * BE11.base N + 1.00000000000001 * totalErr N := by
  rw [Article169.BQ16.cross_eq hi hj hne N]
  have hc := Article169.BE07.cap_nonneg hi hj
  refine le_trans (price_upper hn he ?_ hc ?_) (add_le_add ?_ le_rfl)
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h|h
    · rw [h]; exact Article169.BQ16.early hi hp
    · rw [mem_singleton.mp h]; exact Article169.BQ16.early hj hq
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact BE07.factor hn hi hj hp hq (Article169.BQ16.apart hne hp hq)
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),sum_product]
    have h1 : Z10.mass (J12a.band N i) ≤ (BL09.width i:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h2 : Z10.mass (J12a.band N j) ≤ (BL09.width j:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h := mul_le_mul h1 h2 (mass_nonneg hn hj) ((mass_nonneg hn hi).trans h1)
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ h)
      (mul_nonneg (base_nn N he) hc)) (le_of_eq (by unfold pairCost; push_cast; ring))
    rw [← BD11.cross N hne]
    refine le_of_eq (sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_)
    dsimp only
    rw [modulus,prod_pair (Article169.BQ16.apart hne hp hq)]

private theorem diag_upper (hn : threshold ≤ N) (he : Even N) (hi : i < 3) :
    diag N i ≤ (pairCost i i:ℝ) / 2 * BE11.base N + 1.00000000000001 * totalErr N := by
  rw [Article169.BQ16.diag_eq N hi]
  have hc := Article169.BE07.cap_nonneg hi hi
  refine le_trans (price_upper hn he ?_ hc ?_) (add_le_add ?_ le_rfl)
  · intro t ht
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun p hp => Article169.BQ16.early hi (hs hp),hc'⟩
  · intro t ht
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc'
    exact BE07.factor hn hi hi (hs (mem_insert_self _ _))
      (hs (mem_insert_of_mem (mem_singleton_self _))) hpq
  · have h1 : Z10.mass (J12a.band N i) ≤ (BL09.width i:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h2 := (BD11.layers (J12a.band N i) (fun q hq =>
      (Prime55.facts hn (mem_filter.mp hq).1).1)).2
    have hh : Z10.layer (J12a.band N i) 2 ≤ (BL09.width i:ℝ)^2 / 2 := by
      have h3 : 0 ≤ ∑ p ∈ J12a.band N i, (1/((p:ℝ)-1))^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      linarith only [h2,h3,pow_le_pow_left₀ (mass_nonneg hn hi) h1 2]
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (base_nn N he) hc)).trans_eq
      (by unfold pairCost; push_cast; ring)


private theorem part (N : ℕ) (k : ℕ) :
    Article169.R70A16.loss N (fun x ↦ x = k) ≤ Next75A17.tripleErr N := by
  unfold Article169.R70A16.loss Next75A17.tripleErr
  refine sum_le_sum fun t _ ↦ ?_
  split
  · exact le_rfl
  · exact abs_nonneg _


open private Article169.R70A16.code Article169.R70A16.code_band Article169.R70A16.local_sieve from R70A16
open private Article169.BN17.full Article169.BN17.main_le Article169.BN17.offset_le
  Article169.BN17.price Article169.BN17.mass Article169.BN17.band from Route58.N17

private theorem cube2 (hn : threshold ≤ N) (he : Even N) :
    Fine66.cube N 2 ≤ 0.00075593 * BE11.base N +
      Article169.R70A16.loss N (fun x ↦ x = 0) := by
  let S := J12a.band N 2
  have hs : S ⊆ Duo55.early N := fun _ h ↦ Article169.BQ16.early (by decide : 2 < 3) h
  have hm : Z10.mass S ≤ 0.118247828 := by
    refine (BL09.band_numeric hn (by decide : 2 < 16)).trans ?_
    norm_num [BL09.width,List.getD]
  have hj : Article169.BN17.mass N S ≤ 0.004708631334 := by
    refine (Article169.BN17.band hn (by decide : 2 < 16) (BD11.band2 hn)).trans ?_
    norm_num [Range52.edge,Tables.edges,List.getD,ordinary]
  have hk : Article169.BN17.price Article169.BN17.full 0.118247828 0.004708631334 ≤
      6 * 0.00075593 := by norm_num [Article169.BN17.price,Article169.BN17.full]
  have hsub : S.powersetCard 3 ⊆ (Duo55.early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs,hc⟩
  have hc : ∀ t ∈ S.powersetCard 3, Article169.R70A16.code N t = 0 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band (i := 2) h,hc]
    decide
  have hu := Article169.BN17.main_le Article169.BN17.full hn he hs
    (fun _ hp ↦ Article169.BN17.offset_le hn (hs hp) (BD06.label hn (hs hp)).le) hm hj hk
  change BP12.third N S ≤ _
  refine le_trans (le_of_eq ?_) ((Article169.R70A16.local_sieve hn he hsub
    (P := fun x ↦ x = 0) hc).trans (add_le_add hu le_rfl))
  simp only [BP12.third, ← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := S.powersetCard 3)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_boole, ← card_powersetCard]
  have hpr (q : ℕ) (hq : q ∈ S) := BD05.early_prime N q (hs hq)
  congr 2
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨ht,hc⟩
    have hh : t ⊆ S := ht.trans (filter_subset _ _)
    exact ⟨⟨hh,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (hh hq))).mp
      (fun _ hq ↦ (mem_filter.mp (ht hq)).2)⟩
  · rintro ⟨⟨ht,hc⟩,hd⟩
    have hh := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (ht hq))).mpr hd
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨ht hq, hh q hq⟩,hc⟩


private theorem save (N : ℕ) (k : ℕ) (hk : k ≠ 0) :
    Article169.R70A16.loss N (fun x ↦ x = 0) + Article169.R70A16.loss N (fun x ↦ x = k)
      ≤ Next75A17.tripleErr N := by
  unfold Article169.R70A16.loss Next75A17.tripleErr
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  split_ifs with h h' h'
  · exact (hk (h'.symm.trans h)).elim
  · rw [add_zero]
  · rw [zero_add]
  · rw [zero_add]; exact abs_nonneg _

theorem spent (hn : threshold ≤ N) (he : Even N) :
    Pair77.spent N ≤ 0.024419461230692830 * H N + 0.121500000000002 * totalErr N +
      0.1245 * Next75A17.tripleErr N := by
  have n : 12.902353 * (0.0555*pairCost 1 1 / 2 + 0.0405*pairCost 1 2 + 0.0255*pairCost 2 2 / 2) ≤
      (0.020287206663338227:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr n
  push_cast at hc
  have ht := cube2 hn he
  rw [Pair77.spent_eq]
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  have hb := base_nn N he
  have h1 := Article169.Side75A17.cube1_local hn he
  have h2 := Article169.Side75A17.tri12_local hn he
  have h3 := Article169.Side75A17.tri21_local hn he
  change Fine66.cube N 1 ≤ 0.0041094157485181/6 * BE11.base N + _ at h1
  change Fine66.tri N 1 2 ≤ 0.0041944511538540/2 * BE11.base N + _ at h2
  change Fine66.tri N 2 1 ≤ 0.0041309059207621/2 * BE11.base N + _ at h3
  linarith only [diag_upper hn he (by decide : 1 < 3),
    cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    diag_upper hn he (by decide : 2 < 3),
    mul_le_mul_of_nonneg_right hc (base_nn N he),
    (show BE11.base N ≤ 12.902353 * H N from Integrated56.product hn he),
    h1,h2,h3,part N 1,part N 2,part N 3,save N 1 (by decide),save N 2 (by decide),save N 3 (by decide),ht,P13.hpos (above hn),Band55.total_nonneg N]


theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    5.341052793002662416 * H N + 6.029252810252200664 * (H N / Real.log N) + 2 * plus00 N -
      30.191585 * totalErr N - Pair77.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := count_signed hn he
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Surplus77.cost at h
  unfold Pair77.cost
  linarith only [h,Pair77.strip hn he,Pair77.separate hn,spent hn he,ht,
    Band55.total_nonneg N,P13.hpos (above hn)]

theorem pair_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.087614384317293105 * H N + 6.029252810252200664 * (H N / Real.log N) + 2 * plus00 N -
      Pair77.cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [pair_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]
end Pair
#print axioms spent
#print axioms pair_count
#print axioms pair_eventual

end Article169.A78N17
