import Best91
import B90N18
import Close91
import Projection91

/-! The singleton debit and the full marked sum use one common density.
Apply the lower bound only after taking their signed combination. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A92N18
open Finset Real Sift V04 Charge55 GoldbachBelowTwo.Sieve
open A90N18 (Y Y_lt M marked joint_product)
open C89N02 (term splitBand)
variable {N q : ℕ} {a b : ℝ}

open B90N06 (reciprocalBranch)

open R70A12 (wide mult)
open A90N18 (reciprocal_high)
open B90N18 (edge value)
open private Article169.B90N18.fine_moment from B90N18
open private Article169.R66A17.block Article169.R66A17.bounds
  Article169.R66A17.subset_block Article169.R66A17.reciprocal_lower from R66A17
open private Article169.B90N06.Delay.ordinary_le from B90N06
open private Article169.B90N06.k from B90N06

/- The two existing certificates have different sieve constants. Transfer
the analytic constant before applying the secant, without changing any node. -/
def cellCost (a b : ℝ) :=
  (3.56214483598342 / 11.49) / ((0.499899999999-a)*(0.499899999999-b)) *
    (b-a+1/10^28 - (a+b-0.499899999999) * (2*((b-a)/(b+a)) - 2/10^12) +
      0.02 * (2*((b-a)/(b+a))^3 / (1-((b-a)/(b+a))^2) + 3/10^12))


/-- For c = a+b-D the coefficient of the reciprocal sum is -c.
Add and subtract 0.02 to hold the sign on the entire longer grid. -/
theorem cell (hn : threshold ≤ N) (ha : 0.24125 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∑ q ∈ band N a b, term N q) ≤ cellCost a b := by
  let c := a+b-0.499899999999
  let m := (3.56214483598342 / 11.49) / ((0.499899999999-a)*(0.499899999999-b))
  have hc : 0 ≤ c + 0.02 := by unfold c; linarith only [ha,hab]
  have ha' : 0 < 0.499899999999-a := by linarith only [hab,hb]
  have hb' : 0 < 0.499899999999-b := by linarith only [hb]
  have hm : 0 ≤ m := by unfold m; positivity
  have h1 := Article169.B90N18.fine_moment hn (by linarith only [ha] : 0.01 ≤ a) hab
  have h2 := Article169.R66A17.reciprocal_lower hn (by linarith only [ha] : 0.01 ≤ a)
    hab (by linarith only [hb])
  have h3 := reciprocal_high hn (by linarith only [ha] : 0.01 ≤ a) hab
  refine le_trans (b := m * ((∑ q ∈ Article169.R66A17.block N a b, size N q / ((q:ℝ)-1)) -
      c * ∑ q ∈ Article169.R66A17.block N a b, 1 / ((q:ℝ)-1))) ?_ ?_
  swap
  · unfold cellCost
    apply mul_le_mul_of_nonneg_left _ hm
    have hh := mul_le_mul_of_nonneg_left h2 hc
    unfold c at hh ⊢
    linarith only [h1,hh,h3]
  unfold c
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset_of_nonneg
    (Article169.R66A17.subset_block hn) ?_)
  · obtain ⟨hp0,_,hl,hr⟩ := mem_band.mp hq
    have hp := (mem_filter.mp hp0).2
    have hx : 0 < 0.499899999999 - size N q := by linarith only [hr,hb]
    rw [term,mul_one_div,← sub_div,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    refine (reciprocalBranch hn hp (ha.trans hl) (hr.trans_le hb)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hx (mul_pos ha' hb')]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)]
  · intro q hq _
    obtain ⟨hp,hl,_⟩ := Article169.R66A17.bounds hn hq
    rw [mul_one_div,← sub_div]
    exact mul_nonneg hm (div_nonneg (by linarith only [hl,hb])
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))

theorem partialGrid (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 2048) :
    (∑ q ∈ band N 0.24125 (edge n), term N q) ≤ Article169.B90N06.k * ((∑ i ∈ range n, value i : ℚ) : ℝ) := by
  induction n with
  | zero =>
    have hz : ((edge 0:ℚ):ℝ) = 0.24125 := by norm_num [edge]
    simp [hz,band]
  | succ n ih =>
    have hh : (n:ℝ) + 1 ≤ 2048 := by exact_mod_cast h
    have h0 : 0.24125 ≤ (edge n:ℝ) := by
      unfold edge; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (edge n:ℝ) ≤ (edge (n+1):ℝ) := by unfold edge; push_cast; linarith
    have h2 : (edge (n+1):ℝ) ≤ 1/3 := by unfold edge; push_cast; linarith only [hh]
    rw [splitBand h0 h1, sum_range_succ, Rat.cast_add,mul_add]
    refine add_le_add (ih (by omega)) ?_
    have hc := cell hn h0 h1 h2
    unfold value
    dsimp only
    push_cast
    refine hc.trans_eq ?_
    unfold Article169.B90N06.k cellCost
    ring


theorem upperBands (hn : threshold ≤ N) :
    (∑ q ∈ band N 0.24125 Y, term N q) ≤ 0.415972378792070150118 := by
  have h := (partialGrid hn 2048 le_rfl).trans (mul_le_mul_of_nonneg_left
    ((Rat.cast_le (K:=ℝ)).mpr B90N18.numeric) (by norm_num [Article169.B90N06.k]))
  rw [show ((edge 2048:ℚ):ℝ) = Y by norm_num [edge,Y]] at h
  exact h.trans (by norm_num [Article169.B90N06.k])

#print axioms upperBands

namespace Delay
variable {i : ℕ}
attribute [local irreducible] Mertens52.eps
open private Article169.B90N18.Micro.node
  Article169.B90N18.Micro.arg
  Article169.B90N18.Micro.u
  Article169.B90N18.Micro.area
  Article169.B90N18.Micro.vertex
  Article169.B90N18.Micro.slope
  Article169.B90N18.Micro.intc
  Article169.B90N18.Micro.high
  Article169.B90N18.Micro.bill
  Article169.B90N18.Micro.endpoints
  Article169.B90N18.Micro.lines
  Article169.B90N18.Micro.total
  Article169.B90N18.Micro.integral
  Article169.B90N18.Micro.rec_upper
  Article169.B90N18.Micro.levelAt
  Article169.B90N18.Micro.level_eq from B90N18

private lemma kpos : 0 ≤ Article169.B90N06.k := by norm_num [Article169.B90N06.k]
private lemma rescale : cBuchstab ≤ Article169.B90N06.k * 3.5621452 :=
  A90N06.c_upper.trans (by norm_num [Article169.B90N06.k])

private theorem upper (hi : i ≤ 3072) :
    buchstabF cBuchstab (Article169.B90N18.Micro.arg i) ≤ Article169.B90N06.k * ((Article169.B90N18.Micro.vertex i : ℝ) - 1/10^12) := by
  obtain ⟨ha,hb,hn,he,hv⟩ := Article169.B90N18.Micro.endpoints i (mem_range.mpr (by omega))
  have ha' : (2:ℝ) ≤ Article169.B90N18.Micro.arg i := by exact_mod_cast ha
  have hp : (0:ℝ) < Article169.B90N18.Micro.arg i := by linarith only [ha']
  have hy : (0:ℝ) ≤ Article169.B90N18.Micro.area i := by exact_mod_cast hn
  have hv' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at hv'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hv') kpos)
  rw [← mul_assoc,← mul_div_assoc]
  have hk := kpos
  by_cases h : Article169.B90N18.Micro.arg i ≤ 3
  · rw [buchstabF_on_zero_three _ hp (by exact_mod_cast h)]
    exact (div_le_div_of_nonneg_right rescale hp.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy))
  · have h3 := lt_of_not_ge h
    have hJ := Article169.B90N18.Micro.integral i hi
    rw [he h3, Rat.cast_sub, Rat.cast_one] at hJ
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h3.le) (by exact_mod_cast hb)]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
      (div_nonneg cBuchstab_pos.le hp.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right rescale hp.le)
          (by positivity))

private theorem linear (hi : i < 3072) {x : ℝ}
    (hl : (Article169.B90N18.Micro.node i:ℝ) ≤ x) (hr : x ≤ (Article169.B90N18.Micro.node (i+1):ℝ)) :
    0 < Article169.B90N18.Micro.levelAt x ∧ buchstabF cBuchstab (Article169.B90N18.Micro.levelAt x) ≤
      Article169.B90N06.k * ((Article169.B90N18.Micro.intc i:ℝ) - 1/10^12 + (Article169.B90N18.Micro.slope i:ℝ) * x) := by
  have ha : (2:ℝ) ≤ Article169.B90N18.Micro.arg (i+1) := by
    exact_mod_cast (Article169.B90N18.Micro.endpoints (i+1) (mem_range.mpr (by omega))).1
  have hl' : (Article169.B90N18.Micro.arg (i+1):ℝ) ≤ Article169.B90N18.Micro.levelAt x := by
    rw [Article169.B90N18.Micro.level_eq]
    unfold Article169.B90N18.Micro.levelAt
    linarith only [hr]
  have hr' : Article169.B90N18.Micro.levelAt x ≤ (Article169.B90N18.Micro.arg i:ℝ) := by
    rw [Article169.B90N18.Micro.level_eq]
    unfold Article169.B90N18.Micro.levelAt
    linarith only [hl]
  obtain ⟨hm,_,hL,hR,_⟩ := Article169.B90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.B90N18.Micro.slope i := by exact_mod_cast hm
  have hL' := (Rat.cast_le (K := ℝ)).mpr hL
  have hR' := (Rat.cast_le (K := ℝ)).mpr hR
  push_cast at hL' hR'
  have hk := kpos
  let w := Article169.B90N06.k * (Article169.B90N18.Micro.slope i:ℝ) * (100/1149)
  let v := Article169.B90N06.k * ((Article169.B90N18.Micro.intc i:ℝ) - 1/10^12 + (Article169.B90N18.Micro.slope i:ℝ)*0.499899999999)
  have repr (t : ℝ) : Article169.B90N06.k * ((Article169.B90N18.Micro.intc i:ℝ) - 1/10^12 + (Article169.B90N18.Micro.slope i:ℝ)*t) =
      v - w * Article169.B90N18.Micro.levelAt t := by unfold w v Article169.B90N18.Micro.levelAt; ring
  refine ⟨by linarith only [ha,hl'], ?_⟩
  rw [repr]
  apply BE15.secant (by unfold w; positivity) ha hl' hr'
  · rw [Article169.B90N18.Micro.level_eq, ← repr, ← Article169.B90N18.Micro.level_eq]
    linarith only [upper (show i+1 ≤ 3072 from hi),mul_le_mul_of_nonneg_left hR' hk]
  · rw [Article169.B90N18.Micro.level_eq, ← repr, ← Article169.B90N18.Micro.level_eq]
    linarith only [upper hi.le,mul_le_mul_of_nonneg_left hL' hk]

private theorem factor (hn : threshold ≤ N) (hi : i < 3072) (hq : q.Prime)
    (hl : (Article169.B90N18.Micro.node i:ℝ) ≤ size N q) (hu : size N q < (Article169.B90N18.Micro.node (i+1):ℝ)) :
    mult N q ≤ Article169.B90N06.k * ((Article169.B90N18.Micro.intc i:ℝ) + (Article169.B90N18.Micro.slope i:ℝ) * size N q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have h0 := zero_lt_one.trans hN
  have hd : (N:ℝ)^(0.499899999999 - size N q) ≤ wide N q := by
    rw [wide, rpow_sub h0, show (N:ℝ)^(size N q) = q by
      rw [rpow_def_of_pos h0, size, mul_div_cancel₀ _ (log_pos hN).ne', exp_log hp]]
  obtain ⟨ht,hF⟩ := linear hi hl hu.le
  refine (Article169.B90N06.Delay.ordinary_le hn hd ht
    (by unfold Article169.B90N18.Micro.levelAt ordinary; exact le_of_eq (by ring)) hF).trans ?_
  have hk : 1/10^14 ≤ Article169.B90N06.k * (1/10^12) := by norm_num [Article169.B90N06.k]
  linarith only [hk]

private theorem cost (hn : threshold ≤ N) (hi : i < 3072) :
    (∑ q ∈ band N (Article169.B90N18.Micro.node i) (Article169.B90N18.Micro.node (i+1)), term N q) ≤ Article169.B90N06.k * (Article169.B90N18.Micro.bill i:ℝ) := by
  have ha : 0.01 ≤ (Article169.B90N18.Micro.node i:ℝ) := by
    unfold Article169.B90N18.Micro.node; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hab : (Article169.B90N18.Micro.node i:ℝ) ≤ Article169.B90N18.Micro.node (i+1) := by unfold Article169.B90N18.Micro.node; push_cast; linarith
  obtain ⟨hm,hc,_,_,he⟩ := Article169.B90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.B90N18.Micro.slope i := by exact_mod_cast hm
  have hc' : (0:ℝ) ≤ Article169.B90N18.Micro.intc i := by exact_mod_cast hc
  have he' := (Rat.cast_le (K := ℝ)).mpr he
  unfold Article169.B90N18.Micro.high at he'
  dsimp only at he'
  push_cast at he'
  refine le_trans (b := Article169.B90N06.k * ∑ q ∈ Article169.R66A17.block N (Article169.B90N18.Micro.node i) (Article169.B90N18.Micro.node (i+1)),
    ((Article169.B90N18.Micro.intc i:ℝ) * (1/((q:ℝ)-1)) + (Article169.B90N18.Micro.slope i:ℝ) * (size N q/((q:ℝ)-1)))) ?_ ?_
  · rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset_of_nonneg
      (Article169.R66A17.subset_block hn) ?_)
    · obtain ⟨hp,_,hl,hu⟩ := mem_band.mp hq
      have pr := (mem_filter.mp hp).2
      exact (div_le_div_of_nonneg_right (factor hn hi pr hl hu)
        (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
    intro q hq _
    obtain ⟨hp,hl,_⟩ := Article169.R66A17.bounds hn hq
    have hq0 : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.one_le)
    have hq1 : 0 ≤ size N q := by linarith only [ha,hl]
    have hk := kpos
    positivity
  apply mul_le_mul_of_nonneg_left _ kpos
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (Article169.B90N18.Micro.rec_upper hn ha hab) hc')
    (mul_le_mul_of_nonneg_left (Article169.B90N18.fine_moment hn ha hab) hm')).trans he'

private theorem partial_cost (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 3072) :
    (∑ q ∈ band N ordinary (Article169.B90N18.Micro.node n), term N q) ≤ Article169.B90N06.k * ((∑ i ∈ range n, Article169.B90N18.Micro.bill i : ℚ) : ℝ) := by
  induction n with
  | zero =>
    have hz : ((Article169.B90N18.Micro.node 0:ℚ):ℝ) = ordinary := by norm_num [Article169.B90N18.Micro.node,ordinary]
    simp [hz,band]
  | succ n ih =>
    have h0 : ordinary ≤ (Article169.B90N18.Micro.node n:ℝ) := by
      unfold Article169.B90N18.Micro.node ordinary; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (Article169.B90N18.Micro.node n:ℝ) ≤ (Article169.B90N18.Micro.node (n+1):ℝ) := by unfold Article169.B90N18.Micro.node; push_cast; linarith
    rw [splitBand h0 h1,sum_range_succ,Rat.cast_add,mul_add]
    exact add_le_add (ih (by omega)) (cost hn h)

theorem early (hn : threshold ≤ N) :
    (∑ q ∈ band N ordinary 0.24125, term N q) ≤ 1.059408091652657719273 := by
  have h := (partial_cost hn 3072 le_rfl).trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr Article169.B90N18.Micro.total) kpos)
  rw [show ((Article169.B90N18.Micro.node 3072:ℚ):ℝ) = 0.24125 by norm_num [Article169.B90N18.Micro.node]] at h
  exact h.trans (by norm_num [Article169.B90N06.k])


#print axioms early

/- The anchor ends strictly inside cell 357. Integrate the same secant on
the partial cell, without extending it to node 358 or rounding the height. -/
private def partialLine (i : ℕ) (x : ℚ) :=
  Article169.B90N18.Micro.intc i *
    Article169.B90N18.Micro.high (Article169.B90N18.Micro.node i) x +
    Article169.B90N18.Micro.slope i * (x-Article169.B90N18.Micro.node i + 1/10^28)

private theorem cut_cost (hn : threshold ≤ N) (hi : i < 3072) {x : ℚ}
    (hab : (Article169.B90N18.Micro.node i:ℝ) ≤ x)
    (ht : (x:ℝ) ≤ Article169.B90N18.Micro.node (i+1)) :
    (∑ q ∈ band N (Article169.B90N18.Micro.node i) x, term N q) ≤
      Article169.B90N06.k * (partialLine i x:ℝ) := by
  have ha : 0.01 ≤ (Article169.B90N18.Micro.node i:ℝ) := by
    unfold Article169.B90N18.Micro.node; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨hm,hc,_⟩ := Article169.B90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.B90N18.Micro.slope i := by exact_mod_cast hm
  have hc' : (0:ℝ) ≤ Article169.B90N18.Micro.intc i := by exact_mod_cast hc
  refine le_trans (b := Article169.B90N06.k * ∑ q ∈ Article169.R66A17.block N (Article169.B90N18.Micro.node i) x,
    ((Article169.B90N18.Micro.intc i:ℝ) * (1/((q:ℝ)-1)) + (Article169.B90N18.Micro.slope i:ℝ) * (size N q/((q:ℝ)-1)))) ?_ ?_
  · rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset_of_nonneg
      (Article169.R66A17.subset_block hn) ?_)
    · obtain ⟨hp,_,hl,hu⟩ := mem_band.mp hq
      have pr := (mem_filter.mp hp).2
      exact (div_le_div_of_nonneg_right (factor hn hi pr hl (hu.trans_le ht))
        (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
    intro q hq _
    obtain ⟨hp,hl,_⟩ := Article169.R66A17.bounds hn hq
    have hq0 : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.one_le)
    have hq1 : 0 ≤ size N q := by linarith only [ha,hl]
    have hk := kpos
    positivity
  apply mul_le_mul_of_nonneg_left _ kpos
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold partialLine Article169.B90N18.Micro.high
  dsimp only
  push_cast
  exact (add_le_add (mul_le_mul_of_nonneg_left (Article169.B90N18.Micro.rec_upper hn ha hab) hc')
    (mul_le_mul_of_nonneg_left (Article169.B90N18.fine_moment hn ha hab) hm'))


set_option maxHeartbeats 100000000 in
private theorem prefix_num :
    (∑ i ∈ range 357, Article169.B90N18.Micro.bill i) + partialLine 357 0.105 ≤
      0.188531786433205404 := by decide +kernel

theorem prefix_grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N 0.105, term N q) ≤ 0.188531767166932454 := by
  have h0 : ordinary ≤ (Article169.B90N18.Micro.node 357:ℝ) := by
    norm_num [ordinary,Article169.B90N18.Micro.node]
  have h1 : (Article169.B90N18.Micro.node 357:ℝ) ≤ 0.105 := by
    norm_num [Article169.B90N18.Micro.node]
  have h2 : (0.105:ℝ) ≤ Article169.B90N18.Micro.node (357+1) := by
    norm_num [Article169.B90N18.Micro.node]
  have hx : ((0.105:ℚ):ℝ) = 0.105 := by norm_num
  have hp := cut_cost (x:=0.105) hn (by decide : 357 < 3072) (by rw [hx]; exact h1)
    (by rw [hx]; exact h2)
  rw [hx] at hp
  have hu := add_le_add (partial_cost hn 357 (by decide)) hp
  rw [← mul_add,← Rat.cast_add] at hu
  rw [marked,splitBand h0 h1]
  refine hu.trans ((mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr prefix_num) kpos).trans ?_)
  norm_num [Article169.B90N06.k]

#print axioms prefix_grid

private def rightLine (i : ℕ) (x : ℚ) :=
  Article169.B90N18.Micro.intc i *
    Article169.B90N18.Micro.high x (Article169.B90N18.Micro.node (i+1)) +
    Article169.B90N18.Micro.slope i * (Article169.B90N18.Micro.node (i+1)-x + 1/10^28)

private theorem right_cost (hn : threshold ≤ N) (hi : i < 3072) {x : ℚ}
    (hlow : (Article169.B90N18.Micro.node i:ℝ) ≤ x)
    (hab : (x:ℝ) ≤ Article169.B90N18.Micro.node (i+1)) :
    (∑ q ∈ band N x (Article169.B90N18.Micro.node (i+1)), term N q) ≤
      Article169.B90N06.k * (rightLine i x:ℝ) := by
  have ha : 0.01 ≤ (Article169.B90N18.Micro.node i:ℝ) := by
    unfold Article169.B90N18.Micro.node; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hx : 0.01 ≤ (x:ℝ) := ha.trans hlow
  obtain ⟨hm,hc,_⟩ := Article169.B90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.B90N18.Micro.slope i := by exact_mod_cast hm
  have hc' : (0:ℝ) ≤ Article169.B90N18.Micro.intc i := by exact_mod_cast hc
  refine le_trans (b := Article169.B90N06.k * ∑ q ∈ Article169.R66A17.block N x (Article169.B90N18.Micro.node (i+1)),
    ((Article169.B90N18.Micro.intc i:ℝ) * (1/((q:ℝ)-1)) + (Article169.B90N18.Micro.slope i:ℝ) * (size N q/((q:ℝ)-1)))) ?_ ?_
  · rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset_of_nonneg
      (Article169.R66A17.subset_block hn) ?_)
    · obtain ⟨hp,_,hl,hu⟩ := mem_band.mp hq
      have pr := (mem_filter.mp hp).2
      exact (div_le_div_of_nonneg_right (factor hn hi pr (hlow.trans hl) hu)
        (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
    intro q hq _
    obtain ⟨hp,hl,_⟩ := Article169.R66A17.bounds hn hq
    have hq0 : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.one_le)
    have hq1 : 0 ≤ size N q := by linarith only [hx,hl]
    have hk := kpos
    positivity
  apply mul_le_mul_of_nonneg_left _ kpos
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold rightLine Article169.B90N18.Micro.high
  dsimp only
  push_cast
  exact (add_le_add (mul_le_mul_of_nonneg_left (Article169.B90N18.Micro.rec_upper hn hx hab) hc')
    (mul_le_mul_of_nonneg_left (Article169.B90N18.fine_moment hn hx hab) hm'))



set_option maxHeartbeats 100000000 in
private theorem right_num :
    0.188531786432222871 ≤
      (∑ i ∈ range 358, Article169.B90N18.Micro.bill i) - rightLine 357 0.105 := by
  decide +kernel

private theorem after_cut (hn : threshold ≤ N) (n : ℕ) (hl : 358 ≤ n) (hu : n ≤ 3072) :
    (∑ q ∈ band N 0.105 (Article169.B90N18.Micro.node n), term N q) ≤
    Article169.B90N06.k * (((∑ i ∈ range n, Article169.B90N18.Micro.bill i) -
      ((∑ i ∈ range 358, Article169.B90N18.Micro.bill i) - rightLine 357 0.105) : ℚ) : ℝ) := by
  induction n, hl using Nat.le_induction with
  | base =>
    rw [sub_sub_cancel]
    have hp := right_cost (x:=0.105) hn (by decide : 357 < 3072)
      (by norm_num [Article169.B90N18.Micro.node]) (by norm_num [Article169.B90N18.Micro.node])
    rw [show ((0.105:ℚ):ℝ) = 0.105 by norm_num] at hp
    exact hp
  | succ n hn' ih =>
    have h0 : 0.105 ≤ (Article169.B90N18.Micro.node n:ℝ) := by
      have hc : (358:ℝ) ≤ n := by exact_mod_cast hn'
      unfold Article169.B90N18.Micro.node
      push_cast
      linarith only [hc]
    have h1 : (Article169.B90N18.Micro.node n:ℝ) ≤ Article169.B90N18.Micro.node (n+1) := by
      unfold Article169.B90N18.Micro.node
      push_cast
      linarith
    rw [splitBand h0 h1,sum_range_succ,add_sub_right_comm,Rat.cast_add,mul_add]
    exact add_le_add (ih (by omega)) (cost hn hu)

theorem suffix_grid (hn : threshold ≤ N) :
    (∑ q ∈ band N 0.105 0.24125, term N q) ≤ 0.8708763244867078 := by
  have hp := after_cut hn 3072 (by decide) le_rfl
  rw [show ((Article169.B90N18.Micro.node 3072:ℚ):ℝ) = 0.24125 by
    norm_num [Article169.B90N18.Micro.node]] at hp
  refine hp.trans ((mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr
    (sub_le_sub Article169.B90N18.Micro.total right_num)) kpos).trans ?_)
  norm_num [Article169.B90N06.k]

#print axioms suffix_grid

end Delay


theorem grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N Y, term N q) ≤ 1.475380470444727869391 := by
  rw [marked,splitBand (by norm_num [ordinary] : ordinary ≤ (0.24125:ℝ)) (by norm_num [Y])]
  linarith only [Delay.early hn,upperBands hn]

theorem joint_lower (hn : threshold ≤ N) (he : Even N) :
    6.763114344742192828 * H N < 2 * ((V20.survivors N).card:ℝ) - M N Y := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := joint_product hn he Y_lt.le
  have hg := mul_le_mul_of_nonneg_right (grid hn) hbase
  unfold BE11.base at hg h
  have hp := P13.hpos (above hn)
  linarith only [h,hg,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms joint_lower


/-- Identify the first label as the literal initial interval of the marks. -/
theorem same_first (hn : threshold ≤ N) : J12a.band N 0 = marked N 0.105 := by
  have h0 : Range52.edge 0 = ordinary := by
    unfold Range52.edge
    rw [show Tables.edges.getD 0 0 = 100/1149 by decide +kernel]
    norm_num [ordinary]
  have h1 : Range52.edge (0+1) = 0.105 := by
    unfold Range52.edge
    rw [show Tables.edges.getD (0+1) 0 = 21/200 by decide +kernel]
    norm_num
  apply Subset.antisymm
  · intro q hq
    have hb := BL09.band_subset hn (by decide : 0 < 16) hq
    rw [h0,h1] at hb
    obtain ⟨pr,hl,hu⟩ := Article169.R66A17.bounds hn hb
    have hp := (mem_filter.mp hq).1
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hlt : (q:ℝ) < N := (Prime55.facts hn hp).2.2.2.trans_le
      ((rpow_le_rpow_of_exponent_le hN (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (rpow_one _))
    exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hlt),pr⟩,
      (mem_filter.mp hp).2,hl,hu⟩
  rw [BD11.band_eq hn (by decide : 0 < 16),h0,h1]
  exact fun _ hq ↦ mem_filter.mpr ⟨Article169.R66A17.subset_block hn hq,(mem_band.mp hq).2.1⟩

theorem singleton_identity (hn : threshold ≤ N) :
    J12a.bandCount N 0 = M N 0.105 := by
  rw [Band55.count_band,same_first hn,A90N18.count_eq]

theorem first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 0.188531767166932454 * BE11.base N + B76N17.singleErr N := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr : (∑ q ∈ J12a.band N 0, excess N (wide N) q) ≤ B76N17.singleErr N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  have hm : (∑ q ∈ J12a.band N 0, term N q) ≤ 0.188531767166932454 := by
    rw [same_first hn]
    exact Delay.prefix_grid hn
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm hp) herr)
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun q hq => C89N02.upper_test hn he (Prime55.facts hn (hs hq)).1


#print axioms singleton_identity
#print axioms first

def scored (N : ℕ) :=
  2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3

/-- Keep a common base through the signed one- and two-mark bound.
Only the remainder estimate uses the factor three on the wide error. -/
theorem shared (hn : threshold ≤ N) (he : Even N) :
    (2 * 0.999778930155677 - 1.475380470444727869391 - 0.188531767166932454/3) * BE11.base N +
      (1.71074924142386/3 - 5.04e-13 - 4e-61 - 4.900001e-12) * H N +
      4/3 * A78N17.plus00 N ≤ scored N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold scored
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (grid hn) hbase,
    first hn he,B90N06.Pair.pair_price hn he,B90N06.corrected hn he,h1,h3]

theorem joint_anchor (hn : threshold ≤ N) (he : Even N) :
    6.52253050537662379 * H N + 5.95228075823478884 * (H N / log N) + 4/3 * A78N17.plus00 N < scored N := by
  have h := shared hn he
  unfold BE11.base at h
  have hp := P13.hpos (above hn)
  linarith only [h,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.7642917570676804328 * H N + 5.95228075823478884/2 * (H N / log N) + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  have h := joint_anchor hn he
  unfold scored at h
  linarith only [h,B90N08.weighted hn,B90N08.cross_lower hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7642917570676804328 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms shared
#print axioms joint_anchor
#print axioms signed
#print axioms chen
theorem log_cut :
    log ((1-0.476134139551705748349)/0.476134139551705748349) ≤ 0.095536039726209977876 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476134139551705748349) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580001 * H N < (D 0.9088856050750426 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.9088856050750426, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.9088856050750426) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476134139551705748349,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.9088856050750426 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p9088856050750426 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.9088856050750426 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p9088856050750426

open A90N09.Coupled (pairWave)
/-- Unconditional inequality at the article exponent, including the wave term. -/
theorem original (hn : threshold ≤ N) (he : Even N) :
    0.4074617251067048544 * H N + 16/3 * A78N17.plus00 N <
      8 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) + pairWave N 4 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,Ledger90.wave hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms original

/-- A direct bound on the complement of the anchor, paid once. -/
theorem complement (hn : threshold ≤ N) (he : Even N) :
    M N Y - J12a.bandCount N 0 ≤ 1.286848703278777951 * BE11.base N + 5.04e-13 * H N := by
  have hs : band N 0.105 Y ⊆ C89N02.marks N := by
    intro q hq
    obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
    exact mem_band.mpr ⟨hp,hd,(by norm_num [ordinary] : ordinary ≤ 0.105).trans hl,
      hu.trans Y_lt⟩
  have herr : (∑ q ∈ band N 0.105 Y, excess N (wide N) q) ≤ 5.04e-13 * H N :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans (C89N02.fullBV hn he)
  have ht : (∑ q ∈ band N 0.105 Y, term N q) ≤ 1.286848703278777951 := by
    rw [splitBand (by norm_num : (0.105:ℝ) ≤ 0.24125) (by norm_num [Y])]
    linarith only [Delay.suffix_grid hn,upperBands hn]
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [singleton_identity hn,A90N18.count_eq,A90N18.count_eq,marked,marked,
    splitBand (by norm_num [ordinary] : ordinary ≤ 0.105) (by norm_num [Y]),add_sub_cancel_left]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right ht hp) herr)
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun q hq => C89N02.upper_test hn he (mem_filter.mp (mem_band.mp hq).1).2

theorem linked_log (hn : threshold ≤ N) (he : Even N) :
    9.19561510423538292 * H N + 9.19561510422669 * (H N / log N) <
      2 * ((V20.survivors N).card:ℝ) - M N Y + J12a.bandCount N 0 := by
  have h := complement hn he
  have hr := D89N01.root hn he
  unfold BE11.base at h hr
  have hp := P13.hpos (above hn)
  linarith only [h,hr,D89N01.Density.base_tight hn he,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem linked (hn : threshold ≤ N) (he : Even N) :
    9.19561510423538292 * H N <
      2 * ((V20.survivors N).card:ℝ) - M N Y + J12a.bandCount N 0 := by
  linarith only [linked_log hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

open B90N20 (Data Detail observed actual witness sample)

def link (s : Data) (t : Detail) : Prop :=
  9.19561510423538292 * s.h < 2*t.mass - t.first + t.early

theorem actual_link (hn : threshold ≤ N) (he : Even N) :
    link (actual N) (observed N) := linked hn he

theorem sample_excluded : ¬link witness sample := by
  norm_num [link,witness,sample]

#print axioms complement
#print axioms linked
#print axioms actual_link
#print axioms sample_excluded

/-- A deficit in the first label is earned in both the full mark count
and the singleton debit. The bound is uniform, including the zero-gain case. -/
def gain (N : ℕ) : ℝ :=
  max 0 (2.43250075949635934 * H N + 2.4325007594939 * (H N / log N) - J12a.bandCount N 0)

theorem joint_gain (hn : threshold ≤ N) (he : Even N) :
    6.52253050537662379 * H N + 5.95228075823478884 * (H N / log N) +
      4/3 * A78N17.plus00 N + 4/3 * gain N < scored N := by
  unfold gain
  rcases le_total (2.43250075949635934 * H N + 2.4325007594939 * (H N / log N) -
    J12a.bandCount N 0) 0 with hl | hl
  · rw [max_eq_left hl,mul_zero,add_zero]
    exact joint_anchor hn he
  rw [max_eq_right hl]
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold scored
  have hp := P13.hpos (above hn)
  linarith only [linked_log hn he,B90N06.Pair.pair_price hn he,B90N06.corrected hn he,
    h1,h3,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem chen_gain (hn : threshold ≤ N) (he : Even N) :
    0.7642917570676804328 * H N + 5.95228075823478884/2 * (H N / log N) +
      2/3 * (A78N17.plus00 N + gain N) < (D12 N:ℝ) := by
  have h := joint_gain hn he
  unfold scored at h
  linarith only [h,B90N08.weighted hn,B90N08.cross_lower hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

def critical (N : ℕ) :=
  0.4074617251067048544 * H N + 4 * 5.95228075823478884 * (H N / log N) +
    16/3 * (A78N17.plus00 N + gain N)

theorem original_gain (hn : threshold ≤ N) (he : Even N) :
    critical N < 8 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) + pairWave N 4 := by
  have h := chen_gain hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold critical
  linarith only [h,Ledger90.wave hn he]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    critical N < pairWave N 4 ∧
    3 * critical N + B90N09.mass N < 2 * pairWave N 6 + 12 * B90N09.rank N 5 := by
  have h := original_gain hn he
  constructor <;> linarith only [h,hd,B90N09.four_six hn]

#print axioms joint_gain
#print axioms chen_gain
#print axioms original_gain
#print axioms forced

theorem log_positive :
    log ((1-0.476134032319760598018)/0.476134032319760598018) ≤ 0.095536469633460053598 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476134032319760598018) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    1e-18 * H N < (D 0.908885214338615479 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908885214338615479, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.908885214338615479) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_positive
  linarith only [h,h',A90N09.refund_nn hn 0.476134032319760598018,P13.hpos (above hn)]

theorem one_plus_1p908885214338615479 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.908885214338615479 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (positive hn he)

#print axioms positive
#print axioms one_plus_1p908885214338615479

/-- Uniform in the exponent and the location of its splitting point. -/
theorem varying_count (hn : threshold ≤ N) (he : Even N)
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 1 / 10^236)) :
    (0.7642917570676804328 - 8.000000000000000016 * log ((1-a)/a) - 1/10^37) * H N +
      5.95228075823478884/2 * (H N / log N) + 2/3 * (A78N17.plus00 N + gain N) +
      A90N09.refund N a / 2 < (D b N:ℝ) := by
  have h := chen_gain hn he
  rw [P01.split b,Nat.cast_add] at h
  linarith only [h,A90N09.bad_with_refund hn he hb ha ha' hcut le_rfl]

open B90N09 (spill mass slack rank)
def gap (N : ℕ) := (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N

/-- A common bound for all harmonics, with the actual prime mass and
the actual nonprime contribution at that harmonic kept distinct. -/
theorem all_modes (hn : threshold ≤ N) (he : Even N) {k : ℕ} (hk : 2 ≤ k) :
    (k:ℝ) * (1.52857663561936086559 * H N + 5.95228075823478884 * (H N / log N) +
      4/3 * (A78N17.plus00 N + gain N) + spill N k) - mass N <
      2 * k * gap N + pairWave N k := by
  have h := chen_gain hn he
  rw [P01.split b170,Nat.cast_add] at h
  have h1 : 1.52857663561936086559 * H N + 5.95228075823478884 * (H N / log N) +
      4/3 * (A78N17.plus00 N + gain N) < 2 * gap N + B90N09.primeMass N := by
    unfold gap
    linarith only [h,B90N09.prime_lower hn,P13.hpos (above hn)]
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr := B90N09.identity hn hk
  unfold B90N09.clean at hr
  linarith only [mul_lt_mul_of_pos_left h1 hk',hr]

theorem fourth (hn : threshold ≤ N) (he : Even N) :
    critical N + 4 * rank N 5 + slack N < 8 * gap N + pairWave N 4 := by
  have h := all_modes hn he (k:=4) (by decide)
  rw [B90N09.spill_four hn] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold critical slack
  linarith only [h,P13.hpos (above hn)]

theorem sixth (hn : threshold ≤ N) (he : Even N) :
    3.4646149963454265865 * H N + 6 * 5.95228075823478884 * (H N / log N) +
      8 * (A78N17.plus00 N + gain N) + slack N + 6 * spill N 6 <
      12 * gap N + pairWave N 6 := by
  have h := all_modes hn he (k:=6) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  unfold slack
  linarith only [h,P13.hpos (above hn)]

#print axioms varying_count
#print axioms all_modes
#print axioms fourth
#print axioms sixth

theorem mark_caps (hn : threshold ≤ N) (he : Even N) :
    M N Y ≤ 19.03585963138530131 * H N ∧
    M N Y - J12a.bandCount N 0 ≤ 16.60335877637117541 * H N ∧
    J12a.bandCount N 0 ≤ 2.43250085503170291 * H N := by
  have hp := P13.hpos (above hn)
  have hs : BE11.base N ≤ 12.902339439024001295 * H N := by
    unfold BE11.base
    linarith only [Triples74.scale hn he,hp]
  have h0 : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h2 : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,hp,A90N18.transfer hn he Y_lt.le,
      mul_le_mul_of_nonneg_right (grid hn) h0]
  · linarith only [hs,hp,complement hn he]
  · linarith only [hs,hp,first hn he,B90N06.corrected hn he,h2,h3]

/-- Additional root survivors above this threshold are retained one for
one in the Chen count, independently of the first-label gain. -/
def surplus (N : ℕ) : ℝ :=
  max 0 (((V20.survivors N).card:ℝ) - 12.89948701 * H N - 4.597807553 * (H N / log N))

theorem joint_strong (hn : threshold ≤ N) (he : Even N) :
    6.52253050537662379 * H N + 5.95228075823478884 * (H N / log N) +
      4/3 * (A78N17.plus00 N + gain N) + 2 * surplus N < scored N := by
  unfold surplus
  rcases le_total (((V20.survivors N).card:ℝ) - 12.89948701 * H N -
      4.597807553 * (H N / log N)) 0 with ht|ht
  · rw [max_eq_left ht]
    linarith only [joint_gain hn he]
  rw [max_eq_right ht]
  obtain ⟨hm,hc,hf⟩ := mark_caps hn he
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold gain scored
  rcases le_total (2.43250075949635934 * H N + 2.4325007594939 * (H N / log N) -
    J12a.bandCount N 0) 0 with hl | hl
  · rw [max_eq_left hl]
    linarith only [hm,hf,B90N06.Pair.pair_price hn he,B90N06.corrected hn he,h1,h3,hp,
      div_nonneg hp.le (log_natCast_nonneg N)]
  rw [max_eq_right hl]
  linarith only [hc,B90N06.Pair.pair_price hn he,B90N06.corrected hn he,h1,h3,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem chen_strong (hn : threshold ≤ N) (he : Even N) :
    0.7642917570676804328 * H N + 5.95228075823478884/2 * (H N / log N) +
      2/3 * (A78N17.plus00 N + gain N) + surplus N < (D12 N:ℝ) := by
  have h := joint_strong hn he
  unfold scored at h
  linarith only [h,B90N08.weighted hn,B90N08.cross_lower hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem original_strong (hn : threshold ≤ N) (he : Even N) :
    critical N + 8 * surplus N + 4 * rank N 5 + slack N < 8 * gap N + pairWave N 4 := by
  have h := chen_strong hn he
  rw [P01.split b170,Nat.cast_add] at h
  have h4 := B90N09.corrected hn
  rw [B90N09.spill_four hn] at h4
  unfold critical gap
  linarith only [h,h4]

#print axioms mark_caps
#print axioms joint_strong
#print axioms chen_strong
#print axioms original_strong
end Article169.A92N18
