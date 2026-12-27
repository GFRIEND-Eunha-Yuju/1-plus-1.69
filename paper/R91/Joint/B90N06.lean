import Fine90
import A90N06
/-! Fixed cut 371/1149. Reprice the sieve without paying another BV bill. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.B90N06
open Finset Real Sift V04 Charge55 GoldbachBelowTwo.Sieve
open R70A12 (wide mult)
open C89N02 (term splitBand)
open A90N18 (Y Y_lt marked M transfer joint_product edge value reciprocal_high)
variable {N q : ℕ} {a b : ℝ}
open private Article169.R66A17.block Article169.R66A17.bounds
  Article169.R66A17.subset_block Article169.R66A17.moment
  Article169.R66A17.reciprocal_lower from R66A17
open private Article169.R66A03.ordinary_le from R66A03



theorem reciprocalBranch (hn : threshold ≤ N) (hq : q.Prime)
    (hl : 0.24125 ≤ size N q) (hu : size N q < 1/3) :
    mult N q ≤ (3.56214483598342 / 11.49) / (0.499899999999 - size N q) := by
  let x := size N q
  let t := (0.499899999999 - x) * 11.49
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have h0 := zero_lt_one.trans hN
  have hx : 0 < 0.499899999999 - x := by unfold x; linarith only [hu]
  have ht : 0 < t := by unfold t; positivity
  have hu' : t ≤ 3 := by unfold t x; linarith only [hl]
  have hd : (N:ℝ)^(0.499899999999 - x) ≤ wide N q := by
    rw [wide, rpow_sub h0, show (N:ℝ)^x = q by
      unfold x
      rw [rpow_def_of_pos h0, size, mul_div_cancel₀ _ (log_pos hN).ne', exp_log hp]]
  have hF : buchstabF cBuchstab t ≤ 3.56214483598042 / t := by
    rw [buchstabF_on_zero_three _ ht hu']
    exact div_le_div_of_nonneg_right A90N06.c_upper ht.le
  have hf : mult N q ≤ 3.56214483598342 / t := by
    refine (Article169.R66A03.ordinary_le hn hd ht
      (by unfold t ordinary; exact le_of_eq (by ring)) hF).trans ?_
    rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ ht]
    linarith only [hu']
  refine hf.trans_eq ?_
  rw [div_div, mul_comm (11.49:ℝ)]

def cellCost (a b : ℝ) :=
  (3.56214483598342 / 11.49) / ((0.499899999999-a)*(0.499899999999-b)) *
    (b-a+1/10^12 - (a+b-0.499899999999) * (2*((b-a)/(b+a)) - 2/10^12) +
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
  have h1 := Article169.R66A17.moment hn (by linarith only [ha] : 0.01 ≤ a) hab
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

private def k : ℝ := 3.56214483598342/3.562145200003
theorem partialGrid (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 896) :
    (∑ q ∈ band N 0.24125 (edge n), term N q) ≤ k * ((∑ i ∈ range n, value i : ℚ) : ℝ) := by
  induction n with
  | zero =>
    have hz : ((edge 0:ℚ):ℝ) = 0.24125 := by norm_num [edge]
    simp [hz,band]
  | succ n ih =>
    have hh : (n:ℝ) + 1 ≤ 896 := by exact_mod_cast h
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
    unfold k cellCost
    ring


theorem upperBands (hn : threshold ≤ N) :
    (∑ q ∈ band N 0.24125 Y, term N q) ≤ 0.4159723951213139315 := by
  have h := (partialGrid hn 896 le_rfl).trans (mul_le_mul_of_nonneg_left
    ((Rat.cast_le (K:=ℝ)).mpr A90N18.numeric) (by norm_num [k]))
  rw [show ((edge 896:ℚ):ℝ) = Y by norm_num [edge,Y]] at h
  exact h.trans (by norm_num [k])

#print axioms upperBands

namespace Delay
variable {i : ℕ}
attribute [local irreducible] Mertens52.eps
open private Article169.A90N18.Micro.node
  Article169.A90N18.Micro.arg
  Article169.A90N18.Micro.u
  Article169.A90N18.Micro.area
  Article169.A90N18.Micro.vertex
  Article169.A90N18.Micro.slope
  Article169.A90N18.Micro.intc
  Article169.A90N18.Micro.high
  Article169.A90N18.Micro.bill
  Article169.A90N18.Micro.endpoints
  Article169.A90N18.Micro.lines
  Article169.A90N18.Micro.total
  Article169.A90N18.Micro.integral
  Article169.A90N18.Micro.rec_upper
  Article169.A90N18.Micro.levelAt
  Article169.A90N18.Micro.level_eq from A90N18

private lemma kpos : 0 ≤ k := by norm_num [k]
private lemma rescale : cBuchstab ≤ k * 3.5621452 :=
  A90N06.c_upper.trans (by norm_num [k])

private theorem ordinary_le {a s y : ℝ} {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * ordinary ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N ordinary D ≤ y + 1/10^14 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z, log_rpow hp]
    exact mul_pos (by norm_num [ordinary]) (log_pos hN)
  have hl : s ≤ log (Kernel53.level N ordinary D) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp a) (hD.trans (le_max_right _ _)))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsa (log_pos hN).le
  have h := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le hl)) hl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^14 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 9995))
  exact add_le_add (h.trans hF) he

private theorem upper (hi : i ≤ 1280) :
    buchstabF cBuchstab (Article169.A90N18.Micro.arg i) ≤ k * ((Article169.A90N18.Micro.vertex i : ℝ) - 1/10^12) := by
  obtain ⟨ha,hb,hn,he,hv⟩ := Article169.A90N18.Micro.endpoints i (mem_range.mpr (by omega))
  have ha' : (2:ℝ) ≤ Article169.A90N18.Micro.arg i := by exact_mod_cast ha
  have hp : (0:ℝ) < Article169.A90N18.Micro.arg i := by linarith only [ha']
  have hy : (0:ℝ) ≤ Article169.A90N18.Micro.area i := by exact_mod_cast hn
  have hv' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at hv'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hv') kpos)
  rw [← mul_assoc,← mul_div_assoc]
  have hk := kpos
  by_cases h : Article169.A90N18.Micro.arg i ≤ 3
  · rw [buchstabF_on_zero_three _ hp (by exact_mod_cast h)]
    exact (div_le_div_of_nonneg_right rescale hp.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy))
  · have h3 := lt_of_not_ge h
    have hJ := Article169.A90N18.Micro.integral i hi
    rw [he h3, Rat.cast_sub, Rat.cast_one] at hJ
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h3.le) (by exact_mod_cast hb)]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
      (div_nonneg cBuchstab_pos.le hp.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right rescale hp.le)
          (by positivity))

private theorem linear (hi : i < 1280) {x : ℝ}
    (hl : (Article169.A90N18.Micro.node i:ℝ) ≤ x) (hr : x ≤ (Article169.A90N18.Micro.node (i+1):ℝ)) :
    0 < Article169.A90N18.Micro.levelAt x ∧ buchstabF cBuchstab (Article169.A90N18.Micro.levelAt x) ≤
      k * ((Article169.A90N18.Micro.intc i:ℝ) - 1/10^12 + (Article169.A90N18.Micro.slope i:ℝ) * x) := by
  have ha : (2:ℝ) ≤ Article169.A90N18.Micro.arg (i+1) := by
    exact_mod_cast (Article169.A90N18.Micro.endpoints (i+1) (mem_range.mpr (by omega))).1
  have hl' : (Article169.A90N18.Micro.arg (i+1):ℝ) ≤ Article169.A90N18.Micro.levelAt x := by
    rw [Article169.A90N18.Micro.level_eq]
    unfold Article169.A90N18.Micro.levelAt
    linarith only [hr]
  have hr' : Article169.A90N18.Micro.levelAt x ≤ (Article169.A90N18.Micro.arg i:ℝ) := by
    rw [Article169.A90N18.Micro.level_eq]
    unfold Article169.A90N18.Micro.levelAt
    linarith only [hl]
  obtain ⟨hm,_,hL,hR,_⟩ := Article169.A90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.A90N18.Micro.slope i := by exact_mod_cast hm
  have hL' := (Rat.cast_le (K := ℝ)).mpr hL
  have hR' := (Rat.cast_le (K := ℝ)).mpr hR
  push_cast at hL' hR'
  have hk := kpos
  let w := k * (Article169.A90N18.Micro.slope i:ℝ) * (100/1149)
  let v := k * ((Article169.A90N18.Micro.intc i:ℝ) - 1/10^12 + (Article169.A90N18.Micro.slope i:ℝ)*0.499899999999)
  have repr (t : ℝ) : k * ((Article169.A90N18.Micro.intc i:ℝ) - 1/10^12 + (Article169.A90N18.Micro.slope i:ℝ)*t) =
      v - w * Article169.A90N18.Micro.levelAt t := by unfold w v Article169.A90N18.Micro.levelAt; ring
  refine ⟨by linarith only [ha,hl'], ?_⟩
  rw [repr]
  apply BE15.secant (by unfold w; positivity) ha hl' hr'
  · rw [Article169.A90N18.Micro.level_eq, ← repr, ← Article169.A90N18.Micro.level_eq]
    linarith only [upper (show i+1 ≤ 1280 from hi),mul_le_mul_of_nonneg_left hR' hk]
  · rw [Article169.A90N18.Micro.level_eq, ← repr, ← Article169.A90N18.Micro.level_eq]
    linarith only [upper hi.le,mul_le_mul_of_nonneg_left hL' hk]

private theorem factor (hn : threshold ≤ N) (hi : i < 1280) (hq : q.Prime)
    (hl : (Article169.A90N18.Micro.node i:ℝ) ≤ size N q) (hu : size N q < (Article169.A90N18.Micro.node (i+1):ℝ)) :
    mult N q ≤ k * ((Article169.A90N18.Micro.intc i:ℝ) + (Article169.A90N18.Micro.slope i:ℝ) * size N q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have h0 := zero_lt_one.trans hN
  have hd : (N:ℝ)^(0.499899999999 - size N q) ≤ wide N q := by
    rw [wide, rpow_sub h0, show (N:ℝ)^(size N q) = q by
      rw [rpow_def_of_pos h0, size, mul_div_cancel₀ _ (log_pos hN).ne', exp_log hp]]
  obtain ⟨ht,hF⟩ := linear hi hl hu.le
  refine (ordinary_le hn hd ht
    (by unfold Article169.A90N18.Micro.levelAt ordinary; exact le_of_eq (by ring)) hF).trans ?_
  have hk : 1/10^14 ≤ k * (1/10^12) := by norm_num [k]
  linarith only [hk]

private theorem cost (hn : threshold ≤ N) (hi : i < 1280) :
    (∑ q ∈ band N (Article169.A90N18.Micro.node i) (Article169.A90N18.Micro.node (i+1)), term N q) ≤ k * (Article169.A90N18.Micro.bill i:ℝ) := by
  have ha : 0.01 ≤ (Article169.A90N18.Micro.node i:ℝ) := by
    unfold Article169.A90N18.Micro.node; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hab : (Article169.A90N18.Micro.node i:ℝ) ≤ Article169.A90N18.Micro.node (i+1) := by unfold Article169.A90N18.Micro.node; push_cast; linarith
  obtain ⟨hm,hc,_,_,he⟩ := Article169.A90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.A90N18.Micro.slope i := by exact_mod_cast hm
  have hc' : (0:ℝ) ≤ Article169.A90N18.Micro.intc i := by exact_mod_cast hc
  have he' := (Rat.cast_le (K := ℝ)).mpr he
  unfold Article169.A90N18.Micro.high at he'
  dsimp only at he'
  push_cast at he'
  refine le_trans (b := k * ∑ q ∈ Article169.R66A17.block N (Article169.A90N18.Micro.node i) (Article169.A90N18.Micro.node (i+1)),
    ((Article169.A90N18.Micro.intc i:ℝ) * (1/((q:ℝ)-1)) + (Article169.A90N18.Micro.slope i:ℝ) * (size N q/((q:ℝ)-1)))) ?_ ?_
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
  exact (add_le_add (mul_le_mul_of_nonneg_left (Article169.A90N18.Micro.rec_upper hn ha hab) hc')
    (mul_le_mul_of_nonneg_left (Article169.R66A17.moment hn ha hab) hm')).trans he'

private theorem partial_cost (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 1280) :
    (∑ q ∈ band N ordinary (Article169.A90N18.Micro.node n), term N q) ≤ k * ((∑ i ∈ range n, Article169.A90N18.Micro.bill i : ℚ) : ℝ) := by
  induction n with
  | zero =>
    have hz : ((Article169.A90N18.Micro.node 0:ℚ):ℝ) = ordinary := by norm_num [Article169.A90N18.Micro.node,ordinary]
    simp [hz,band]
  | succ n ih =>
    have h0 : ordinary ≤ (Article169.A90N18.Micro.node n:ℝ) := by
      unfold Article169.A90N18.Micro.node ordinary; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (Article169.A90N18.Micro.node n:ℝ) ≤ (Article169.A90N18.Micro.node (n+1):ℝ) := by unfold Article169.A90N18.Micro.node; push_cast; linarith
    rw [splitBand h0 h1,sum_range_succ,Rat.cast_add,mul_add]
    exact add_le_add (ih (by omega)) (cost hn h)

theorem early (hn : threshold ≤ N) :
    (∑ q ∈ band N ordinary 0.24125, term N q) ≤ 1.0594081368154231041 := by
  have h := (partial_cost hn 1280 le_rfl).trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr Article169.A90N18.Micro.total) kpos)
  rw [show ((Article169.A90N18.Micro.node 1280:ℚ):ℝ) = 0.24125 by norm_num [Article169.A90N18.Micro.node]] at h
  exact h.trans (by norm_num [k])


#print axioms early
end Delay

namespace Pair
open A90N08 (pairs)
open private Article169.A90N08.disjoint_tags Article169.A90N08.marginal from A90N08
open BQ16 (diag cross countAt)
open private Article169.A79N03.first from A79N03
open private Article169.A77N17.new01 Article169.A77N17.new02 Article169.A77N17.new04
  Article169.A77N17.new05 Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.A81N17.mix08 Article169.A81N17.mix09 Article169.A81N17.mix010 from A81N17
open private Article169.A78N06.block_cross from A78N06
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A80N17.cellErr Article169.A80N17.expanded from A80N17
open private Article169.A77N06.grid Article169.A77N06.fibers from A77N06
open private Article169.A85N04.widened from A85N04

open private Article169.A81N17.off Article169.A81N17.rate from A81N17
open private Article169.A80N17.cellErr Article169.A80N17.expanded from A80N17
open private Article169.A77N06.grid Article169.A77N06.fibers Article169.A77N06.blocks from A77N06
open private Article169.Next75A17.base from Next75A17

private theorem num03 : 0.12077017064465 ≤ Article169.A81N17.rate 0 3 := by decide +kernel

theorem mix03 (hn : threshold ≤ N) (he : Even N) :
    0.12077017064465 * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 3 ≤ BQ16.cross N 0 3 := by
  rw [show (0.12077017064465:ℝ) = ((0.12077017064465:ℚ):ℝ) by norm_num]
  exact Article169.A81N17.off (i := 0) (j := 3) hn he
    (by decide) (by decide) (by decide +kernel) (by decide) num03

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    1.71074924142386 * H N + 4 * A78N17.plus00 N - 3 * A80N17.wideErr N ≤ pairs N := by
  have hw (i : ℕ) (hi : (0,i) ∈ Article169.A77N06.grid) :
      Article169.A80N17.cellErr N 0 i ≤ A80N17.wideErr N := by
    unfold Article169.A80N17.cellErr A80N17.wideErr Article169.A80N17.expanded
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro t ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨(0,i),hi,ht⟩)
  have hx (j : ℕ) (hj : j ∈ Ico 3 12) := Article169.A78N06.block_cross hj N
  have hp := P13.hpos (above hn)
  unfold pairs
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
  linarith only [Article169.Next75A17.base_id N,D89N01.Density.base_tight hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N),A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,mix03 hn he,
    Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.A81N17.mix08 hn he,Article169.A81N17.mix09 hn he,Article169.A81N17.mix010 hn he,
    hx 4 (by decide),hx 5 (by decide),hx 6 (by decide),hx 7 (by decide),
    Article169.A90N08.disjoint_tags N,Article169.A90N08.marginal N,Article169.A85N04.widened N,hw 3 (by decide)]

#print axioms mix03
#print axioms pair_price
end Pair

open B76N17 (singleErr)
open A80N17 (wideErr)
open Next75A17 (tripleErr)


namespace Fees
open Kernel53 Scheme53 Ideal53 Ux17 Duo55
open private Article169.Mixed79.mixed_tail Article169.Mixed79.mixed_center from Mixed79
variable {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ} {B : ℝ}
variable (acc : A85N12.Account N)

private theorem mixed_abs_sum (hn : threshold ≤ N) (he : Even N) (hM : Bias79.Model N acc.B acc.Y)
    (hw : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ)) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (1 + B) * (∑ m ∈ R70A12.marked N, |Bias79.rest N (modulus acc.B) acc.Y m|) +
        0.0000000000049 * H N := by
  let K := 29/10^15 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ t ∈ s, K * (1 / (modulus t).totient)) ≤ 0.0000000000049 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Marks79.sum hn hs) hK).trans ?_
    unfold K
    linarith only [Triples74.scale hn he,P13.hpos (above hn)]
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add (add_le_add (Article169.Mixed79.mixed_tail acc.B acc.Y hn hne hs D hw up)
    (Article169.Mixed79.mixed_center hM hne hs hu up hB hb)) hx)
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  obtain ⟨_,hte⟩ := hs t ht
  rw [add_right_comm]
  exact (abs_sub_le _ (Ux17.center (up t) N (modulus t) ordinary (D t)) _).trans
    (add_le_add (A85N12.estimate acc hn he (by norm_num [ordinary]) le_rfl (T02.eligible_separated hte) _ _) le_rfl)

open Next75A17 (rows pairErr tripleErr)
open private Article169.Next75A17.two Article169.Next75A17.base
  Article169.Next75A17.base_pos Article169.Next75A17.base_id from Next75A17
open private Article169.BE15.level_lt from Route56.E15
open private Article169.BG17.fits from Route57.G17
open private Article169.A80N17.expanded Article169.A80N17.degree Article169.A80N17.included from A80N17

open A80N17 (wideErr)
local notation "expanded" => Article169.A80N17.expanded
local notation "degree" => Article169.A80N17.degree
local notation "included" => Article169.A80N17.included
theorem joint_error (hM : Bias79.Model N acc.B acc.Y) (hn : threshold ≤ N) (he : Even N) :
    singleErr N + (wideErr N + tripleErr N) ≤ 1.00000000000001 * Bias79.hard N (modulus acc.B) acc.Y + 0.0000000000049 * H N := by
  let T := (early N).powersetCard 3
  let U := expanded N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (expanded N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := degree hn hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [degree hn h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      swap
      · exact (included hn h).2
      rcases mem_union.mp h with h|h
      · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
      exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [degree hn h]; decide
    · rw [(mem_powersetCard.mp h).2]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have allInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
      (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_, ?_⟩
      · simpa [D,modulus] using R70A12.supported hn hq
      · rw [show modulus {q} = q by simp [modulus]]
        exact (Prime55.facts hn hq).2.2.2.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
    obtain ⟨hc,he',hu⟩ := info t h
    rw [show D t = BE07.radius N t by simp [D, nd t h]]
    refine ⟨hc,he',width_le hn hu,?_⟩
    have hl : 1 ≤ level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := mixed_abs_sum acc (s := A ∪ U) (D := D) hn he hM (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,degree hn ht],
        show D t = BE07.radius N t by simp [D,degree hn ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · unfold Bias79.hard
    ring

#print axioms joint_error
end Fees

/-- Use the untruncated progression account for the entire pair budget.
The zero-amplitude case goes directly through the ordinary marked error. -/
theorem corrected (hn : threshold ≤ N) (he : Even N) :
    singleErr N + (wideErr N + tripleErr N) ≤ 0.000000000004900001 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hh : Bias79.hard N (modulus a.B) a.Y ≤ Bias79.error N (modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  rcases a.spec with h | ⟨hm,_⟩
  · have hz : Bias79.hard N (modulus a.B) a.Y = R70A12.markedErr N := by
      simp [Bias79.hard,Bias79.rest,Bias79.bias,h,R70A12.markedErr]
    linarith only [A80N17.joint_error hn he,A77N10.partition N,A77N10.window_nonneg N,hz,hh,ha,hp]
  linarith only [Fees.joint_error a hm hn he,hh,ha,hp]

/-- Reprice the anchor count at the same radius as the first moment. -/
theorem first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 0.18853178635339 * BE11.base N + singleErr N := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr : (∑ q ∈ J12a.band N 0, excess N (wide N) q) ≤ singleErr N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  have hc : (A90N06.budget 0:ℝ) ≤ 0.18853178635339 := by norm_num [A90N06.budget]
  have hm : (∑ q ∈ J12a.band N 0, term N q) ≤ 0.18853178635339 :=
    (A90N06.band_mass hn (by decide : 0 < 16)).trans hc
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm hp) herr)
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun q hq => C89N02.upper_test hn he (Prime55.facts hn (hs hq)).1

theorem net (hn : threshold ≤ N) (he : Even N) :
    4 * A78N17.plus00 N - 0.721751861167831 * H N ≤
      A90N08.pairs N - J12a.bandCount N 0 := by
  have h1 : 0 ≤ singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := first hn he
  unfold BE11.base at h
  linarith only [Pair.pair_price hn he,h,corrected hn he,Triples74.scale hn he,
    h1,h3,P13.hpos (above hn)]

#print axioms corrected
#print axioms first
#print axioms net


section Occupancy
open Anchor57 (start)
open A90N18 (marksAt core wing)
open A90N08 (pairAt more pair_eq)
open Clip90 (saved)
open Tail90 (tailT)

open private Article169.Anchor90.occupancy from Anchor90
variable {p : ℕ}

/-- Four anchor factors leave room for at most six further marked primes. -/
theorem exclude47 (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (ha : (start N p).card = 4) : more N p ≤ 6 := by
  let F := (N-p).primeFactors
  let A := start N p
  obtain ⟨hp0,hr⟩ := mem_filter.mp hp
  have heq : A = F.filter (fun r => Tables.level N r = 0) :=
    (J12a.band_hits (by decide : 0 < 16) hp0 hr).symm
  have hs : A ⊆ F := by rw [heq]; exact filter_subset _ _
  have h (r : ℕ) (h : r ∈ F) : r.Prime := Nat.prime_of_mem_primeFactors h
  have h2 : (0:ℝ) < ∏ r ∈ F, (r:ℝ) :=
    prod_pos (fun r hr => Nat.cast_pos.mpr (h r hr).pos)
  have h3 : ∑ r ∈ F, log r ≤ log N := by
    rw [← log_prod (fun r hr => (Nat.cast_pos (α:=ℝ) |>.mpr (h r hr).pos).ne')]
    apply log_le_log h2
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd (zero_lt_one.trans hr.1)
      (Nat.prod_primeFactors_dvd (N-p))).trans (Nat.sub_le N p))
  have ht : ∑ r ∈ F, size N r ≤ 1 := by
    unfold size
    rw [← sum_div,div_le_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (above hn))),one_mul]
    exact h3
  have hA : ∑ _ ∈ A, (100:ℝ)/1149 ≤ ∑ r ∈ A, size N r :=
    sum_le_sum fun r h => hr.2 r (hs h)
  have hB : ∑ _ ∈ F \ A, (0.105:ℝ) ≤ ∑ r ∈ F \ A, size N r := by
    refine sum_le_sum fun r h => ?_
    obtain ⟨hf,hnr⟩ := mem_sdiff.mp h
    have hl : 1 ≤ Tables.level N r := Nat.one_le_iff_ne_zero.mpr (fun he =>
      hnr (heq.symm ▸ mem_filter.mpr ⟨hf,he⟩))
    have hu := (V18.le_level_iff (by decide : 1 ≤ 1) (by decide : 1 ≤ 24)).mp hl
    rw [show Tables.edges.getD 1 0 = 21/200 by decide +kernel] at hu
    unfold size
    push_cast at hu
    linarith only [hu]
  rw [sum_const,nsmul_eq_mul] at hA hB
  have htotal := (add_le_add hB hA).trans ((sum_sdiff hs).le.trans ht)
  change A.card = 4 at ha
  rw [ha,Nat.cast_ofNat] at htotal
  have hb : (F \ A).card ≤ 6 := by
    by_contra! hh
    have h7 : (7:ℝ) ≤ (F \ A).card := by exact_mod_cast (show 7 ≤ (F \ A).card by omega)
    linarith only [h7,htotal]
  have ho : A.card + more N p ≤ F.card :=
    (Article169.Anchor90.occupancy hn hp).1.trans (card_le_card (filter_subset _ _))
  have hc := card_sdiff_add_card_eq_card hs
  omega

private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 12, a+b ≤ 11 → (a = 4 → b ≤ 6) →
    2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0) ≤
      a + 3*(a+b-2) + 8*a.choose 4 := by decide +kernel

theorem row_bound (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) h2 (exclude47 hn hp)
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0) ≤
      (start N p).card + 3 * Anchor90.excess N p + 8 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0) := by
    have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ wing N Y → marksAt N p Y = 1 := fun h ↦ (mem_filter.mp h).2
    unfold Anchor90.excess
    by_cases hT : p ∈ wing N Y
    · have hm := hx hT
      by_cases hz : (start N p).card = 0
      · rw [ite_eq_left hT,ite_eq_left (hi.mpr ⟨hT,hz⟩)]
        split_ifs at ht <;> omega
      · rw [ite_eq_left hT,ite_eq_right (fun h ↦ hz (hi.mp h).2)]
        split_ifs at ht <;> omega
    · rw [ite_eq_right hT,ite_eq_right (fun h ↦ hT (hi.mp h).1)]
      split_ifs at ht <;> omega
  unfold pairAt
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] using hr'

theorem combined (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) ≤ J12a.bandCount N 0 + 3 * saved N Y +
      8 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row_bound hn hp
  unfold Anchor90.excess at h
  unfold saved
  have hs : wing N Y ⊆ V20.survivors N := (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h


theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 ≤
      2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + 8/3 * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]

#print axioms exclude47
#print axioms weighted
end Occupancy
theorem grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N Y, term N q) ≤ 1.4753805319367370356 := by
  rw [marked,splitBand (by norm_num [ordinary] : ordinary ≤ (0.24125:ℝ)) (by norm_num [Y])]
  linarith only [Delay.early hn,upperBands hn]

theorem M_bound (hn : threshold ≤ N) (he : Even N) :
    M N Y ≤ 19.03586042477607635 * H N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx := (mul_le_mul_of_nonneg_right (grid hn) hm).trans
    (mul_le_mul_of_nonneg_left (Triples74.scale hn he) (by norm_num))
  refine (A90N18.transfer hn he Y_lt.le).trans ?_
  unfold BE11.base
  linarith only [hx,P13.hpos (above hn)]

#print axioms M_bound

theorem joint (hn : threshold ≤ N) (he : Even N) :
    6.76311355135144893 * H N + 6.7631135513446858 * (H N / log N) <
      2 * ((V20.survivors N).card : ℝ) - M N Y := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := joint_product hn he Y_lt.le
  have g := mul_le_mul_of_nonneg_right (grid hn) hbase
  unfold BE11.base at g h
  have hp := P13.hpos (above hn)
  linarith only [h,g,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem joint_lower (hn : threshold ≤ N) (he : Even N) :
    6.76311355135144893 * H N < 2 * ((V20.survivors N).card : ℝ) - M N Y :=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)))) (joint hn he)

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.764245556730981502997 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  linarith only [joint_lower hn he,weighted hn,net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.764245556730981502997 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N]

#print axioms grid
#print axioms joint_lower
#print axioms signed
#print axioms chen
theorem log_cut :
    log ((1-0.476135678897625114631)/0.476135678897625114631) ≤ 0.095529868282934155410 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476135678897625114631) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800073943 * H N < (D 0.9088912142283068 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.9088912142283068, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.9088912142283068) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.9088912142283068 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p9088912142283068 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.9088912142283068 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p9088912142283068
theorem log_small :
    log ((1-0.476135571666093382092)/0.476135571666093382092) ≤ 0.095530298188400148714 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476135571666093382092) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem small_count (hn : threshold ≤ N) (he : Even N) :
    0.0000000000000009 * H N < (D 0.9088908234910898 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.9088908234910898, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.9088908234910898) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_small
  linarith only [h,h',P13.hpos (above hn)]

theorem one_plus_1p9088908234910898 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.9088908234910898 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (small_count hn he)

#print axioms one_plus_1p9088908234910898
end Article169.B90N06
