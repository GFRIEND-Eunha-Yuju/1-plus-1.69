import Close79
import A79N07
import A79N02

/-! Jointly price the rank-three side and the two pieces of the
Richert kernel.  The slope is chosen for the combined cost.
All bounds here are finite at the article threshold. -/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
open scoped Classical
namespace Article169.A80N07
open Finset Sift Base57 Charge55 BQ16 Real
open V04 (size)
open A79N07 (triples bill others bare)
open A78N01 (broad start)
open A77N01 (lo)
open B76N01 (paid ticket)
open private Article169.A77N01.stop Article169.A77N01.e Article169.A77N01.f
  Article169.A77N01.price Article169.A77N01.price_line Article169.A77N01.price_split
  Article169.A77N01.log_up Article169.A77N01.log_down from A77N01
open private Article169.A78N01.panel Article169.A78N01.projection
  Article169.A78N01.charge_split from A78N01
open private Article169.BG11.facts from Route57.G11
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A79N07.survivor Article169.A79N07.sum_size
  Article169.A79N07.off_sub Article169.A79N07.off_pay Article169.A79N07.extra_nn
  Article169.A79N07.bare_le Article169.A79N07.side_case from A79N07
variable {N p q : ℕ}

def mark (N p : ℕ) := paid N p (start N p) 0.423
def root : ℝ := (0.2945 - (0.178+0.423)/3)/(1-0.423)
local notation "ed" => Article169.A77N01.e
local notation "top" => Article169.A77N01.stop 0.423
local notation "price" => Article169.A77N01.price

private theorem zero {x : ℝ} (hx : x ≤ root) : ticket 0.423 x = 0 := by
  unfold root at hx
  unfold ticket y
  exact max_eq_left (by linarith only [hx,le_max_right (0:ℝ) (0.2945-x)])

private theorem ramp (hn : threshold ≤ N) :
    price N 0.423 lo 0.2945 ≤ 0.08087774 := by
  have h0 : price N 0.423 lo root = 0 := by
    unfold Article169.A77N01.price
    refine sum_eq_zero fun q hq => ?_
    rw [zero (Article169.BG11.facts hq).2.2.2.le,zero_div,zero_mul]
  rw [Article169.A77N01.price_split N _ (by norm_num [lo,root] : lo ≤ root)
    (by norm_num [root]),h0,zero_add]
  have hp := Article169.A77N01.price_line (k:=0.423) (A:=(0.178+0.423)/3-0.2945)
    (B:=1-0.423) (a:=root) (b:=0.2945) hn
    (by norm_num [root]) (by norm_num [root]) (by norm_num [Article169.A77N01.e]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_right (by linarith only [hy] : (0:ℝ) ≤ 0.2945-x)]
      unfold root at hx
      exact (max_eq_right (by linarith only [hx])).trans (by ring))
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e,root])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e,root])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
  have hl : 0.5902997286 ≤ log (0.2945/root) := by
    apply Article169.A77N01.log_down <;> norm_num [root,sum_range_succ,Nat.factorial]
  have hh : log ((ed-root)/(ed-0.2945)) ≤ 0.4942335547 := by
    apply Article169.A77N01.log_up <;> norm_num [root,Article169.A77N01.e,sum_range_succ,Nat.factorial]
  unfold Article169.A77N01.e at hp hh
  linarith only [hp,hl,hh]

private theorem descent (hn : threshold ≤ N) :
    price N 0.423 0.2945 top ≤ 0.14465075 := by
  have hp := Article169.A77N01.price_line (k:=0.423) (A:=(0.178+0.423)/3)
    (B:=-0.423) (a:=0.2945) (b:=top) hn
    (by norm_num) (by norm_num [Article169.A77N01.stop])
    (by norm_num [Article169.A77N01.e,Article169.A77N01.stop]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_left (by linarith only [hx] : (0.2945:ℝ)-x ≤ 0)]
      unfold Article169.A77N01.stop at hy
      exact (max_eq_right (by linarith only [hy])).trans (by ring))
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e,Article169.A77N01.stop])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e,Article169.A77N01.stop])
  have hl : log (top/0.2945) ≤ 0.4750867428 := by
    apply Article169.A77N01.log_up <;> norm_num [Article169.A77N01.stop,sum_range_succ,Nat.factorial]
  have hh : 2.0554714566 ≤ log ((ed-0.2945)/(ed-top)) := by
    have h1 : 0.6931471805 ≤ log 2 := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    have h2 : 1.3623242761 ≤ log (((ed-0.2945)/(ed-top))/2) := by
      apply Article169.A77N01.log_down <;>
        norm_num [Article169.A77N01.stop,Article169.A77N01.e,sum_range_succ,Nat.factorial]
    rw [log_div (by norm_num [Article169.A77N01.stop,Article169.A77N01.e]) (by norm_num)] at h2
    linarith only [h1,h2]
  unfold Article169.A77N01.e at hp hh
  linarith only [hp,hl,hh]

theorem kernel_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, mark N p) ≤ 0.9022281 * H N + 0.295448 * totalErr N := by
  have ha := Article169.A78N01.panel (a:=lo) (b:=0.185) (k:=0.423) (c:=0.1165)
    (M:=0.012579) (E:=0.000001) hn he (by norm_num) (by norm_num) (by norm_num [lo]) (Or.inr le_rfl)
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e,lo]) (by norm_num) (by
      intro x _ hx
      unfold ticket y
      exact max_le (by norm_num) (by linarith only [hx,le_max_right (0:ℝ) (0.2945-x)]))
    (by norm_num) (Or.inr ⟨by norm_num [ordinary],le_rfl⟩)
  have hb := Article169.A78N01.panel (a:=0.185) (b:=0.3948) (k:=0.423) (c:=0.105)
    (M:=0.075760) (E:=0.000001) hn he (by norm_num) (by norm_num) (by norm_num) (Or.inl le_rfl)
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x _ _
      unfold ticket y
      exact max_le (by norm_num) (by linarith only [le_max_left (0:ℝ) (0.2945-x),le_max_right (0:ℝ) (0.2945-x)]))
    (by norm_num) (Or.inr ⟨by norm_num [ordinary],le_rfl⟩)
  have hc := Article169.A78N01.panel (a:=0.3948) (b:=0.43) (k:=0.423) (c:=0.06)
    (M:=0.033333) (E:=3) hn he (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inl le_rfl)
  have hd := Article169.A78N01.panel (a:=0.43) (b:=top) (k:=0.423) (c:=0.026)
    (M:=0.018444) (E:=3) hn he (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num [Article169.A77N01.e,Article169.A77N01.stop]) (by norm_num [Article169.A77N01.e])
    (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inl le_rfl)
  have hi : price N 0.423 lo top ≤ 0.22552849 := by
    rw [Article169.A77N01.price_split N _ (by norm_num [lo] : lo ≤ 0.2945)
      (by norm_num [Article169.A77N01.stop])]
    linarith only [ramp hn,descent hn]
  have l : lo ≤ 0.185 := by norm_num [lo]
  have m : (0.185:ℝ) ≤ 0.3948 := by norm_num
  have r : (0.3948:ℝ) ≤ 0.43 := by norm_num
  have s : 0.43 ≤ top := by norm_num [Article169.A77N01.stop]
  rw [Article169.A77N01.price_split N _ ((l.trans m).trans r) s,
    Article169.A77N01.price_split N _ (l.trans m) r,Article169.A77N01.price_split N _ l m] at hi
  refine (Article169.A78N01.projection N (by norm_num : (0:ℝ) < 0.423)).trans ?_
  rw [Article169.A78N01.charge_split N _ ((l.trans m).trans r) s,
    Article169.A78N01.charge_split N _ (l.trans m) r,Article169.A78N01.charge_split N _ l m]
  have hp := (P13.hpos (above hn)).le
  linarith only [ha,hb,hc,hd,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left hi hp]

#print axioms kernel_price

/- The two cubic majorants differ on multiple side hits. In the raw
version we subsequently subtract the fee on *all* survivors. The other
one is nonnegative and bounds the positive bill without a rebate. -/
structure C where
  d : ℕ
  g : ℕ
  w : ℕ
  xxx : ℕ
  xxy : ℕ
  xyy : ℕ
  yyy : ℕ

def coeff (raw : Bool) : C :=
  if raw then ⟨104368,17202,0,93355,65297,54440,60785⟩
  else ⟨185225,20845,20845,168855,140590,121860,103130⟩

private def target (raw : Bool) (x y : ℕ) : ℕ :=
  if x+y = 0 then 0 else if x+y = 1 then 149785*x + 143440*y
  else if raw then 178000 else 178000 - 100 * Balance78.units x y

private theorem cert : ∀ raw : Bool, ∀ x ∈ range 12, ∀ y ∈ range 12,
    let c := coeff raw
    target raw x y + c.d * (x+y).choose 2 + c.g * x.choose 2 ≤
      149785*x + 143440*y + c.w * y.choose 2 + c.xxx * x.choose 3 +
      c.xxy * (y * x.choose 2) + c.xyy * (x * y.choose 2) + c.yyy * y.choose 3 := by
  decide +kernel

def poly (raw : Bool) (N p : ℕ) : ℝ :=
  let z := countAt N p 0
  let x := countAt N p 1
  let y := countAt N p 2
  let b := Base60.b N p
  let c := coeff raw
  ((149785*x + 143440*y : ℝ) * (1 - (z:ℝ) + z.choose 2) -
    ((c.d:ℝ)*b.choose 2 + (c.g:ℝ)*x.choose 2)*(1 - (z:ℝ)) +
    (c.w:ℝ)*y.choose 2 + (c.xxx:ℝ)*x.choose 3 +
    (c.xxy:ℝ)*((y:ℝ)*x.choose 2) + (c.xyy:ℝ)*((x:ℝ)*y.choose 2) +
    (c.yyy:ℝ)*y.choose 3)/1000000

private theorem lower (raw : Bool) (hp : p ∈ V20.survivors N) (hz : countAt N p 0 = 0) :
    (target raw (countAt N p 1) (countAt N p 2):ℝ)/1000000 ≤ poly raw N p := by
  have h := Clip76.cap hp
  have ht := cert raw (countAt N p 1) (mem_range.mpr (by omega))
    (countAt N p 2) (mem_range.mpr (by omega))
  dsimp only at ht
  have hc := (Nat.cast_le (α:=ℝ)).mpr ht
  push_cast at hc
  simp only [poly,hz,Article169.BQ16.side_eq hp,Nat.choose,Nat.cast_zero]
  linarith only [hc]

theorem poly_nn (raw : Bool) (hp : p ∈ V20.survivors N) : 0 ≤ poly raw N p := by
  by_cases hz : countAt N p 0 = 0
  · exact le_trans (by positivity) (lower raw hp hz)
  have h := Clip76.cap hp
  have ht := (show ∀ z ∈ range 12, z ≤ 1 + z.choose 2 by decide +kernel)
    (countAt N p 0) (mem_range.mpr (by omega))
  have ht' := (Nat.cast_le (α:=ℝ)).mpr ht
  push_cast at ht'
  have hz' : (1:ℝ) ≤ countAt N p 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  unfold poly
  dsimp only
  refine div_nonneg ?_ (by norm_num)
  repeat' first | apply add_nonneg _ (by positivity) | apply sub_nonneg.mpr
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz'))
    (mul_nonneg (by positivity) (by linarith only [ht']))

open private Article169.A76N18.counts from A76N18
open private Article169.B76N18.band1 Article169.B76N18.band2 from B76N18

theorem moments (raw : Bool) (N : ℕ) :
    (∑ p ∈ V20.survivors N, poly raw N p) =
    let c := coeff raw
    (149785*(J12a.bandCount N 1 - cross N 0 1 + Fine66.tri N 1 0) +
      143440*(J12a.bandCount N 2 - cross N 0 2 + Fine66.tri N 2 0) -
      (c.d:ℝ)*(Base60.sidePairs N - BQ14.sideTriples N) -
      (c.g:ℝ)*(BQ16.diag N 1 - Fine66.tri N 0 1) + (c.w:ℝ)*BQ16.diag N 2 +
      (c.xxx:ℝ)*Fine66.cube N 1 + (c.xxy:ℝ)*Fine66.tri N 2 1 +
      (c.xyy:ℝ)*Fine66.tri N 1 2 + (c.yyy:ℝ)*Fine66.cube N 2)/1000000 := by
  dsimp only
  rw [Article169.A76N18.counts,Article169.A76N18.counts]
  simp only [cross,Fine66.tri,Fine66.cube,BQ16.diag,Base60.sidePairs,BQ14.sideTriples,
    mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have h : Base60.a N p = countAt N p 0 := rfl
  rw [h]
  unfold poly
  ring


/- Share the errors on the three layers instead of pricing each
incidence separately. The tag 6 subdiagonal occurs in both the full
side-pair term and its label-one correction. -/
open private Article169.Next75A17.fee Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.pair01 Article169.Next75A17.pair02 Article169.Next75A17.tag
  Article169.Next75A17.pair11 Article169.Next75A17.pair12 Article169.Next75A17.pair22
  Article169.Next75A17.digit from Next75A17
open private Article169.A77N04.coreFee Article169.A77N04.tail_nn from A77N04
open private Article169.R70A16.loss Article169.R70A16.code Article169.R70A16.side_explicit_local
  Article169.R70A16.tri01_local Article169.R70A16.tri10_local Article169.R70A16.tri20_local
  Article169.R70A16.cube1_local Article169.R70A16.tri21_local Article169.R70A16.tri12_local from R70A16
open private Article169.A78N13.code_nn Article169.A78N13.cube2_local from A78N13
local notation "pairE" => Article169.Next75A17.fee
local notation "triE" => Article169.R70A16.loss
local notation "coreE" => Article169.A77N04.coreFee
local notation "basis" => Article169.Next75A17.base

private def oneE (N i : ℕ) := ∑ q ∈ J12a.band N i, excess N (BL18.radius N) q
private theorem singletons (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16) :
    J12a.bandCount N i ≤ (T09.X N * Q11.density (small N ordinary)) * (BE15.budget i:ℝ) +
      oneE N i := by
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (BE15.band_mass hn hi) hp) le_rfl)
  rw [oneE,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq =>
    (Charge55.pointwise hn he (hs hq) (BL18.radius N)).trans (add_le_add ?_ le_rfl)
  unfold Charge55.scalar
  exact le_of_eq (by ring)

private theorem linear_upper (hn : threshold ≤ N) (he : Even N) :
    0.149785 * J12a.bandCount N 1 + 0.14344 * J12a.bandCount N 2 ≤
      0.473201038999 * H N + 0.149785 * A78N17.singleCost N := by
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) := by
    refine disjoint_left.mpr fun q h₁ h₂ => ?_
    exact (by decide : (1 : ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have h : oneE N 1 + oneE N 2 ≤ A78N17.singleCost N := by
    rw [oneE,oneE,← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
      (fun _ _ _ => abs_nonneg _)
  have hn' : 0 ≤ oneE N 2 := sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ 0.149785 * BE15.budget 1 + 0.14344 * BE15.budget 2 ∧
      12.902353 * (0.149785 * BE15.budget 1 + 0.14344 * BE15.budget 2) ≤ 0.473201038999 :=
    by decide +kernel
  have hv := (Rat.cast_le (K:=ℝ)).mpr hc.1
  have hu := (Rat.cast_le (K:=ℝ)).mpr hc.2
  push_cast at hv hu
  linarith only [h,hn',singletons hn he (by decide : 1 < 16),singletons hn he (by decide : 2 < 16),
    mul_le_mul_of_nonneg_right (Integrated56.product hn he) hv,
    mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le]

private theorem pairs (N : ℕ) :
    pairE N 1 + pairE N 4 + pairE N 2 + pairE N 5 + pairE N 8 ≤ coreE N := by
  have h : (∑ k ∈ ({1,4,2,5,8} : Finset ℕ), pairE N k) ≤ coreE N := by
    unfold Article169.Next75A17.fee Article169.A77N04.coreFee
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
    intro t ht
    obtain ⟨ht,hk⟩ := mem_filter.mp ht
    rcases mem_union.mp ht with h|h
    · exact h
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    have hl := (mem_Ico.mp hi).1
    change Article169.Next75A17.tag N {p,q} ∈ _ at hk
    rw [Article169.Next75A17.tag,sum_pair (mem_filter.mp hx).2,(mem_filter.mp hp).2,
      (mem_filter.mp hq).2] at hk
    simp [Article169.Next75A17.digit,show i ≠ 2 by omega,show ¬i < 2 by omega] at hk
    omega
  norm_num [sum_insert] at h
  linarith only [h]

private theorem cubics (N : ℕ) :
    0.149785 * triE N (fun k => k = 9) + 0.14344 * triE N (fun k => k = 8) +
    0.185225 * triE N (fun k => 4 ≤ k ∧ k ≤ 6) + 0.020845 * triE N (fun k => k = 6) +
    0.168855 * triE N (fun k => k = 3) + 0.14059 * triE N (fun k => k = 2) +
    0.12186 * triE N (fun k => k = 1) + 0.10313 * triE N (fun k => k = 0) ≤
      0.20607 * Next75A17.tripleErr N := by
  simp only [Article169.R70A16.loss,Next75A17.tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h : 0 ≤ BG17.err N t := abs_nonneg _
  generalize Article169.R70A16.code N t = k
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [h]
  simp only [ite_eq_right (show k ≠ 9 by omega),ite_eq_right (show k ≠ 8 by omega),
    ite_eq_right (show ¬ (4 ≤ k ∧ k ≤ 6) by omega),ite_eq_right (show k ≠ 6 by omega),
    ite_eq_right (show k ≠ 3 by omega),ite_eq_right (show k ≠ 2 by omega),
    ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 0 by omega)]
  linarith only [h]

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    0.149785 * A78N17.singleCost N + 0.149785 * pairE N 1 + 0.143440 * pairE N 4 +
    0.206070 * pairE N 2 + 0.185225 * pairE N 5 + 0.164380 * pairE N 8 +
    0.206070 * Next75A17.tripleErr N ≤ 0.206070000000003 * totalErr N := by
  have hf (k : ℕ) : 0 ≤ pairE N k := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [pairs N,hf 1,hf 4,hf 5,hf 8,hs,A78N17.joint hn he,
    Article169.A77N04.tail_nn N,R70A12.marked_le N,Band55.total_nonneg N]

private theorem cubicsNet (N : ℕ) :
    0.149785 * triE N (fun k => k = 9) + 0.14344 * triE N (fun k => k = 8) +
    0.104368 * triE N (fun k => 4 ≤ k ∧ k ≤ 6) + 0.017202 * triE N (fun k => k = 6) +
    0.093355 * triE N (fun k => k = 3) + 0.065297 * triE N (fun k => k = 2) +
    0.05444 * triE N (fun k => k = 1) + 0.060785 * triE N (fun k => k = 0) ≤
      0.149785 * Next75A17.tripleErr N := by
  simp only [Article169.R70A16.loss,Next75A17.tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h : 0 ≤ BG17.err N t := abs_nonneg _
  generalize Article169.R70A16.code N t = k
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [h]
  simp only [ite_eq_right (show k ≠ 9 by omega),ite_eq_right (show k ≠ 8 by omega),
    ite_eq_right (show ¬ (4 ≤ k ∧ k ≤ 6) by omega),ite_eq_right (show k ≠ 6 by omega),
    ite_eq_right (show k ≠ 3 by omega),ite_eq_right (show k ≠ 2 by omega),
    ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 0 by omega)]
  linarith only [h]


/-- Only the (1,1) pair consumes the full error rate on the signed ledger. -/
def relief (N : ℕ) :=
  0.056285 * (A78N17.singleCost N + Next75A17.tripleErr N + pairE N 1) +
  0.06263 * pairE N 4 + 0.031702 * pairE N 5 + 0.046202 * pairE N 8

theorem relief_nn (N : ℕ) : 0 ≤ relief N := by
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  have hf (k : ℕ) : 0 ≤ pairE N k := sum_nonneg fun _ _ => abs_nonneg _
  unfold relief
  linarith only [hs,ht,hf 1,hf 4,hf 5,hf 8]

private theorem sharedNet (hn : threshold ≤ N) (he : Even N) :
    0.20607 * A78N17.singleCost N + 0.20607 * pairE N 1 + 0.20607 * pairE N 4 +
    0.206070 * pairE N 2 + 0.20607 * pairE N 5 + 0.20607 * pairE N 8 +
    0.206070 * Next75A17.tripleErr N ≤ 0.206070000000003 * totalErr N := by
  have hf (k : ℕ) : 0 ≤ pairE N k := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [pairs N,hf 1,hf 4,hf 5,hf 8,hs,A78N17.joint hn he,
    Article169.A77N04.tail_nn N,R70A12.marked_le N,Band55.total_nonneg N]

private theorem basis_lower (hn : threshold ≤ N) (he : Even N) :
    H N + 0.999999999999 * (H N / log N) ≤ basis N := by
  have hh := (P13.hpos (above hn)).le
  linarith only [hh,div_nonneg hh (Real.log_natCast_nonneg N),
    Article169.Next75A17.base_id N,R71A08.base_tight hn he]

theorem priced (hn : threshold ≤ N) (he : Even N) :
    ((∑ p ∈ V20.survivors N, poly false N p) + 0.13907906 * (H N / log N) ≤
      0.383764464432 * H N + 0.206070000000003 * totalErr N) ∧
    ((∑ p ∈ V20.survivors N, poly true N p) - Balance78.spent N +
      0.0115 * Fine66.cube N 2 + relief N + 0.13701137 * (H N / log N) ≤
      0.369525188101 * H N + 0.206070000000003 * totalErr N) := by
  have hp := (P13.hpos (above hn)).le
  have tf (k : ℕ) : 0 ≤ triE N (fun j => j = k) := Article169.A78N13.code_nn N k
  have tm : 0 ≤ triE N (fun k => 4 ≤ k ∧ k ≤ 6) := by
    unfold Article169.R70A16.loss
    rw [← sum_filter]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have pf (k : ℕ) : 0 ≤ pairE N k := sum_nonneg fun _ _ => abs_nonneg _
  rw [moments,moments,Balance78.spent_eq,BQ16.sidePairs_eq]
  norm_num [coeff,relief]
  constructor <;> linarith only [hp,div_nonneg hp (Real.log_natCast_nonneg N),basis_lower hn he,
    linear_upper hn he,shared hn he,cubics N,sharedNet hn he,cubicsNet N,pf 5,pf 8,tm,tf 6,tf 3,tf 2,tf 1,tf 0,
    Article169.Next75A17.pair01 hn he,Article169.Next75A17.pair02 hn he,
    Article169.Next75A17.pair11 hn he,Article169.Next75A17.pair12 hn he,Article169.Next75A17.pair22 hn he,
    Article169.R70A16.tri10_local hn he,Article169.R70A16.tri20_local hn he,
    Article169.R70A16.side_explicit_local hn he,Article169.R70A16.tri01_local hn he,
    Article169.R70A16.cube1_local hn he,Article169.R70A16.tri21_local hn he,
    Article169.R70A16.tri12_local hn he,Article169.A78N13.cube2_local hn he]

#print axioms priced
#print axioms poly_nn

open private Article169.A79N02.marked_sub Article169.A79N02.free_broad from A79N02
open private Article169.BQ01.other_eq from Route60.Q01

private theorem free_sub (hn : threshold ≤ N) : Unified77.free N ⊆ V20.survivors N :=
  fun _ hp => (mem_inter.mp (Support77.clean hn hp)).1

private def tag (N p q : ℕ) :=
  if start N p ≤ size N q then ticket 0.423 (size N q) else 0

private theorem tag_nn (N p q : ℕ) : 0 ≤ tag N p q := by
  unfold tag
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem mark_nn (N p : ℕ) : 0 ≤ mark N p := by
  change 0 ≤ ∑ q ∈ (N-p).primeFactors, tag N p q
  exact sum_nonneg fun q _ => tag_nn N p q

def defect (N p : ℕ) :=
  0.423*(1 - size N (N-p)) + (0.601/3)*(((N-p).primeFactorsList.length:ℝ)-3)

def gain (N p : ℕ) : ℝ :=
  if Base60.b N p = 0 ∧ 0 < Exact78.raw N p then defect N p else
  if Base60.b N p = 1 then min 0.07494 (defect N p) else 0

theorem defect_nn (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0 < defect N p := by
  have hk : (3:ℝ) ≤ (N-p).primeFactorsList.length := by
    exact_mod_cast (Pricing.live_rank hn (mem_filter.mp hf).1).1
  have hm := mem_filter.mp (mem_filter.mp (free_sub hn hf)).1
  have hpr := (mem_filter.mp hm.1).2
  have hlt := mem_range.mp (mem_filter.mp hm.1).1
  have hN := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hs : size N (N-p) < 1 := by
    rw [size,div_lt_one (log_pos (by exact_mod_cast hm.2.1.trans hN))]
    exact log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hN)
  unfold defect
  linarith only [hs,hk]

theorem gain_nn (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) : 0 ≤ gain N p := by
  have h := (defect_nn hn hf).le
  unfold gain
  split_ifs <;> first | exact h | exact le_min (by norm_num) h | exact le_rfl

private theorem off_subset (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Base60.off N p ⊆ (N-p).primeFactors := by
  rw [Base60.off,Article169.BQ01.other_eq,filter_union]
  exact Article169.A79N02.marked_sub hn hf

/-- Sum the affine charge only on the complementary prime factors. -/
private theorem summation (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hg : ∀ q ∈ others N p, 0.601/3 - 0.423 * size N q ≤ pay N q + tag N p q) :
    Exact78.raw N p + defect N p ≤ mark N p +
      0.149785 * countAt N p 1 + 0.143440 * countAt N p 2 + 0.423 * Gap78.extra N p := by
  have hv := free_sub hn hf
  have hsub := off_subset hn hf
  have htag : (∑ q ∈ others N p, tag N p q) ≤ mark N p :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=(N-p).primeFactors) (t:=Base60.off N p))
      (fun _ _ _ => tag_nn _ _ _)
  have he := sum_le_sum hg
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib] at he
  obtain ⟨hc,hs⟩ := BG19.clean_sizes (Support77.clean hn hf)
  have hsz : (∑ q ∈ Base60.off N p, (0.2945 - size N q)) ≤ Exact78.side N p := by
    rw [Article169.A79N07.off_pay]
    exact sum_le_sum fun _ _ => le_max_right _ _
  have hcard : ((others N p).card:ℝ) = (N-p).primeFactorsList.length - (Base60.b N p:ℝ) := by
    rw [others,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),hc,BQ01.card hv]
  have hw : Exact78.raw N p = 0.178 - ∑ q ∈ others N p, pay N q := by
    rw [Exact78.raw,score,cost,Article169.A79N07.off_pay,others,sum_sdiff_eq_sub hsub]
    ring
  have hsize : (∑ q ∈ others N p, size N q) =
      size N (N-p) - (∑ q ∈ Base60.off N p, size N q) := by
    rw [others,sum_sdiff_eq_sub hsub,hs]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← BQ01.card hv,Article169.BQ16.side_eq hv,
    Nat.cast_add,Exact78.side,Unified77.side] at hsz
  rw [hcard,Article169.BQ16.side_eq hv,Nat.cast_add,hsize] at he
  unfold defect
  linarith only [he,hsz,hw,htag,Nat.cast_nonneg (α:=ℝ) (countAt N p 1),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

/-- The one-side payment includes a uniform allowance for missing
small marks. Above the cutoff even that allowance is unnecessary. -/
theorem angular (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) (hb : Base60.b N p ≤ 1) :
    Exact78.raw N p + gain N p ≤ mark N p +
      0.149785 * countAt N p 1 + 0.143440 * countAt N p 2 + 0.423 * Gap78.extra N p := by
  have hv := free_sub hn hf
  have hxy := Article169.BQ16.side_eq hv
  have hm := mark_nn N p
  have hx := Nat.cast_nonneg (α:=ℝ) (countAt N p 1)
  have hy := Nat.cast_nonneg (α:=ℝ) (countAt N p 2)
  have hd := Article169.A79N07.extra_nn hn p
  have hsub := off_subset hn hf
  have hw : Exact78.raw N p = 0.178 - ∑ q ∈ others N p, pay N q := by
    rw [Exact78.raw,score,cost,Article169.A79N07.off_pay,others,sum_sdiff_eq_sub hsub]
    ring
  have hh (q : ℕ) (hq : q ∈ others N p) : Exact78.raw N p + 0.1165 ≤ size N q := by
    have h := single_le_sum (f:=pay N) (fun _ _ => BG01.pay_nonneg _ _) hq
    linarith only [hw,h,show 0.2945 - size N q ≤ pay N q from le_max_right _ _]
  by_cases ht : (Base60.b N p = 0 ∧ 0 < Exact78.raw N p) ∨
      (Base60.b N p = 1 ∧ 0.0685 < Exact78.raw N p)
  · refine le_trans (add_le_add le_rfl (show gain N p ≤ defect N p from ?_))
      (summation hn hf ?_)
    · unfold gain
      split_ifs <;> first | exact le_rfl | exact min_le_right _ _ | exact (defect_nn hn hf).le
    intro q hq
    by_cases ha : start N p ≤ size N q
    · rw [tag,ite_eq_left ha]
      have hu : (0.178+0.423)/3 - 0.423*size N q - pay N q ≤ ticket 0.423 (size N q) :=
        le_max_right _ _
      linarith only [hu]
    have hroot : size N q ≤ root := by
      rcases ht with ⟨h0,hpos⟩|⟨_,hpos⟩
      · have he := card_eq_zero.mp ((BQ01.card hv).symm.trans h0)
        have hr : p ∈ A77N01.roughPool N := by
          refine mem_filter.mpr ⟨(mem_filter.mp hv).1,fun r hr => ?_⟩
          have hh' := hh r (by rw [others,he,sdiff_empty]; exact hr)
          linarith only [hh',hpos]
        rw [start,ite_eq_left hr] at ha
        exact (le_of_not_ge ha).trans (by norm_num [lo,root])
      have hl : start N p ≤ 0.185 := by unfold start; split <;> norm_num [lo]
      linarith only [hl,ha,hh q hq,hpos]
    have hl : (0.178+0.423)/3 - 0.423*size N q - pay N q ≤ ticket 0.423 (size N q) :=
      le_max_right _ _
    rw [zero hroot] at hl
    linarith only [hl,tag_nn N p q]
  unfold gain
  rw [ite_eq_right (fun h => ht (Or.inl h))]
  split
  · rename_i h
    have hraw := le_of_not_gt (fun h' => ht (Or.inr ⟨h,h'⟩))
    have he : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast hxy.symm.trans h
    linarith only [hraw,he,hx,hd,hm,min_le_left (0.07494:ℝ) (defect N p)]
  · have h0 : Base60.b N p = 0 := by omega
    have hraw := le_of_not_gt (fun h' => ht (Or.inl ⟨h0,h'⟩))
    linarith only [hraw,hx,hy,hd,hm]

def tariff (raw : Bool) (N p : ℕ) := poly raw N p + 0.423 * Gap78.extra N p

theorem tariff_nn (hn : threshold ≤ N) (raw : Bool) (hp : p ∈ V20.survivors N) :
    0 ≤ tariff raw N p :=
  add_nonneg (poly_nn raw hp) (mul_nonneg (by norm_num) (Article169.A79N07.extra_nn hn p))

/-- One inequality for either ledger. The fee may be subtracted on the
selected support or, for the signed account, on every survivor. -/
theorem pay_row (hn : threshold ≤ N) (raw : Bool) (hf : p ∈ Unified77.free N) :
    (if raw then Exact78.raw N p else Balance78.weight N p) + gain N p ≤
      mark N p + tariff raw N p := by
  have hv := free_sub hn hf
  have hz := (mem_filter.mp hf).2
  have he := Article169.BQ16.side_eq hv
  have hl := lower raw hv hz
  have hfee : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  by_cases hb : Base60.b N p ≤ 1
  · have hp : 0.149785 * countAt N p 1 + 0.143440 * countAt N p 2 ≤ poly raw N p := by
      by_cases h0 : countAt N p 1 + countAt N p 2 = 0
      · rw [show countAt N p 1 = 0 by omega,show countAt N p 2 = 0 by omega]
        simpa using poly_nn raw hv
      rw [target,ite_eq_right h0,ite_eq_left (by omega :
        countAt N p 1 + countAt N p 2 = 1)] at hl
      push_cast at hl
      linarith only [hl]
    unfold tariff Balance78.weight
    split <;> linarith only [hp,hfee,angular hn hf hb]
  have hc := Exact78.cap hn hv
  rw [Exact78.zero hz] at hc
  have hg : gain N p = 0 := by
    rw [gain,ite_eq_right (fun h => hb (by omega)),ite_eq_right (by omega)]
  have h0 : countAt N p 1 + countAt N p 2 ≠ 0 := by omega
  have h1 : countAt N p 1 + countAt N p 2 ≠ 1 := by omega
  rw [target,ite_eq_right h0,ite_eq_right h1] at hl
  rw [hg,add_zero,tariff]
  have ha := Article169.A79N07.extra_nn hn p
  cases raw
  · have hnat : 178000 ≤ 178000 - 100 * Balance78.units (countAt N p 1) (countAt N p 2) +
        100 * Balance78.units (countAt N p 1) (countAt N p 2) := by omega
    have hd := (Nat.cast_le (α:=ℝ)).mpr hnat
    push_cast at hd
    simp only [Bool.false_eq_true,ite_false] at hl ⊢
    unfold Balance78.weight Balance78.fee
    linarith only [hd,hl,hc,ha,mark_nn N p]
  · simp only [ite_true] at hl ⊢
    push_cast at hl
    linarith only [hl,hc,ha,mark_nn N p]

def refund (raw : Bool) (N : ℕ) (s : Finset ℕ) :=
  (∑ p ∈ broad N \ s, mark N p) +
  (∑ p ∈ V20.survivors N \ s, tariff raw N p) +
    ∑ p ∈ s, (mark N p + tariff raw N p -
      (if raw then Exact78.raw N p else Balance78.weight N p))

def credit (N : ℕ) := refund false N (triples N)
def netCredit (N : ℕ) := refund true N (Unified77.free N) + 0.0115 * Fine66.cube N 2 + relief N

private theorem reserve (hn : threshold ≤ N) (raw : Bool) {s : Finset ℕ}
    (hs : s ⊆ Unified77.free N) : (∑ p ∈ s, gain N p) ≤ refund raw N s := by
  refine le_add_of_nonneg_of_le (add_nonneg (sum_nonneg fun _ _ => mark_nn _ _)
    (sum_nonneg fun _ h => tariff_nn hn raw (mem_sdiff.mp h).1)) ?_
  exact sum_le_sum fun _ hp => le_sub_iff_add_le'.mpr (pay_row hn raw (hs hp))

private theorem sub : triples N ⊆ Unified77.free N :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

theorem credits (hn : threshold ≤ N) :
    (∑ p ∈ triples N, gain N p) ≤ credit N ∧
    (∑ p ∈ Unified77.free N, gain N p) + 0.0115 * Fine66.cube N 2 ≤ netCredit N :=
  ⟨reserve hn false sub,(add_le_add (reserve hn true (Subset.refl _)) le_rfl).trans
      (le_add_of_nonneg_right (relief_nn N))⟩

theorem nonneg (hn : threshold ≤ N) : 0 ≤ credit N ∧ 0 ≤ netCredit N := by
  have ht : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact ⟨le_trans (sum_nonneg fun _ h => gain_nn hn (sub h)) (credits hn).1,
    le_trans (add_nonneg (sum_nonneg fun _ h => gain_nn hn h)
      (mul_nonneg (by norm_num) ht)) (credits hn).2⟩

private theorem account (hn : threshold ≤ N) (raw : Bool) {s : Finset ℕ}
    (hs : s ⊆ Unified77.free N) :
    (∑ p ∈ s, if raw then Exact78.raw N p else Balance78.weight N p) + refund raw N s =
    (∑ p ∈ broad N, mark N p) + (∑ p ∈ V20.survivors N, poly raw N p) +
      0.423 * Gap78.gross N := by
  rw [refund,sum_sdiff_eq_sub (hs.trans (Article169.A79N02.free_broad hn)),
    sum_sdiff_eq_sub (hs.trans (free_sub hn)),sum_sub_distrib]
  simp only [tariff,sum_add_distrib,← mul_sum,Gap78.gross]
  ring

theorem triple_upper (hn : threshold ≤ N) (he : Even N) :
    bill N + credit N + 0.13907906 * (H N / log N) ≤ 1.296252275 * H N + 0.507863424 * totalErr N := by
  have h := account hn false sub
  simp only [Bool.false_eq_true,ite_false] at h
  unfold bill credit
  linarith only [h,(priced hn he).1,kernel_price hn he,A79N07.gap_upper hn he,
    P13.hpos (above hn),Band55.total_nonneg N]

/-- Include the unselected rows on the signed side. No further
positive Balance78 charge is left in this inequality. -/
theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N + netCredit N + 0.13701137 * (H N / log N) ≤
      1.282012999 * H N + 0.507863424 * totalErr N := by
  have h := account hn true (Subset.refl (Unified77.free N))
  simp only [ite_true] at h
  have hs := Balance78.separate hn
  unfold Exact78.signed at hs
  unfold netCredit
  linarith only [h,hs,(priced hn he).2,kernel_price hn he,A79N07.gap_upper hn he,
    P13.hpos (above hn),Band55.total_nonneg N]

#print axioms angular
#print axioms pay_row
#print axioms credits
#print axioms triple_upper
#print axioms net_upper

/-- The signed cost can be inserted without an additional rank-four term. -/
theorem window (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N + (500/89) * (netCredit N + 0.13701137 * (H N / log N)) ≤ Pair77.rest N +
      (500/89) * (1.282012999 * H N + 0.507863424 * totalErr N) := by
  rw [Window78.cost]
  linarith only [net_upper hn he]

/-- Unsimplified off-diagonal cost. -/
theorem window_count (hn : threshold ≤ N) (he : Even N) :
    6.95741267579 * (H N / Real.log N) + Window78.credit N + Window79.extra N +
      Window79.pairGain N + (500/89)*netCredit N -
      (1.752042740 * H N + 6.853166 * totalErr N + Pair77.rest N +
        (OffDiagonal.count N:ℝ)) < (D b170 N:ℝ) := by
  linarith only [window hn he,Window79.combined hn he,P13.hpos (above hn),Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

#print axioms window_count

/-! Residual without a peak debit. The ascending affine strip starts
exactly at one third: on [.2945,1/3] the earlier charge already pays
the entire mark. At .369 the old high ticket vanishes. -/
section Residual
open V04 (band mem_band)
open A77N01 (roughPool)
open private Article169.A77N01.hits Article169.A77N01.w Article169.A77N01.integral
  Article169.A77N01.integrate Article169.A77N01.radius Article169.A77N01.scalar
  Article169.A77N01.count_mark Article169.A77N01.split_sum Article169.A77N01.wholeLeft
  Article169.A77N01.covered from A77N01
attribute [local irreducible] Mertens52.eps
variable {a b c x : ℝ}

def unpriced (x : ℝ) := max 0 (ticket 0.459 x -
    if 0.2945 ≤ x then ticket (178/107) x else 0)

theorem unpriced_le (x : ℝ) : unpriced x ≤ ticket 0.459 x := by
  refine max_le (le_max_left _ _) (sub_le_self _ ?_)
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem left (hx : x < 0.2945) : unpriced x = ticket 0.459 x := by
  rw [unpriced,ite_eq_right (not_le.mpr hx),sub_zero,max_eq_right (show 0 ≤ ticket 0.459 x from le_max_left _ _)]

theorem hole (hl : 0.2945 ≤ x) (hu : x ≤ 1/3) : unpriced x = 0 := by
  rw [unpriced,ite_eq_left hl,max_eq_left (sub_nonpos.mpr ?_)]
  unfold ticket
  refine max_le_max le_rfl ?_
  linarith only [hu]

theorem central (hl : 1/3 ≤ x) (hu : x ≤ 0.369) :
    unpriced x = (0.459 - 178/107)/3 + (178/107 - 0.459)*x := by
  have h : 0.2945 ≤ x := by linarith only [hl]
  have hp : 0 ≤ (0.178+0.459)/3 - 0.459*x := by linarith only [hu]
  have hq : 0 ≤ (0.178+178/107)/3 - (178/107)*x := by linarith only [hu]
  rw [unpriced,ite_eq_left h]
  simp only [ticket,y,max_eq_left (sub_nonpos.mpr h),sub_zero,max_eq_right hp,max_eq_right hq]
  rw [max_eq_right (by linarith only [hl])]
  ring

theorem right (hl : 0.369 ≤ x) : unpriced x = ticket 0.459 x := by
  have h : 0.2945 ≤ x := by linarith only [hl]
  have hq : ticket (178/107) x = 0 := by
    rw [ticket,y,max_eq_left (sub_nonpos.mpr h),sub_zero]
    exact max_eq_left (by linarith only [hl])
  rw [unpriced,ite_eq_left h,hq,sub_zero,max_eq_right (show 0 ≤ ticket 0.459 x from le_max_left _ _)]

private def value (N : ℕ) (a b : ℝ) :=
  ∑ q ∈ band N a b, unpriced (size N q)/(ed-size N q) * Article169.A77N01.w q
private def total (N : ℕ) (a b : ℝ) :=
  ∑ q ∈ band N a b, unpriced (size N q) * Article169.A77N01.hits N q
private theorem vsplit (N : ℕ) (h : a ≤ b) (h' : b ≤ c) :
    value N a c = value N a b + value N b c := Article169.A77N01.split_sum N _ h h'
private theorem tsplit (N : ℕ) (h : a ≤ b) (h' : b ≤ c) :
    total N a c = total N a b + total N b c := Article169.A77N01.split_sum N _ h h'

private theorem mid_upper (hn : threshold ≤ N) : value N (1/3) 0.369 ≤ 0.015064056 := by
  have h : value N (1/3) 0.369 = Article169.A77N01.integral N ((0.459 - 178/107)/3)
      (178/107 - 0.459) (1/3) 0.369 := by
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨_,_,l,u⟩ := Article169.BG11.facts hq
    rw [central l u.le]
    rfl
  rw [h]
  have hp := Article169.A77N01.integrate (A:=(0.459 - 178/107)/3)
    (B:=178/107 - 0.459) (a:=1/3) (b:=0.369) hn
    (by norm_num) (by norm_num) (by norm_num [Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
  have hl : 0.1016536537 ≤ log (0.369 / (1/3)) := by
    apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
  have hh : log ((ed-1/3)/(ed-0.369)) ≤ 0.2409635926 := by
    apply Article169.A77N01.log_up <;> norm_num [Article169.A77N01.e,sum_range_succ,Nat.factorial]
  unfold Article169.A77N01.e at hp hh
  linarith only [hp,hl,hh]

local notation "fin" => Article169.A77N01.stop 0.459
private theorem last_upper (hn : threshold ≤ N) : value N 0.369 fin ≤ 0.053025745 := by
  have h : value N 0.369 fin = price N 0.459 0.369 fin := by
    refine sum_congr rfl fun q hq => ?_
    rw [right (Article169.BG11.facts hq).2.2.1]
  rw [h]
  have hp := Article169.A77N01.price_line (k:=0.459) (A:=(0.178+0.459)/3)
    (B:=-0.459) (a:=0.369) (b:=fin) hn
    (by norm_num) (by norm_num [Article169.A77N01.stop])
    (by norm_num [Article169.A77N01.e,Article169.A77N01.stop]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_left (by linarith only [hx] : (0.2945:ℝ)-x ≤ 0)]
      unfold Article169.A77N01.stop at hy
      exact (max_eq_right (by linarith only [hy])).trans (by ring))
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e,Article169.A77N01.stop])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e,Article169.A77N01.stop])
  have hl : log (fin/0.369) ≤ 0.2260657919 := by
    apply Article169.A77N01.log_up <;> norm_num [Article169.A77N01.stop,sum_range_succ,Nat.factorial]
  have hh : 1.2554556227 ≤ log ((ed-0.369)/(ed-fin)) := by
    apply Article169.A77N01.log_down <;>
      norm_num [Article169.A77N01.stop,Article169.A77N01.e,sum_range_succ,Nat.factorial]
  unfold Article169.A77N01.e at hp hh
  linarith only [hp,hl,hh]

private theorem value_upper (hn : threshold ≤ N) : value N lo fin ≤ 0.1578480355 := by
  have hl : value N lo 0.2945 = price N 0.459 lo 0.2945 := by
    refine sum_congr rfl fun q hq => ?_
    rw [left (Article169.BG11.facts hq).2.2.2]
  have hm : value N 0.2945 (1/3) = 0 := by
    refine sum_eq_zero fun q hq => ?_
    obtain ⟨_,_,l,u⟩ := Article169.BG11.facts hq
    rw [hole l u.le,zero_div,zero_mul]
  have ha : lo ≤ 0.2945 := by norm_num [lo]
  have hb : (0.2945:ℝ) ≤ 1/3 := by norm_num
  have hc : (1/3:ℝ) ≤ 0.369 := by norm_num
  rw [vsplit N ((ha.trans hb).trans hc) (by norm_num [Article169.A77N01.stop]),
    vsplit N (ha.trans hb) hc,vsplit N ha hb,hl,hm]
  linarith only [Article169.A77N01.wholeLeft hn,mid_upper hn,last_upper hn]


-- R77 A77N01.panel with the nonnegative remainder as the mark.
private theorem gap_panel (hn : threshold ≤ N) (he : Even N)
    {M E : ℝ} (hc : 0.01 ≤ c) (hca : c ≤ 0.1165) (hle : c ≤ a)
    (hl : c ≤ Article169.A77N01.e-b) (hu : Article169.A77N01.e-a ≤ 3*c)
    (hm : 0 ≤ M) (hw : ∀ x : ℝ, a ≤ x → x < b → unpriced x ≤ M)
    (he0 : 0 ≤ E) (he1 : 3 ≤ E ∨ (c = 0.1165 ∧ 0.000001 ≤ E)) :
    total N a b ≤ 4.000506 * H N * value N a b + M * ((1+E)*totalErr N) := by
  have hc0 : 0 < c := by linarith only [hc]
  have err := A76N02.Triangle.shared_error_at hn hc0 he0 (band N a b) (Article169.A77N01.radius N)
    (fun q _ => by
      rcases he1 with h|⟨rfl,h⟩
      · exact (Ux06.beta_abs hn hc0 true _).trans (by linarith only [h])
      · refine (BL04.beta_small hn he (by norm_num [ordinary] : ordinary ≤ 0.1165) _).trans ?_
        have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
        exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans
          (by linarith only [h]))
    (fun q hq => by
      obtain ⟨pr,cp,hq',_⟩ := Article169.BG11.facts hq
      exact ⟨pr.pos,cp,V04.coprime_small pr (hle.trans hq')⟩)
    (fun q hq => by
      obtain ⟨pr,_,_,hx⟩ := Article169.BG11.facts hq
      have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hN
      have hd : (N:ℝ)^size N q = q := by
        rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
          exp_log (by exact_mod_cast pr.pos)]
      rw [Kernel53.level,Core53.z,Article169.A77N01.radius,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
        (show c ≤ Article169.A77N01.e-size N q by linarith only [hl,hx]))]
      calc
        _ = (N:ℝ)^size N q * (N:ℝ)^(Article169.A77N01.e-size N q) := by rw [hd]
        _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]; exact le_rfl)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left err hm))
  unfold value total
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,l,u⟩ := Article169.BG11.facts hq
  have h := (Article169.A77N01.count_mark (N:=N) hca q).trans ((Test53.tests hn he hc0 q (Article169.A77N01.radius N q)).2.trans
    (sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q c (Article169.A77N01.radius N q) (Kernel53.realAP N) -
        Ideal53.price true N q c (Article169.A77N01.radius N q) (T09.X N)))))
  have ht : 0 ≤ unpriced (size N q) := le_max_left _ _
  refine (mul_le_mul_of_nonneg_left h ht).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hw _ l u) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (Article169.A77N01.scalar hn he hc hca pr (by linarith only [hl,u])
    (by linarith only [hu,l])) ht).trans_eq ?_
  ring


def charge (N p : ℕ) :=
  ∑ q ∈ (N-p).primeFactors, if lo ≤ size N q then unpriced (size N q) else 0

theorem charge_nn (N p : ℕ) : 0 ≤ charge N p := by
  refine sum_nonneg fun q _ => ?_
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem transpose (N : ℕ) :
    (∑ p ∈ roughPool N, charge N p) ≤ total N lo fin := by
  unfold total Article169.A77N01.hits
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  let T := (N-p).primeFactors.filter fun q => lo ≤ size N q ∧ size N q < fin
  have sub : T ⊆ (band N lo (fin)).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hv := (mem_filter.mp hp).1
    have hm := mem_filter.mp hv
    have hpr := (mem_filter.mp hm.1).2
    have hlt := mem_range.mp (mem_filter.mp hm.1).1
    exact mem_filter.mpr ⟨mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),pr⟩,F11.not_dvd_of_hit hv pr hd,h1,h2⟩,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_left _ _)
  unfold T charge
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  by_cases ht : lo ≤ size N q
  · rw [ite_eq_left ht]
    split
    · exact le_rfl
    · rename_i h
      have hl : fin ≤ size N q := le_of_not_gt fun hh => h ⟨ht,hh⟩
      unfold Article169.A77N01.stop at hl
      refine (unpriced_le _).trans ?_
      exact max_le le_rfl (by linarith only [hl,le_max_left (0:ℝ) (y-size N q)])
  · simp [ht]

theorem unpriced_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ roughPool N, charge N p) ≤ 0.63147202 * H N + 0.228083 * totalErr N := by
  have ha := gap_panel (a:=lo) (b:=0.383) (c:=0.1165) (M:=0.077158) (E:=0.000001) hn he
    (by norm_num) (by norm_num) (by norm_num [lo]) (by norm_num [Article169.A77N01.e]) (by norm_num [lo,Article169.A77N01.e])
    (by norm_num) (by
      intro x _ _
      refine (unpriced_le x).trans ?_
      unfold ticket y
      refine max_le (by norm_num) ?_
      linarith only [le_max_left (0:ℝ) (0.2945-x),le_max_right (0:ℝ) (0.2945-x)])
    (by norm_num) (Or.inr ⟨rfl,le_rfl⟩)
  have hb := gap_panel (a:=0.383) (b:=0.46) (c:=0.039) (M:=0.036537) (E:=3) hn he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e])
    (by norm_num) (by
      intro x hx _
      refine (unpriced_le x).trans ?_
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inl le_rfl)
  have hc := gap_panel (a:=0.46) (b:=fin) (c:=0.035) (M:=0.001194) (E:=3) hn he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Article169.A77N01.e,Article169.A77N01.stop]) (by norm_num [Article169.A77N01.e])
    (by norm_num) (by
      intro x hx _
      refine (unpriced_le x).trans ?_
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inl le_rfl)
  have hi := value_upper hn
  have l : lo ≤ 0.383 := by norm_num [lo]
  have r : 0.46 ≤ fin := by norm_num [Article169.A77N01.stop]
  have m : (0.383:ℝ) ≤ 0.46 := by norm_num
  rw [vsplit N (l.trans m) r,vsplit N l m] at hi
  refine (transpose N).trans ?_
  rw [tsplit N (l.trans m) r,tsplit N l m]
  have hp := (P13.hpos (above hn)).le
  linarith only [ha,hb,hc,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left hi hp]


/-- Portion of the high ticket above the affine envelope, kept only
on the actual positive deficit set. -/
def overlap (N p : ℕ) :=
  ∑ q ∈ (N-p).primeFactors, max 0
    ((if 0.2945 ≤ size N q then ticket (178/107) (size N q) else 0) -
     (if lo ≤ size N q then ticket 0.459 (size N q) else 0))

theorem overlap_eq (N p : ℕ) :
    charge N p + A79N07.high N p = paid N p lo 0.459 + overlap N p := by
  rw [charge,A79N07.high,paid,paid,overlap,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : lo ≤ size N q
  · rw [ite_eq_left h,ite_eq_left h,unpriced]
    generalize ticket 0.459 (size N q) = a
    generalize (if 0.2945 ≤ size N q then ticket (178/107) (size N q) else 0) = b
    rcases le_total a b with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
      ring
  have hh : ¬ 0.2945 ≤ size N q := fun h' => h ((by norm_num [lo] : lo ≤ 0.2945).trans h')
  simp [h,hh]

def surplus (N p : ℕ) :=
  overlap N p + 0.459 * (1-size N (N-p)) +
    ∑ q ∈ (N-p).primeFactors, A77N01.spill (size N q)

theorem surplus_pos (hn : threshold ≤ N) (hp : p ∈ bare N) : 0 < surplus N p := by
  have h : 0 ≤ overlap N p := sum_nonneg fun _ _ => le_max_left _ _
  have hh := (Article169.A79N07.sum_size hn (mem_filter.mp hp).1).2.2
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h
    (mul_pos (by norm_num) (sub_pos.mpr hh))) (sum_nonneg fun _ _ => le_max_left _ _)

theorem shortfall_eq (hn : threshold ≤ N) (hp : p ∈ bare N) :
    A79N07.shortfall N p + surplus N p = charge N p := by
  obtain ⟨ht,hb⟩ := mem_filter.mp hp
  obtain ⟨hr,hk⟩ := mem_filter.mp ht
  obtain ⟨hf,hpos⟩ := mem_filter.mp hr
  have hv := free_sub hn hf
  have he := card_eq_zero.mp ((BQ01.card hv).symm.trans hb)
  have hxy := Article169.BQ16.side_eq hv
  have hw : Balance78.weight N p = score N p := by
    rw [Balance78.weight,Exact78.raw,Article169.A79N07.off_pay,he,sum_empty,add_zero]
    simp [Balance78.fee,Balance78.units,show countAt N p 1 = 0 by omega,
      show countAt N p 2 = 0 by omega]
  have ha : p ∈ BG11.active N := mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp hf).1,hk⟩,hpos.trans_eq hw⟩
  unfold A79N07.shortfall surplus
  linarith only [hw,overlap_eq N p,A77N01.surplus ha]

def residualCredit (N : ℕ) :=
  (∑ p ∈ roughPool N \ A79N07.tail N, charge N p) +
  ∑ p ∈ A79N07.tail N, surplus N p

theorem residualCredit_nn (hn : threshold ≤ N) : 0 ≤ residualCredit N :=
  add_nonneg (sum_nonneg fun _ _ => charge_nn _ _)
    (sum_nonneg fun _ hp => (surplus_pos hn (mem_filter.mp hp).1).le)

theorem residual_exact (hn : threshold ≤ N) :
    A79N07.residual N + residualCredit N = ∑ p ∈ roughPool N, charge N p := by
  have ht : A79N07.tail N ⊆ roughPool N := fun _ hp =>
    A79N07.bare_rough hn (mem_filter.mp hp).1
  rw [A79N07.residual,residualCredit,← sum_sdiff ht,add_left_comm,← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun _ h => shortfall_eq hn (mem_filter.mp h).1)

theorem residual_upper (hn : threshold ≤ N) (he : Even N) :
    A79N07.residual N + residualCredit N ≤ 0.63147202 * H N + 0.228083 * totalErr N := by
  rw [residual_exact hn]
  exact unpriced_upper hn he

#print axioms unpriced_upper
#print axioms shortfall_eq
#print axioms residual_upper
#print axioms residualCredit_nn
end Residual


/-- Multi-side rows return every mark, the unpaid part of .178, and a
strict cubic surplus at an exact mixed pair or two labels of type 2. -/
def multi (N p : ℕ) : ℝ :=
  if 2 ≤ Base60.b N p then
    mark N p + 0.423 * Gap78.extra N p + (0.178 - Exact78.raw N p) +
      (if Base60.b N p = 2 then
        if countAt N p 1 = 1 then 0.010857 else if countAt N p 1 = 0 then 0.004512 else 0
       else 0)
  else 0

theorem multi_nn (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) : 0 ≤ multi N p := by
  have hc := Exact78.cap hn (free_sub hn hf)
  rw [Exact78.zero (mem_filter.mp hf).2] at hc
  unfold multi
  split_ifs <;> linarith only [hc,mark_nn N p,Article169.A79N07.extra_nn hn p]

theorem multi_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    gain N p + multi N p ≤ mark N p + tariff true N p - Exact78.raw N p := by
  by_cases hb : 2 ≤ Base60.b N p
  · have hv := free_sub hn hf
    have hz := (mem_filter.mp hf).2
    have hxy := Article169.BQ16.side_eq hv
    have hg : gain N p = 0 := by
      rw [gain,ite_eq_right (fun h => by omega),ite_eq_right (by omega)]
    rw [hg,multi,ite_eq_left hb,tariff]
    by_cases h2 : Base60.b N p = 2
    · rw [ite_eq_left h2]
      have hx : countAt N p 1 ≤ 2 := by omega
      have hy : countAt N p 2 = 2 - countAt N p 1 := by omega
      simp only [poly,hz,h2,hy]
      interval_cases (countAt N p 1) <;> norm_num [coeff,Nat.choose] <;> linarith
    · have hl := lower true hv hz
      rw [target,ite_eq_right (by omega : countAt N p 1 + countAt N p 2 ≠ 0),
        ite_eq_right (by omega : countAt N p 1 + countAt N p 2 ≠ 1)] at hl
      simp only [ite_true] at hl
      push_cast at hl
      rw [ite_eq_right h2]
      linarith only [hl]
  rw [multi,ite_eq_right hb,add_zero]
  exact le_sub_iff_add_le'.mpr (pay_row hn true hf)

theorem net_floor (hn : threshold ≤ N) :
    (∑ p ∈ Unified77.free N, (gain N p + multi N p)) + 0.0115 * Fine66.cube N 2 + relief N ≤
      netCredit N := by
  unfold netCredit refund
  refine add_le_add ?_ le_rfl
  refine add_le_add (le_add_of_nonneg_of_le (add_nonneg (sum_nonneg fun _ _ => mark_nn _ _)
    (sum_nonneg fun _ h => tariff_nn hn true (mem_sdiff.mp h).1)) ?_) le_rfl
  exact sum_le_sum fun _ hp => multi_row hn hp

#print axioms relief_nn
#print axioms multi_nn
#print axioms net_floor

end Article169.A80N07
