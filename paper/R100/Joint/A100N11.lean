import Local99

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A100N11
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open A90N09.Joint (payment cutPrimes weight)
open B90N03.Lower (lw)
open A94N19 (screened back row)
open A96N11 (Block cell adjusted offer)
open A97N11 (cuts gross award)
open A88N05 (region PrimeBand)
open Annulus94 (pay price cost reject)
open C86N05 (rem)
variable {N : ℕ} {S T : Finset ℕ} {x : ℕ × ℕ} {b : Block}
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
theorem density_cap (N : ℕ) (c : ℝ) : Q11.density (Sift.small N c) ≤ 1 := by
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      ∏ p ∈ s, (1 - 1 / ((p:ℝ) - 1)) ≤ 1 from this _ (Sift.is_prime N c)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro hh
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hh p (mem_insert_self _ _)).two_le
    have hz : 0 ≤ 1 - 1 / ((p:ℝ)-1) :=
      sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ) < p-1)).mpr (by linarith))
    rw [prod_insert hp]
    refine (mul_le_mul_of_nonneg_left (ih fun q hq ↦ hh q (mem_insert_of_mem hq)) hz).trans ?_
    rw [mul_one]
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

theorem lw_one (hn : threshold ≤ N) : lw N 1 = 1 := by
  have hsq : Core53.z N 0.16666666666666666666 ^ 2 ≤
      Kernel53.level N 0.16666666666666666666 (A90N09.Joint.radius N) := by
    rw [A90N09.Joint.level_eq hn,A90N09.Joint.radius,Core53.z,sq,← rpow_add (A88N09.npos hn)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans
      (by decide : 1 ≤ 2) (above hn))) (by norm_num)
  simp only [lw,Kernel53.coeff,Bool.false_eq_true,ite_false,lamPreLowerGen,ite_eq_left hsq]
  unfold riLam
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · have h0 : DMinus (Kernel53.level N 0.16666666666666666666
        (A90N09.Joint.radius N)) ∅ := by simp [DMinus,descPrimes,riCond]
    rw [sum_eq_single_of_mem ∅ (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h0⟩)]
    · simp
    intro T hT ht
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht
    have hpr := Sift.is_prime _ _ p (mem_filter.mp (mem_powerset.mp (mem_filter.mp hT).1 hp)).1
    refine ite_eq_right fun eq ↦ hpr.ne_one (Nat.eq_one_of_dvd_one ?_)
    rw [← eq]
    exact dvd_prod_of_mem _ (mem_union_right _ hp)
  intro S hS hs
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hs
  have hpr := Sift.is_prime _ _ p (mem_filter.mp (mem_powerset.mp hS hp)).1
  refine sum_eq_zero fun T _ ↦ ite_eq_right fun eq ↦ hpr.ne_one (Nat.eq_one_of_dvd_one ?_)
  rw [← eq]
  exact dvd_prod_of_mem _ (mem_union_left _ hp)

theorem unit_both (hn : threshold ≤ N) (hx : x ∈ region S T N) (h : screened N x)
    (u : Bool) : pay N u x = 1 := by
  cases u
  · change payment N (lw N) x = 1
    have h1 := lw_one hn
    have hm := (B90N03.Lower.support hn (q:=1) (by rw [h1]; norm_num)).1
    unfold payment
    rw [sum_eq_single_of_mem 1 hm,ite_eq_left (Subsingleton.elim _ _),h1]
    intro q hq hne
    split
    · rename_i heq
      rw [ZMod.natCast_eq_natCast_iff] at heq
      have hd := (Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2).mpr heq.symm
      by_contra hw
      have hs := (B90N03.Lower.support hn hw).2.2.1
      have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
      exact h.2.2 q.minFac (hs (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hne,Nat.minFac_dvd q,hq0.ne'⟩)) ((Nat.minFac_dvd q).trans hd)
    rfl
  exact A96N12.unit_pay hn (mem_filter.mp hx).2 h.2.2

theorem no_back (hn : threshold ≤ N) (hx : x ∈ region S T N) (h : screened N x) :
    back N x = 0 := by
  have hv : payment N (lw N) x = 1 := unit_both hn hx h false
  unfold back
  rw [hv]
  norm_num

def cap (N : ℕ) := 8.000000000000000015 * CN N / log N

theorem cap_le (hn : threshold ≤ N) (he : Even N) : cap N ≤ 5/8 := by
  have h := (D89N01.Density.density hn he).trans (density_cap N Sift.ordinary)
  unfold cap
  rw [mul_div_assoc] at h ⊢
  linarith only [h]

theorem low_le (hn : threshold ≤ N) (he : Even N) : B90N03.Lower.mass N ≤ cap N := by
  rw [B90N03.Lower.mass_eq hn]
  refine (BL05.lower_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666)
    (A90N09.Joint.radius N)).2.trans ?_
  apply (le_div_iff₀ (A95N10.logpos hn)).mpr
  have h := BD10.density_upper hn he (by norm_num : (0.01:ℝ) ≤ 0.16666666666666666666)
    (by norm_num)
  linarith only [h,Sector.cn N]

theorem price_le (hn : threshold ≤ N) (he : Even N) (u : Bool) : price N u ≤ cap N := by
  have hl := A95N10.logpos hn
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  cases u
  · exact (sub_le_self _ (by positivity : 0 ≤ 1/10^12 * CN N / log N)).trans (low_le hn he)
  exact (sub_le_self _ (by unfold Annulus94.epsilon; positivity : 0 ≤ Annulus94.epsilon N)).trans
    (A90N09.Joint.mass_bound hn he)

def charge (N : ℕ) (x : ℕ × ℕ) : ℝ := if screened N x then 1 else 0

def ceiling (N : ℕ) (x : ℕ × ℕ) := cap N + back N x - charge N x

def defect (N : ℕ) (x : ℕ × ℕ) := max 0 (ceiling N x)

theorem screened_loss (hn : threshold ≤ N) (he : Even N)
    (hx : x ∈ region S T N) (h : screened N x) : ceiling N x ≤ -(3/8) := by
  rw [ceiling,no_back hn hx h,charge,ite_eq_left h]
  linarith only [cap_le hn he]

theorem charge_le (hn : threshold ≤ N) (hx : x ∈ region S T N) (u : Bool) :
    charge N x - back N x ≤ (if ¬(rem N x).Prime then pay N u x else 0) := by
  by_cases h : screened N x
  · rw [charge,ite_eq_left h,no_back hn hx h,ite_eq_left h.2.1,unit_both hn hx h u,sub_zero]
  rw [charge,ite_eq_right h,zero_sub]
  split
  · have hp : -back N x ≤ pay N false x := by
      change -max 0 (-payment N (lw N) x) ≤ payment N (lw N) x
      exact neg_le.mp (le_max_right _ _)
    cases u
    · exact hp
    exact hp.trans ((Annulus94.test_bounds hn hx).1.trans (Annulus94.test_bounds hn hx).2)
  exact neg_nonpos.mpr (le_max_left _ _)

theorem score_le (hn : threshold ≤ N) (he : Even N) (T : Finset ℕ) (r : ℕ) (u : Bool) :
    Clip94.score N T u r ≤ row N T (ceiling N) r := by
  have hc : (∑ x ∈ region {r} T N, (charge N x - back N x)) ≤
      cost N u (region {r} T N) := by
    rw [cost,reject,sum_filter]
    exact sum_le_sum fun _ hx ↦ charge_le hn hx u
  rw [sum_sub_distrib] at hc
  unfold Clip94.score row ceiling
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [hc,mul_le_mul_of_nonneg_right (price_le hn he u)
    (Nat.cast_nonneg (α:=ℝ) (region {r} T N).card)]

theorem adjusted_le (hn : threshold ≤ N) (he : Even N) (x : ℕ × ℕ) :
    adjusted N x ≤ ceiling N x := by
  have hl := A95N10.logpos hn
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  unfold adjusted A95N11.net A96N11.extra ceiling charge
  linarith only [low_le hn he,(by positivity : 0 ≤ 1/10^45 * CN N / log N)]


/-- The signed lower score is redundant even before clipping. -/
theorem lower_dominated (hn : threshold ≤ N) (T : Finset ℕ) (r : ℕ) :
    Clip94.score N T false r ≤ row N T (adjusted N) r := by
  have hc : (∑ x ∈ region {r} T N, (charge N x - back N x)) ≤
      cost N false (region {r} T N) := by
    rw [cost,reject,sum_filter]
    exact sum_le_sum fun _ hx ↦ charge_le hn hx false
  rw [sum_sub_distrib] at hc
  have hl := A95N10.logpos hn
  have hp : 0 < CN N := by linarith only [Sector.cn N]
  have hd : price N false ≤ B90N03.Lower.mass N - 1/10^45 * CN N / log N := by
    simp only [price,Bool.false_eq_true,ite_false]
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [div_pos hp hl]
  unfold Clip94.score row adjusted A95N11.net A96N11.extra
  unfold charge at hc
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [hc,mul_le_mul_of_nonneg_right hd
    (Nat.cast_nonneg (α:=ℝ) (region {r} T N).card)]

def reduced (N : ℕ) (T : Finset ℕ) (r : ℕ) :=
  max 0 (max (row N T (adjusted N) r) (Clip94.score N T true r))

def total (N : ℕ) (S T : Finset ℕ) := ∑ r ∈ S, reduced N T r

theorem reduce_offer (hn : threshold ≤ N) (S T : Finset ℕ) :
    (∑ x ∈ region S T N, A95N11.net N x) + offer N S T = total N S T := by
  rw [← A94N19.rows,offer,← sum_add_distrib,total]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [A96N11.bid,add_sub_cancel,Clip94.choose,reduced]
  have h := lower_dominated hn T r
  exact le_antisymm
    (max_le ((le_max_left _ _).trans (le_max_right _ _))
      (max_le (le_max_left _ _) (max_le (h.trans ((le_max_left _ _).trans (le_max_right _ _)))
        ((le_max_right _ _).trans (le_max_right _ _)))))
    (max_le ((le_max_left _ _).trans (le_max_right _ _))
      (max_le (le_max_left _ _) (((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _))))

theorem reduced_le (hn : threshold ≤ N) (he : Even N) (T : Finset ℕ) (r : ℕ) :
    reduced N T r ≤ max 0 (row N T (ceiling N) r) :=
  max_le_max le_rfl (max_le (sum_le_sum fun x _ ↦ adjusted_le hn he x) (score_le hn he T r true))

theorem total_le (hn : threshold ≤ N) (he : Even N) (S T : Finset ℕ) :
    total N S T ≤ ∑ x ∈ region S T N, defect N x := by
  rw [← A94N19.rows]
  refine sum_le_sum fun r _ ↦ (reduced_le hn he T r).trans (max_le ?_ ?_)
  · exact sum_nonneg fun _ _ ↦ le_max_left _ _
  exact sum_le_sum fun _ _ ↦ le_max_right _ _


theorem symmetric (N : ℕ) (x : ℕ × ℕ) :
    A95N11.net N x.swap = A95N11.net N x ∧ defect N x.swap = defect N x := by
  have hb : back N x.swap = back N x := by
    simp only [back,payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  have hs : screened N x.swap ↔ screened N x := by
    simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  simp only [A95N11.net,defect,ceiling,charge,hb,hs,and_self]

/-- The two permitted orientations retain their original band restrictions. -/
theorem gross_exact (hn : threshold ≤ N) (b : Block) :
    gross N b + A97N11.fee N =
      if PrimeBand b.1 N then
        if PrimeBand b.2 N then max (total N b.1 b.2) (total N b.2 b.1)
        else total N b.2 b.1
      else total N b.1 b.2 := by
  have hr := reduce_offer hn b.2 b.1
  rw [A94N19.swapped N _ _ _ (fun x ↦ (symmetric N x).1)] at hr
  rw [gross,sub_add_cancel,cell,award]
  split
  · split
    · rw [A96N11.score,add_max,hr,reduce_offer hn]
    exact hr
  exact reduce_offer hn _ _

theorem gross_bounds (hn : threshold ≤ N) (he : Even N) (b : Block) :
    0 ≤ gross N b + A97N11.fee N ∧
    gross N b + A97N11.fee N ≤ ∑ x ∈ cell N b, defect N x := by
  have nn (S T : Finset ℕ) : 0 ≤ total N S T :=
    sum_nonneg fun _ _ ↦ le_max_left _ _
  have hr := total_le hn he b.2 b.1
  rw [A94N19.swapped N _ _ _ (fun x ↦ (symmetric N x).2)] at hr
  rw [gross_exact hn,cell]
  split
  · split
    · exact ⟨(nn _ _).trans (le_max_left _ _),max_le (total_le hn he _ _) hr⟩
    exact ⟨nn _ _,hr⟩
  exact ⟨nn _ _,total_le hn he _ _⟩

theorem defect_eq (hn : threshold ≤ N) (he : Even N) (hx : x ∈ region S T N) :
    defect N x = if ¬screened N x then cap N + back N x else 0 := by
  by_cases hs : screened N x
  · rw [defect,max_eq_left ((screened_loss hn he hx hs).trans (by norm_num)),
      ite_eq_right (not_not.mpr hs)]
  rw [defect,ceiling,charge,ite_eq_right hs,ite_eq_left hs,sub_zero,max_eq_right]
  have hl := A95N10.logpos hn
  have hp : 0 < CN N := by linarith only [Sector.cn N]
  exact add_nonneg (by unfold cap; positivity) (le_max_left _ _)

/-- Only sites outside the screened composites can fund a positive gross. -/
theorem gross_defect (hn : threshold ≤ N) (he : Even N) (b : Block) :
    gross N b + A97N11.fee N ≤
      ∑ x ∈ (cell N b).filter (fun x ↦ ¬screened N x), (cap N + back N x) := by
  rw [sum_filter]
  exact (gross_bounds hn he b).2.trans_eq
    (sum_congr rfl fun _ hx ↦ defect_eq hn he (S:=b.1) (T:=b.2) hx)

theorem fully_screened (hn : threshold ≤ N) (he : Even N)
    (h : ∀ x ∈ cell N b, screened N x) : gross N b = -A97N11.fee N := by
  have hz : (cell N b).filter (fun x ↦ ¬screened N x) = ∅ :=
    filter_eq_empty_iff.mpr fun x hx ↦ not_not.mpr (h x hx)
  have hu := gross_defect hn he b
  rw [hz,sum_empty] at hu
  linarith only [hu,(gross_bounds hn he b).1]


open A97N11 (overlap load face)
open Boundary99 (best estimate)
variable {P : Finset Block}

/-- The loss caused by a block is measured relative to removing it. -/
def marginal (N : ℕ) (P : Finset Block) (b : Block) :=
  overlap N P - overlap N (P.erase b)

theorem marginal_nn (N : ℕ) (P : Finset Block) (b : Block) : 0 ≤ marginal N P b := by
  refine sub_nonneg.mpr (sum_le_sum fun x _ ↦ max_le_max le_rfl (sub_le_sub ?_ le_rfl))
  unfold load
  exact sum_le_sum_of_subset_of_nonneg (erase_subset b P) fun a _ _ ↦ by split <;> norm_num

theorem optimal_cost (hp : P ⊆ cuts N) (hm : estimate N P = best N) (hb : b ∈ P) :
    A99N12.Fine.fee N + marginal N P b ≤ gross N b + A97N11.fee N := by
  have hd := (Boundary99.le_best ((erase_subset b P).trans hp)).trans_eq hm.symm
  have hc : ((P.erase b).card : ℝ) + 1 = P.card := by
    exact_mod_cast card_erase_add_one hb
  unfold estimate A97N11.value Boundary99.saving at hd
  rw [← add_sum_erase P (gross N) hb,← hc] at hd
  unfold marginal
  linarith only [hd]

theorem optimal_defect (hn : threshold ≤ N) (he : Even N) (hp : P ⊆ cuts N)
    (hm : estimate N P = best N) (hb : b ∈ P) :
    A99N12.Fine.fee N + marginal N P b ≤
      ∑ x ∈ (cell N b).filter (fun x ↦ ¬screened N x), (cap N + back N x) :=
  (optimal_cost hp hm hb).trans (gross_defect hn he b)

theorem optimal_pos (hn : threshold ≤ N) (hp : P ⊆ cuts N)
    (hm : estimate N P = best N) (hb : b ∈ P) : 0 < gross N b + A97N11.fee N := by
  have hf : 0 < A99N12.Fine.fee N := by
    have hh := P13.hpos (above hn)
    unfold A99N12.Fine.fee
    positivity
  exact (add_pos_of_pos_of_nonneg hf (marginal_nn N P b)).trans_le (optimal_cost hp hm hb)

theorem optimal_unscreened (hn : threshold ≤ N) (he : Even N) (hp : P ⊆ cuts N)
    (hm : estimate N P = best N) (hb : b ∈ P) :
    ∃ x ∈ cell N b, ¬screened N x := by
  by_contra! h
  have hh := optimal_pos hn hp hm hb
  rw [fully_screened hn he h,neg_add_cancel] at hh
  exact lt_irrefl _ hh


/-- A paying row must cover its screened composites before it can contribute. -/
def viable (N : ℕ) (S T : Finset ℕ) : Prop :=
  PrimeBand T N ∧ ∃ r ∈ S,
    (((region {r} T N).filter (screened N)).card : ℝ) <
      cap N * (region {r} T N).card + (∑ x ∈ region {r} T N, back N x)

theorem viable_of_pos (hn : threshold ≤ N) (he : Even N) (ht : PrimeBand T N)
    (h : 0 < total N S T) : viable N S T := by
  refine ⟨ht,?_⟩
  by_contra! hnone
  apply (not_le.mpr h)
  refine sum_nonpos fun r hr ↦ (reduced_le hn he T r).trans (max_le le_rfl ?_)
  unfold row ceiling charge
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,mul_comm]
  exact sub_nonpos.mpr (hnone r hr)

theorem optimal_row (hn : threshold ≤ N) (he : Even N) (hp : P ⊆ cuts N)
    (hm : estimate N P = best N) (hb : b ∈ P) :
    viable N b.1 b.2 ∨ viable N b.2 b.1 := by
  have hh := optimal_pos hn hp hm hb
  rw [gross_exact hn] at hh
  split at hh
  · rename_i h1
    split at hh
    · rename_i h2
      exact (lt_max_iff.mp hh).imp (viable_of_pos hn he h2) (viable_of_pos hn he h1)
    exact Or.inr (viable_of_pos hn he h1 hh)
  rename_i h1
  exact Or.inl (viable_of_pos hn he ((mem_filter.mp (hp hb)).2.resolve_left h1) hh)

/-- Pruning all blocks which fail both row tests preserves the exact R99 maximum. -/
def eligible (N : ℕ) := (cuts N).filter fun b ↦ viable N b.1 b.2 ∨ viable N b.2 b.1

theorem pruned_best (hn : threshold ≤ N) (he : Even N) :
    best N = ((eligible N).powerset.image (estimate N)).max'
      ((powerset_nonempty _).image _) := by
  obtain ⟨P,hp,hm⟩ := Boundary99.attained N
  have hs : P ⊆ eligible N := fun _ hb ↦ mem_filter.mpr ⟨hp hb,optimal_row hn he hp hm hb⟩
  refine le_antisymm (hm.symm.trans_le (le_max' _ _ (mem_image_of_mem _ (mem_powerset.mpr hs)))) ?_
  obtain ⟨Q,hq,hv⟩ := mem_image.mp (max'_mem ((eligible N).powerset.image (estimate N))
    ((powerset_nonempty _).image _))
  exact hv.symm.trans_le (Boundary99.le_best ((mem_powerset.mp hq).trans (filter_subset _ _)))

#print axioms unit_both
#print axioms no_back
#print axioms screened_loss
#print axioms lower_dominated
#print axioms gross_exact
#print axioms gross_defect
#print axioms fully_screened
#print axioms optimal_defect
#print axioms optimal_unscreened
#print axioms optimal_row
#print axioms pruned_best
end Article169.A100N11
