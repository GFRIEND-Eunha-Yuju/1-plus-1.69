import Negative75
import RealCut68
import EKRowGrowth051
/-! Two genuinely different spectral tables. Read mixed terms on the unshifted
Fricke chart, without equating, normalizing or ordering the rows of the first table. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical UpperHalfPlane Matrix MatrixGroups ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
open Z216.Fold.Print (realLine holo)
namespace GoldbachBelowTwo.Hydra051.TwoTables75
open FoldPairs FoldPairs.ReadLine FoldPairs.EKBlock
variable {q h n m : ℕ} [NeZero q] {T F : Maa} {H K : HolData} {U : ℝ → Fin m → ℍ → ℂ}

abbrev Compare (T F : Maa) (q h : ℕ) (U : ℝ → Fin m → ℍ → ℂ) :=
  Windows T F h (fun j => product (ReadLine.column U 1 h)
    (ReadLine.column U 1 (Review101.idx true (j+1)))) (infinityCol q h)

abbrev Actual (q : ℕ) (U : ℝ → Fin m → ℍ → ℂ) :=
  ∀ᵐ t : ℝ, 0 < t → ∀ w ∈ gens q t (U t), ReadLine.Full q t w

theorem continuous_pair (hh : 0 < h) (cmp : Compare T F q h U) (rows : Actual q U)
    (a : SL2R) {d : ℤ} (hd : d ≠ 0) :
    product (ReadLine.column U 1 h) (ReadLine.column U a d) =ᵐ[plusMeasure]
      (fun t => ∑' i : Both q, conj (col q 1 h t i) * col q a d t i) := by
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [rows,(ae_restrict_iff' measurableSet_Ioi).mp cmp.continuous_all] with t hw he ht
  refine Negative75.transfer a ht hh hd ?_ (he ht)
  intro w hg
  have r := hw ht w hg
  exact ⟨r,Row32.horizontal_cont r.2.1 1 t,Row32.horizontal_cont r.2.1 a t⟩

theorem folded (b : Bool) (hh : 0 < h) (hn : 0 < n) (cmp : Compare T F q h U) (rows : Actual q U) :
    ∀ᵐ t : ℝ, 0 < t → product (ReadLine.column U 1 h)
      (ReadLine.column U (fricke q (NeZero.pos q)) (Review101.idx b n)) t =
      FoldTrace75.block q b h n t + FoldTrace75.block q b h n (-t) := by
  have e := continuous_pair hh cmp rows (fricke q (NeZero.pos q)) (idx_ne b hn)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp e] with t he ht
  exact (he ht).trans (Negative75.standard b hh hn ht.ne')

open Finset in
theorem discrete_cap (b : Bool) (hh : 0 < h) (hn : 0 < n) (cmp : Compare T F q h U)
    (et : Expansion T 1) (ef : Expansion F 1)
    (ut : Expansion T (fricke q (NeZero.pos q))) (uf : Expansion F (fricke q (NeZero.pos q)))
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm q κ (T.form i)) (base : (table F K).BasisAt q)
    (dt : (table T H).Discrete) (f : ℝ → ℂ) (R : ℝ) :
    ∑ i ∈ mc17 dt R, Fricke64.wm q T b h n f i =
      ∑ i ∈ mc17 base.discrete R, Fricke64.wm q F b h n f i := by
  have bt := row_posPower et cmp.table_pos ct
  have bf := row_posPower (z:=q) ef base.pos (fun i => ⟨_,base.cusp i⟩)
  let s := mc17 dt R
  let t := mc17 base.discrete R
  let D := s.image T.ev ∪ t.image F.ev
  have a : ∀ i ∈ s, T.ev i ∈ D := fun _ hi => mem_union_left _ (mem_image_of_mem _ hi)
  have d : ∀ i ∈ t, F.ev i ∈ D := fun _ hi => mem_union_right _ (mem_image_of_mem _ hi)
  rw [← sum_fiberwise_of_maps_to a, ← sum_fiberwise_of_maps_to d]
  refine sum_congr rfl fun x hx => ?_
  have hs : ∀ i, i ∈ s ↔ T.ev i ≤ 1/4 + R^2 := mem_mc17_table dt R
  have ht : ∀ i, i ∈ t ↔ F.ev i ≤ 1/4 + R^2 := mem_mc17_table base.discrete R
  have hp := holds_of_mem (P := fun y : ℝ => y ≤ 1/4 + R^2) hs ht hx
  have hsx := full_mFibre (P := fun y : ℝ => y ≤ 1/4 + R^2) hs hp
  have htx := full_mFibre (P := fun y : ℝ => y ≤ 1/4 + R^2) ht hp
  have hx' := cmp.pos_of_mem hx
  have sep := separation_of_rows (NeZero.pos q) hx' hsx htx et ef (fun i _ => ct i)
    (fun i _ => ⟨_,base.cusp i⟩) (fun i _ => bt i) (fun i _ => bf i)
  have hpair := pair_of_expansion EKLimit.compact_approx cmp hh hx' hsx htx et ef sep ut uf (idx_ne b hn)
  let w := factor h n x * transform b f (realLine false f 0) (spec x)
  have aux (M : Maa) (S : Finset ℕ) :
      (∑ i ∈ mFibre M S x, Fricke64.wm q M b h n f i) =
        (∑ i ∈ mFibre M S x, EKBlock.pair M h (fricke q (NeZero.pos q)) (Review101.idx b n) i) * w := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [Fricke64.wm,(mem_filter.mp hi).2,mul_assoc]
    rfl
  exact (aux T s).trans ((congrArg (· * w) hpair).trans (aux F t).symm)

def Same (T : Maa) (H : HolData) (dt : (table T H).Discrete) (q h : ℕ) (C : ℕ → ℝ → ℂ) : Prop :=
  ∀ l : ℕ, 0 < l → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    Tendsto (jointII T H dt (C l) h l f) atTop (𝓝 (geomII q h l f))

theorem weight (hh : 0 < h) (cmp : Compare T F q h U) (rows : Actual q U)
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm q κ (T.form i)) (base : (table F K).BasisAt q)
    (dt : (table T H).Discrete)
    (tt : Same T H dt q h (fun l => product (ReadLine.column U 1 h) (ReadLine.column U 1 l)))
    (tf : Same F K base.discrete q h (sameII q h))
    (k : Weights false) (l : ℕ) (hl : 0 < l) : holMix H k.val h 1 l = holMix K k.val h 1 l := by
  have hc : product (ReadLine.column U 1 h) (ReadLine.column U 1 l) =ᵐ[plusMeasure] sameII q h l :=
    continuous_pair hh cmp rows 1 (Int.natCast_ne_zero.mpr hl.ne')
  have eq := Split67.separate (fun i => massII H h l i - massII K h l i) (by
    intro f hd hs hp
    have lim := (tt l hl f hd hs hp).sub (tf l hl f hd hs hp)
    rw [sub_self] at lim
    apply lim.congr'
    filter_upwards with j
    simp only [jointII, discII_cap (NeZero.pos q) cmp hh hl et ef ct base dt,
      contII_cap hc, sub_mul, Finset.sum_sub_distrib]
    ring) k
  have hn : (Real.sqrt ((h:ℝ)*l):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hk : ((k.val-1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k.val-1)).ne'
  exact mul_left_cancel₀ hk (mul_right_cancel₀ hn (sub_eq_zero.mp eq))
/-- The primitive column (0,1) has width q; its determinant-one scaling is W_q. -/
private theorem hol_scaling {q : ℕ} (hq : 0 < q) : IsScalingMatrix q (fricke q hq) := by
  let u : Review200.PrintedRaw.Lift := ⟨0, -1, 1, 0, by norm_num⟩
  have hw : (0 : ℤ) < q := by exact_mod_cast hq
  have hd : ∀ j : ℤ, (q : ℤ) ∣ u.c ^ 2 * j ↔ (q : ℤ) ∣ j := by simp [u]
  have he : u.mat * Projective59.diag q hw = fricke q hq := by
    ext i j
    fin_cases i <;> fin_cases j <;> change ent _ _ _ = ent _ _ _ <;>
      simp only [lsEnt_mul] <;>
      simp [u, Review200.PrintedRaw.Lift.mat, Projective59.diag, fricke, ent, div_eq_mul_inv]
  rw [← he]
  exact (Projective59.scale_diag u q hw hd (Bridge38.conj_iff q u)).1

theorem hol_term (hn : 0 < n) (p : Petersson (areaAt q) q K)
    (cH : ∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (H.form k.val i))
    (ii : ∀ k : Weights false, ∀ l : ℕ, 0 < l → holMix H k.val h 1 l = holMix K k.val h 1 l)
    (T F : Maa) (f : ℝ → ℂ) (k : Weights false) :
    (∑ i, Fricke64.wk q T H h n f k.val i) = (∑ i, Fricke64.wk q F K h n f k.val i) := by
  have e : holMix H k.val h (fricke q (NeZero.pos q)) n = holMix K k.val h (fricke q (NeZero.pos q)) n :=
    psiQ_sum_read (fun i => conj (psiQ k.val (H.form k.val i) 1 h))
      (fun i => conj (psiQ k.val (K.form k.val i) 1 h)) (NeZero.pos q) (hol_scaling (NeZero.pos q))
      (cH k) (fun i => (p k).cusp i) (ii k) hn
  have fac (M : Maa) (P : HolData) :
      (∑ i, Fricke64.wk q M P h n f k.val i) =
      ((k.val-1).factorial:ℂ) * holMix P k.val h (fricke q (NeZero.pos q)) n *
        (Real.sqrt ((h:ℝ)*n):ℂ) * holo f k.val := by
    simp only [holMix,Fricke64.wk,Finset.mul_sum, Finset.sum_mul,mul_assoc]
    rfl
  rw [fac,fac,e]
#print axioms folded
#print axioms discrete_cap
#print axioms weight
#print axioms hol_term
end GoldbachBelowTwo.Hydra051.TwoTables75
