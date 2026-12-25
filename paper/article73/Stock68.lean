import Live68
/-! Transfer one joint cutoff to the canonical continuous spectrum. The two
    positive-infinity traces are needed only in the same-sign case. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups ComplexConjugate ContDiff
open Filter MeasureTheory Topology GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236 Z216.Fold.Print.T17 Z216.Fold.Print Review208
namespace GoldbachBelowTwo.Hydra051.RealCut68
open FoldPairs FoldPairs.EKBlock FoldPairs.ReadLine
variable {T F : Maa} {H K : HolData} {z h n : ℕ} {b : Bool} {f : ℝ → ℂ}
  {X : Type} [Fintype X] {U : ℝ → X → ℍ → ℂ} {r : ℝ → X → ℤ → ℂ}

def rawI (z : ℕ) (t : ℝ) (i : Both z) (d : ℤ) : ℂ := col z 1 d t i / contScale t d

def signal (z h n : ℕ) (b : Bool) (r : ℝ → X → ℤ → ℂ) (U : ℝ → X → ℍ → ℂ) :=
  product (wCol r h) (right U (sigmaOne z) (Review101.idx b n))

theorem standard [Fintype (Review205.Seeds z)] (hh : 0 < h) (hn : 0 < n) (b : Bool)
    {t : ℝ} (ht : 0 < t) :
    signal z h n b (rawI z) (ReadLine.actual z) t = FoldPairs.density z b h n t := by
  have el (i : Both z) : wCol (rawI z) h t i = col z 1 h t i := by
    unfold wCol rawI
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (scale_ne t (show (h:ℤ) ≠ 0 by positivity))]
  have er (i : Both z) : right (ReadLine.actual z) (sigmaOne z) (Review101.idx b n) t i =
      col z (sigmaOne z) (Review101.idx b n) t i :=
    (read_col ht _ (idx_ne b hn) i).symm
  simp only [signal, product, el, er]
  rw [FoldPairs.density, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,col,FoldPairs.entry,ite_true,Bool.false_eq_true,ite_false]
  exact add_comm _ _

def joint (T : Maa) (H : HolData) (dt : (table T H).Discrete) (z h n : ℕ)
    (b : Bool) (f D : ℝ → ℂ) (j : ℕ) : ℂ :=
  ((∑ i ∈ mc17 dt (j:ℝ), mBook (table T H) z b h n f (realLine false f 0) i) +
    (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table T H) z h n f k.val i)) +
    (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ), D t * Scalar208.kernel b f t

theorem transport [Fintype (Review205.Seeds z)] (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (et : Expansion T 1) (ef : Expansion F 1)
    (ut : Expansion T (sigmaCusp z 1)) (uf : Expansion F (sigmaCusp z 1))
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F K).BasisAt z)
    (pe : Petersson (areaAt z) z K) (dt : (table T H).Discrete)
    (cmp : Windows T F h (fun j => densityII h r (Review101.idx true (j+1)))
      (fun j => densityII h (rawI z) (Review101.idx true (j+1))))
    (rows : ∀ᵐ t : ℝ, 0 < t → (∀ i, Live z (1/4+t^2) (r t i) (U t i)) ∧
      (∀ i, Live z (1/4+t^2) (rawI z t i) (ReadLine.actual z t i)))
    (pos : b = false → (∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i)) ∧
      totalII T H dt z h r ∧ totalII F K base.discrete z h (rawI z))
    (trace : Tendsto (joint T H dt z h n b f (signal z h n b r U)) atTop (𝓝 (geom z b h n f))) :
    Tendsto (joint F K base.discrete z h n b f (FoldPairs.density z b h n)) atTop (𝓝 (geom z b h n f)) := by
  have ds := allCharts hz cmp rows
  rw [ae_restrict_iff' measurableSet_Ioi] at ds
  have bt := row_posPower et cmp.table_pos ct
  have bf := row_posPower (z := z) ef base.pos (fun i => ⟨_,base.cusp i⟩)
  apply trace.congr'
  filter_upwards with j
  have cint : (∫ t in Set.Ioc (0:ℝ) (j:ℝ), signal z h n b r U t * Scalar208.kernel b f t) =
      ∫ t in Set.Ioc (0:ℝ) (j:ℝ), FoldPairs.density z b h n t * Scalar208.kernel b f t := by
    apply integral_congr_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ds] with t e ht
    exact congrArg (· * Scalar208.kernel b f t) ((e ht.1 (sigmaOne z) (Review101.idx b n)).trans
      (standard hh hn b ht.1))
  unfold joint
  rw [cint, mBook_rows hz cmp hh H K dt base.discrete (j:ℝ) et ef ct base bt bf b hn ut uf f (realLine false f 0)]
  congr 2
  cases b with
  | true => rfl
  | false =>
    obtain ⟨ch,tt,tf⟩ := pos rfl
    refine mixed hz hh cmp et ef ct base dt ?_ tt tf hn ch (fun k => (pe k).cusp) false f j
    filter_upwards [rows] with t e ht
    exact ⟨fun i => ((e ht).1 i).forget, fun i => ((e ht).2 i).forget⟩

#print axioms standard
#print axioms transport
end GoldbachBelowTwo.Hydra051.RealCut68
