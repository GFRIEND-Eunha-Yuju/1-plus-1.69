import FoldWitness
import CuspT
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

/-- Single-level spectral data at the unreflected parameters. Both rows belong
to the same wave at a.e. parameter. The formulas are on the full real axis. -/
def TPaper : Prop := ∀ (q : ℕ) [NeZero q],
  ∃ (T : Maa) (H : HolData) (dt : (table T H).Discrete) (m : ℕ) (U : Family m) (c d : Coeff m),
    Expansion T 1 ∧ Expansion T (fricke q (NeZero.pos q)) ∧
    (∀ i, ∃ κ : ℂ, IsMaassCuspForm q κ (T.form i)) ∧
    (∀ i, 0 < T.ev i) ∧
    (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (H.form k.val i)) ∧
    (∀ᵐ t : ℝ, ∀ i,
      (∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, U t i (γ • z) = U t i z) ∧
      ContDiffOn ℝ 1 (↑ₕ (U t i)) UpperHalfPlane.upperHalfPlaneSet ∧
      Fourier t (U t i) (c t i) ∧
      Fourier t (fun z => U t i (fricke q (NeZero.pos q) • z)) (d t i)) ∧
    DiscreteBound dt ∧ SignedMoment c ∧
    ∀ h : ℕ, 0 < h →
      AxisMinus T q h (fun j => FoldPairs.product (printed c h)
        (printed c (Review101.idx true j))) ∧
      AxisPlus T H q h (fun l => FoldPairs.product (printed c h) (printed c l)) ∧
      ∀ (b : Bool) (n : ℕ), 0 < n → ∀ f, test f →
        AxisAcross q T H b h n f (FoldPairs.product (printed c h) (printed d (Review101.idx b n)))

theorem t17Data_of_axis (s : TPaper) : T17Data := by
  intro q hq b f hf h n hh hn
  obtain ⟨T,H,dt,m,U,c,d,ei,ew,ct,hp,hol,row,disc,mom,fm⟩ := s q
  obtain ⟨U',c',d',hi,hw,eu,ec,ed⟩ :=
    maskCharts U c d (fricke q (NeZero.pos q)) (by
      filter_upwards [row] with t r i
      exact ⟨by simpa only [one_smul] using (r i).2.2.1,(r i).2.2.2⟩)
  have sm : ∀ᵐ t : ℝ, ∀ i, SmoothRow q (U' t i) := by
    filter_upwards [eu,row] with t e r i
    rw [e]
    exact smoothRow_of_contDiffOn one_ne_zero (r i).1 (r i).2.1
  obtain ⟨mn,pl,mx⟩ := fm h hh
  refine ⟨T,H,dt,_,foldFamily U',foldCoeff c',foldCoeff d',ei,ew,ct,?_,
    AtChart.fold hi,AtChart.fold hw,square_mask ec mom,?_,?_,?_,?_⟩
  · filter_upwards [smoothRow_fold sm] with _ u _
    exact u
  · exact ⟨hp,disk_bound hp disc false h hh,
      fun j => disk_bound hp disc true (j+1) (Nat.succ_pos j),
      cont_ae (bound_signed mom false h hh) (turn_square ec h),
      fun j => cont_ae (bound_signed mom true (j+1) (Nat.succ_pos j)) (turn_square ec _)⟩
  · exact neg_axis mn (fun j => turn_agree ec ec h _)
  · exact fun _ => ⟨hol,pos_axis pl (fun l _ => turn_agree ec ec h l)⟩
  · exact cross_axis (mx b n hn f hf) (turn_agree ec ed h _)

#print axioms t17Data_of_axis
end GoldbachBelowTwo.Hydra051.Independent
