import Surface21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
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

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Height21
open Review208
variable {q : ℕ} [NeZero q] {F : ℝ → ℂ} {n : ℕ}

/-- Pushforward by height only. It involves no Fourier vectors or spectral tests. -/
def Tiles (q : ℕ) [NeZero q] (b : Bool) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f →
    (∑' i : Cosets (Period21.valid (q := q) b),
      ∫⁻ z, ENNReal.ofReal (f (Cosets21.point i z).im) ∂areaAt q) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y / y^2)

theorem radial {c : ℝ} (hc : 0 < c) (hf : FoldPairs.test F) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal ((y * ‖F (c*y)‖^2) / y^2)) =
      ENNReal.ofReal (∫ u in Ioi (0:ℝ), ‖F u‖^2 / u) := by
  let G := fun x : ℝ => ‖F x‖^2 / x
  have hi : IntegrableOn (fun y => G (y*c)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_right_iff G 0 hc).mpr
    simpa only [zero_mul] using Cell25.integrableOn_norm_sq_div hf
  have hd : (fun y => (y * ‖F (c*y)‖^2) / y^2) = fun y => c • G (y*c) := by
    funext y
    dsimp only [G,smul_eq_mul]
    rw [mul_comm c y,← mul_div_assoc,mul_comm c,mul_div_mul_right _ _ hc.ne']
    by_cases hy : y = 0
    · simp [hy]
    · field_simp
  change (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal ((fun y => (y * ‖F (c*y)‖^2) / y^2) y)) = _
  rw [hd,← ofReal_integral_eq_lintegral_ofReal (f := fun y => c • G (y*c)) (Integrable.smul c hi),integral_smul]
  · simpa only [zero_mul] using congrArg ENNReal.ofReal (integral_comp_mul_right_Ioi' G 0 hc)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    change 0 < y at hy
    change 0 ≤ c • (‖F (y*c)‖^2 / (y*c))
    rw [smul_eq_mul]
    positivity

theorem summable (hn : 0 < n) (hf : FoldPairs.test F) (b : Bool) (z : ℍ) :
    Summable (fun i => ‖Period21.term q n b F i z‖ ^ 2) := by
  obtain ⟨a,d,ha,had,h⟩ : ∃ a d : ℝ, 0 < a ∧ a ≤ d ∧ Function.support F ⊆ Icc a d := by
    by_cases h0 : (tsupport F).Nonempty
    · obtain ⟨a,ha⟩ := hf.2.1.exists_isLeast h0
      obtain ⟨d,hd⟩ := hf.2.1.exists_isGreatest h0
      exact ⟨a,d,hf.2.2 ha.1,hd.2 ha.1,fun _ hh =>
        ⟨ha.2 (subset_tsupport F hh),hd.2 (subset_tsupport F hh)⟩⟩
    · exact ⟨1,1,one_pos,le_rfl,fun u hu => (h0 ⟨u,subset_tsupport F hu⟩).elim⟩
  obtain ⟨s,_,t⟩ := Period21.finite (q := q) hn b ha had one_pos (by simpa using h :
    Function.support F ⊆ Icc (a*1) (d*1)) z
  exact summable_of_ne_finset_zero (s := s) (fun i hi => by simp [t i hi])

theorem term_sq {b : Bool} (i : Cosets (Period21.valid (q := q) b)) (z : ℍ) :
    ‖Period21.term q n b F i z‖ ^ 2 =
      (Cosets21.point i z).im * ‖F (2 * Real.pi * n * (Cosets21.point i z).im)‖ ^ 2 := by
  have h (t : ℝ) : ‖eAdd t‖ = 1 := by simp [eAdd,Complex.norm_exp]
  simp only [Period21.term,Period21.shape,norm_mul,h,mul_one,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Cosets21.point i z).im_pos.le]
  split <;> simp
#print axioms radial
#print axioms summable
#print axioms term_sq
variable {b : Bool}

theorem unfold_tiles (hn : 0 < n) (t : Tiles q b) : Surface21.Unfold q n b := by
  intro F hf
  let e := Period21.valid (q := q) b
  letI : Countable (Cosets e) := Series21.countable_cosets e
  have me (i : Cosets e) : Measurable (fun z => ‖Period21.term q n b F i z‖^2) :=
    ((Series21.term_continuous hf n b i).norm.pow 2).measurable
  have mm : Measurable (Period21.diagonal q n b F) := Measurable.tsum me
  have nn : 0 ≤ᵐ[areaAt q] Period21.diagonal q n b F :=
    Eventually.of_forall (fun z => tsum_nonneg fun i => sq_nonneg _)
  have eq : (∫⁻ z, ENNReal.ofReal (Period21.diagonal q n b F z) ∂areaAt q) =
      ENNReal.ofReal (∫ u in Ioi (0:ℝ), ‖F u‖^2 / u) := by
    let c := 2 * Real.pi * n
    have hc : 0 < c := by unfold c; positivity
    let f := fun y => y * ‖F (c*y)‖^2
    have mf : Measurable f := by
      have hf' := hf.1.continuous
      unfold f
      exact Continuous.measurable (by fun_prop)
    have he (z : ℍ) : ENNReal.ofReal (Period21.diagonal q n b F z) =
        ∑' i : Cosets e, ENNReal.ofReal (‖Period21.term q n b F i z‖^2) :=
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (Height21.summable hn hf b z)
    simp_rw [he]
    rw [lintegral_tsum (fun i => (me i).ennreal_ofReal.aemeasurable),← radial hc hf,← t f mf]
    apply tsum_congr
    intro i
    simp only [Height21.term_sq,f,c]
  have hi : Integrable (Period21.diagonal q n b F) (areaAt q) :=
    ⟨mm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal nn).mpr (by rw [eq];exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn] at eq
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae nn) _).mp eq
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  exact div_nonneg (sq_nonneg _) (le_of_lt (show 0 < u from hu))
#print axioms unfold_tiles
end Height21
end R21
end GoldbachBelowTwo.Hydra051.Independent
