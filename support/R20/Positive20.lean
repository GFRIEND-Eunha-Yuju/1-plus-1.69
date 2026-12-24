import Angle20
import R25
import R26
import R27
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
namespace R20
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
namespace Positive20
set_option maxHeartbeats 400000
open scoped FourierTransform
open R27 Angle20
/-- Sum over the even weights 2p before unfolding the height integral. -/
def packetSeed (g : ℝ → ℂ) (u w s : ℝ) : ℂ :=
  R17.N12.η ((1/2:ℝ)*Real.log (w/u)) *
    Orbital19.lifted g (2 * Real.sqrt (u*w)) s *
      Complex.exp ((((u+w)*s:ℝ):ℂ)*Complex.I)

def angularCoeff (g : ℝ → ℂ) (u w : ℝ) (p : ℤ) : ℂ :=
  𝓕 (liftAngle (packetSeed g u w)) (p:ℝ) * (-1:ℂ)^p

theorem smoothSeed {g : ℝ → ℂ} (hg : FoldPairs.test g) (u w : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (liftAngle (packetSeed g u w)) := by
  apply Angle20.smooth
  · unfold packetSeed
    have q : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (u+w)*s) := contDiff_const.mul contDiff_id
    have p : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (((u+w)*s:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp q
    exact (contDiff_const.mul (Orbital19.smooth g hg.1 _)).mul
      ((p.mul (contDiff_const (c := Complex.I))).cexp)
  intro s hs
  simp only [packetSeed,Orbital19.lifted,R17.N12.η_zero hs,zero_mul,mul_zero]

theorem expansion {g : ℝ → ℂ} (hg : FoldPairs.test g) (u w s : ℝ) :
    HasSum (fun p : ℤ => angularCoeff g u w p * (cayley s)^p) (packetSeed g u w s) := by
  have h := R26.hasSum_fourier_exp _ (smoothSeed hg u w)
    (fun _ h => Angle20.vanish _ h) (angle s) (abs_angle_lt_half s).le
  rw [angle, Angle20.value] at h
  have e (p : ℤ) : angularCoeff g u w p * (cayley s)^p =
      𝓕 (liftAngle (packetSeed g u w)) (p:ℝ) *
          Complex.exp (((2 * Real.pi * (p:ℝ) * angle s:ℝ):ℂ) * Complex.I) := by
    rw [angularCoeff,mul_assoc,R27.cayley_zpow_eq_exp]
  simp_rw [e]
  exact h

/-- The omitted direction is the diagonal orbit. Its angular sum vanishes
pointwise, including for the coincident cusps at level one. -/
theorem diagonal {g : ℝ → ℂ} (hg : FoldPairs.test g) (u w : ℝ) :
    HasSum (angularCoeff g u w) 0 := by
  have h := R26.hasSum_fourier_exp _ (smoothSeed hg u w)
    (fun _ h => Angle20.vanish _ h) (1/2) (by norm_num)
  rw [Angle20.vanish _ (by norm_num : (1/2:ℝ) ≤ |1/2|)] at h
  simp_rw [R27.exp_half_eq_neg_one_zpow] at h
  exact h

def weighted (g : ℝ → ℂ) (r s w : ℝ) : ℂ :=
  (∑' p : ℤ, angularCoeff g (Jacobian19.lower r w) w p * (cayley s)^p) *
    Complex.exp (-((((Jacobian19.lower r w + w)*s:ℝ):ℂ)*Complex.I)) / (w:ℂ)

theorem cancel {g : ℝ → ℂ} (hg : FoldPairs.test g) {r w : ℝ}
    (hr : 0 < r) (hw : 0 < w) (s : ℝ) :
    weighted g r s w =
      R17.N12.η ((1/2:ℝ) * Real.log (w / Jacobian19.lower r w)) / (w:ℂ) *
        Orbital19.lifted g r s := by
  rw [weighted,(expansion hg _ _ _).tsum_eq,packetSeed,Heights19.root hr hw]
  rw [mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  ring

theorem fibre {g : ℝ → ℂ} (hg : FoldPairs.test g) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (∫ w in Ioi (0:ℝ), weighted g r s w) = Orbital19.lifted g r s := by
  have e : (∫ w in Ioi (0:ℝ), weighted g r s w) =
      ∫ w in Ioi (0:ℝ), R17.N12.η ((1/2:ℝ) * Real.log (w / Jacobian19.lower r w))
        / (w:ℂ) * Orbital19.lifted g r s :=
    setIntegral_congr_fun measurableSet_Ioi (fun w hw => cancel hg hr hw s)
  rw [e, integral_mul_const,R25.mass r hr,one_mul]

def orbital (g : ℝ → ℂ) (x : ℝ) :=
  ∫ s : ℝ, (∫ w in Ioi (0:ℝ), weighted g (x / Real.sqrt (1+s^2)) s w) /
    (Real.sqrt (1+s^2):ℂ)

theorem inverse {g : ℝ → ℂ} (hg : FoldPairs.test g) {x : ℝ} (hx : 0 < x) :
    orbital g x = g x := by
  refine Eq.trans ?_ (Orbital19.right_inverse g hg.1 x)
  unfold orbital
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [fibre hg (show 0 < x / Real.sqrt (1+s^2) by positivity), Orbital19.inversion g hg.1]

/-- Actual mixed same-sign geometric sum for the two project charts. -/
theorem mixed {g : ℝ → ℂ} (hg : FoldPairs.test g)
    (q : ℕ) [NeZero q] {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    (∑' c : AdmC q, H10.geoWeight q false h n c *
        orbital g (Q06.A q h n / (c.val:ℝ))) =
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Kuz.signed false n) g := by
  refine Eq.trans ?_ (N06.side q true false h n g).symm
  change _ = Kuz.geo q false h n g
  rw [H10.geo_eq_tsum]
  refine tsum_congr fun c => ?_
  have u := c.property.1
  change _ = H10.geoWeight q false h n c * g (Sampling.node q h n c)
  rw [Q06.node_eq_div, inverse hg (div_pos (Q06.A_pos (NeZero.pos q) hh hn) (Nat.cast_pos.mpr u))]

#print axioms expansion
#print axioms diagonal
#print axioms inverse
#print axioms mixed
end Positive20
end R20
end GoldbachBelowTwo.Hydra051.Independent
