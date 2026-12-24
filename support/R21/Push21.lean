import Height21
import Finish21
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
namespace Push21
open Review208
variable {q : ℕ} [NeZero q] {b : Bool}

def height (i : Cosets (Period21.valid (q := q) b)) (z : ℍ) := (Cosets21.point i z).im

theorem height_meas (i : Cosets (Period21.valid (q := q) b)) :
    Measurable (height i) :=
  (UpperHalfPlane.continuous_im.comp (show Continuous (Cosets21.point i) from
    continuous_const_smul _)).measurable

def heightVolume : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y => ENNReal.ofReal ((y^2)⁻¹))

def HeightLaw (q : ℕ) [NeZero q] (b : Bool) : Prop :=
  Measure.sum (fun i : Cosets (Period21.valid (q := q) b) =>
    (areaAt q).map (height i)) = heightVolume

theorem tiles (p : HeightLaw q b) : Height21.Tiles q b := by
  intro f mf
  have m : Measurable (fun y => ENNReal.ofReal (f y)) := mf.ennreal_ofReal
  have m' : Measurable (fun y : ℝ => ENNReal.ofReal ((y^2)⁻¹)) := by fun_prop
  have h := congrArg (fun μ : Measure ℝ => ∫⁻ y, ENNReal.ofReal (f y) ∂μ) p
  dsimp only [heightVolume] at h
  rw [lintegral_sum_measure,lintegral_withDensity_eq_lintegral_mul _ m' m] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply tsum_congr
    intro i
    exact (lintegral_map m (height_meas i)).symm
  · apply lintegral_congr
    intro y
    simp only [Pi.mul_apply,div_eq_mul_inv,ENNReal.ofReal_mul' (inv_nonneg.mpr (sq_nonneg y)),
      mul_comm]

def Geometry : Prop := ∀ (q : ℕ) [NeZero q], (∀ b, HeightLaw q b) ∧
  ∀ n : ℕ, 0 < n → DI21.Orbits q n

theorem geometry (u : Geometry) : Surface21.Geometry := by
  intro q _ n hn
  obtain ⟨p,t⟩ := u q
  exact ⟨Height21.unfold_tiles one_pos (tiles (p false)),
    Height21.unfold_tiles hn (tiles (p true)),t n hn⟩

theorem minus (d : DI21.Spectral) (u : Geometry) : Frames21.Row true :=
  DI21.minus d (Surface21.geometry (geometry u))

theorem mixed (s : Mixed18.SieveInfty) (d : DI21.Spectral) (u : Geometry) (p : Frames21.Plus) :
    Concrete23 :=
  Finish21.trace s (Finish21.from_seeds d (geometry u) p)

#print axioms tiles
#print axioms geometry
#print axioms minus
#print axioms mixed
theorem target
    (s : Mixed18.SieveInfty) (d : DI21.Spectral) (u : Geometry) (p : Frames21.Plus)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  Finish21.target_from_seeds s d (geometry u) p r m h g k

theorem target_exact
    (s : Mixed18.SieveInfty) (d : DI21.Spectral) (u : Geometry) (p : Frames21.Plus)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) :=
  Finish21.exact_from_seeds s d (geometry u) p r m h g k
#print axioms target
#print axioms target_exact

end Push21
end R21
end GoldbachBelowTwo.Hydra051.Independent
