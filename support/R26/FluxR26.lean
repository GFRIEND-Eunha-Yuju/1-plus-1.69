import FrontR26
import FrontR25
import Front23
import Finish22
import Push21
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
namespace R26
open R25
open R24
open R23
open R22
open R21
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
namespace FluxR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26
def boundary (P : Scattering ι) (j l : ι) (M : ℕ) (t : ℝ) :=
  delta j l * FourierR26.osc M t + P.phi j l t * FourierR26.osc (-(M:ℝ)) t
def normal (P : Scattering ι) (j l : ι) (M : ℕ) (t : ℝ) :=
  ((t:ℂ) * Complex.I) * (delta j l * FourierR26.osc M t - P.phi j l t * FourierR26.osc (-(M:ℝ)) t)
def flux (P : Scattering ι) (j k : ι) (M : ℕ) (t s : ℝ) :=
  ∑ l, (boundary P j l M t * conj (normal P k l M s) -
    normal P j l M t * conj (boundary P k l M s))

theorem scalar (x y a b c d : ℂ) :
    (a+b)*((y*(-Complex.I))*(c-d)) - x*Complex.I*(a-b)*(c+d) =
      (-(x+y)*Complex.I)*(a*c) + ((x+y)*Complex.I)*(b*d) +
      ((y-x)*Complex.I)*(a*d) + ((x-y)*Complex.I)*(b*c) := by ring

theorem expand_flux (P : Scattering ι) (j k : ι) (M : ℕ) (t s : ℝ) :
    flux P j k M t s =
      (-((t:ℂ)+s)*Complex.I)*(delta j k * FourierR26.osc M (t-s)) +
      (((t:ℂ)+s)*Complex.I)*(corr P j k (t,s) * FourierR26.osc (-(M:ℝ)) (t-s)) +
      (((s:ℂ)-t)*Complex.I)*(conj (P.phi k j s) * FourierR26.osc M (t+s)) +
      (((t:ℂ)-s)*Complex.I)*(P.phi j k t * FourierR26.osc (-(M:ℝ)) (t+s)) := by
  have cd (a b : ι) : conj (delta a b) = delta a b := by simp [delta,apply_ite]
  have A (a b c d : ℂ) : (a*b)*(c*d) = (a*c)*(b*d) := by ring
  unfold flux boundary normal
  simp only [map_mul, map_sub, map_add, Complex.conj_ofReal, Complex.conj_I, cd, scalar]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [A (delta j _) (FourierR26.osc M t), A (P.phi j _ t) (FourierR26.osc (-(M:ℝ)) t),
    ← Finset.sum_mul, ← FourierR26.osc_sub, FourierR26.osc_neg M s, starRingEnd_self_apply,
    ← FourierR26.osc_add]
  have x : conj (FourierR26.osc M s) = FourierR26.osc (-(M:ℝ)) s := (FourierR26.osc_neg _ _).symm
  simp only [x, ← FourierR26.osc_add]
  have hm : FourierR26.osc (-(M:ℝ)) t * FourierR26.osc M s =
      FourierR26.osc (-(M:ℝ)) (t-s) := by
    rw [FourierR26.osc_sub, FourierR26.osc_neg _ s, starRingEnd_self_apply]
  simp [delta, corr, ite_mul, mul_ite, eq_comm, hm]

#print axioms scalar
#print axioms expand_flux
end FluxR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
