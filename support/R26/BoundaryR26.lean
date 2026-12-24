import FluxR26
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
namespace BoundaryR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 FluxR26
theorem divide (t s a b c d : ℂ) (hd : t-s ≠ 0) (hp : t+s ≠ 0) :
    (t^2-s^2) * ((a-b)/((t-s)*Complex.I)+(c-d)/((t+s)*Complex.I)) =
      (-(t+s)*Complex.I)*a + ((t+s)*Complex.I)*b +
      ((s-t)*Complex.I)*c + ((t-s)*Complex.I)*d := by
  have half (x y z : ℂ) (hx : x ≠ 0) : (x*y)*(z/(x*Complex.I)) = -y*Complex.I*z := by
    rw [← mul_div_assoc, div_eq_iff (mul_ne_zero hx Complex.I_ne_zero)]
    calc
      _ = -(y*z*x)*Complex.I^2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  rw [sq_sub_sq, mul_add, half _ _ (c-d) hp, mul_comm (t+s) (t-s), half _ _ (a-b) hd]
  ring
theorem solve (P : Scattering ι) (j k : ι) (M : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hne : t ≠ s) (x : ℂ)
    (h : ((t:ℂ)^2 - (s:ℂ)^2) * x = flux P j k M t s) :
    x = ms P j k M (t,s) := by
  have hd : (t:ℂ) - (s:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hp : (t:ℂ) + (s:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact_mod_cast (add_pos ht hs).ne'
  apply mul_left_cancel₀ (show (t:ℂ)^2 - (s:ℂ)^2 ≠ 0 from by
    rw [sq_sub_sq]; exact mul_ne_zero hp hd)
  rw [h, expand_flux]
  simp only [ms, Complex.ofReal_add, Complex.ofReal_sub]
  exact (divide _ _ _ _ _ _ hd hp).symm
#print axioms divide
#print axioms solve
end BoundaryR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
