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
namespace R19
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

namespace Q10

open R18.ClassicalTrace
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

/-- The mixed spectral side in the normalization of Printed.Equation.
This is an equality of values, independent of any convergence estimates. -/
theorem side_mixed_raw (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (a : B2.AreaHol q H) (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    Moves.side C H J b f h n =
      Printed.row C true b h n f +
      (∑ j : J.ι, (1/(4*Real.pi):ℂ) * ∫ t : ℝ,
        conj (J.X t j (h:ℤ)) * J.Y t j (Kuz.signed b n) *
          ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) *
            Kuz.transform b f t) +
      ∑' j : ℕ, N20.weightTerm q H true b h n f (2*j+2) := by
  rw [Printed.row_eq, ← Finset.mul_sum, ← N20.regular_eq_tsum,
      TwoCusps.at_W C H J a b hh hn]
  rfl

/-- The same equality with the integrand used by ClassicalTrace.eis_limit. -/
theorem side_mixed (_s : R7.Published.Sieve)
    (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (a : B2.AreaHol q H) (b : Bool) (hh : 0 < h) (hn : 0 < n) (_hf : FoldPairs.test f) :
    Moves.side C H J b f h n =
      Printed.row C true b h n f +
      (∑ j : J.ι, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, P03.term J true b h n f j t) +
      ∑' j : ℕ, N20.weightTerm q H true b h n f (2*j+2) :=
  side_mixed_raw C H J a b hh hn f

/-- The three spectral cutoffs converge jointly for every mixed frame. -/
theorem spec_mixed (s : R17.Anchor.DI) (z : Spatial.SpectralBases)
    (A : Frame q true) (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (spect A b h n f) atTop (𝓝 (Moves.side A.C A.H A.J b f h n)) := by
  obtain ⟨D⟩ := Original.bases_iff.mpr z
  have sv := Rotate.sieve D ((Rotate.theorem2 D).mp (s D))
  rw [side_mixed sv A.C A.H A.J A.area b hh hn hf]
  exact ((disc_limit D s A b hh hn hf).add (eis_limit A b h n hf)).add
    (hol_limit z s A b hh hn hf)

/-- Transport the limit to the specified data without choosing a new frame. -/
theorem spec_mixed_of_eq (s : R17.Anchor.DI) (z : Spatial.SpectralBases)
    {C : Spatial.CuspBasis q} {H : HolData} {J : Incident q}
    (A : Frame q true) (hc : A.C = C) (ha : A.H = H) (hj : A.J = J)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (spect A b h n f) atTop (𝓝 (Moves.side C H J b f h n)) := by
  rw [← hc, ← ha, ← hj]
  exact spec_mixed s z A b hh hn hf

#print axioms side_mixed_raw
#print axioms side_mixed
#print axioms spec_mixed
#print axioms spec_mixed_of_eq

end Q10
end R19
end GoldbachBelowTwo.Hydra051.Independent
