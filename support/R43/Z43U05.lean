import SelectedR42
import PhaseR42
import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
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
namespace R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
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
namespace Lemma05
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Identify the graph of inversion with the units, including modulus one. -/
private theorem units_sum (d : ℕ) [NeZero d] (g : ZMod d → ZMod d → ℂ) :
    (∑ x : ZMod d, ∑ y : ZMod d, if x * y = 1 then g x y else 0) =
      ∑ u : (ZMod d)ˣ, g u ↑u⁻¹ := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun u _ ↦ ((u : ZMod d), (↑u⁻¹ : ZMod d))) ?_ ?_ ?_ ?_
  · exact fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.val_inv⟩
  · exact fun _ _ _ _ h ↦ Units.ext (congrArg Prod.fst h)
  · intro p hp
    exact ⟨Units.mkOfMulEqOne p.1 p.2 (Finset.mem_filter.mp hp).2, Finset.mem_univ _, rfl⟩
  · exact fun _ _ ↦ rfl

/-- Negation permutes the units and conjugates the additive character. -/
theorem real_kloosterman (a b : ℤ) (d : ℕ) [NeZero d] :
    conj (kloosterman a b d) = kloosterman a b d := by
  rw [← R11.H03.sum_stdAddChar_eq_kloosterman, units_sum d
    (fun x y ↦ ZMod.stdAddChar ((a : ZMod d) * x + (b : ZMod d) * y)), map_sum]
  refine Fintype.sum_bijective (fun u : (ZMod d)ˣ ↦ -u)
    (Function.Involutive.bijective (fun u ↦ neg_neg u)) _ _ ?_
  intro u
  have hu : (↑((-u)⁻¹) : ZMod d) = -(↑(u⁻¹) : ZMod d) := rfl
  simp only [← AddChar.map_neg_eq_conj, hu, Units.val_neg, mul_neg, neg_add]

theorem real_weight {q : ℕ} [NeZero q] (b : Bool) (h n : ℕ) (c : AdmC q) :
    conj (R11.H10.geoWeight q b h n c) = R11.H10.geoWeight q b h n c := by
  let : NeZero c.val := ⟨c.property.1.ne'⟩
  rw [R11.H10.geoWeight, map_div₀, real_kloosterman, Complex.conj_ofReal]

theorem real_geo {q : ℕ} [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (hf : White f) :
    conj (Kuz.geo q b h n f) = Kuz.geo q b h n f := by
  have hreal (x : ℝ) : conj (f x) = f x :=
    Complex.conj_eq_iff_im.mpr (hf x).2
  rw [R11.H10.geo_eq_tsum, Complex.conj_tsum]
  refine tsum_congr fun c ↦ ?_
  rw [R11.H10.geoTerm, map_mul, real_weight, R11.H10.cutoff, hreal]

#print axioms real_kloosterman
#print axioms real_weight
#print axioms real_geo

end Lemma05
end R43
end GoldbachBelowTwo.Hydra051.Independent
