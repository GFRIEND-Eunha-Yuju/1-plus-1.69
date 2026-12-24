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
namespace Lemma04
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The unique residue at modulus one contributes one for both signs. -/
theorem unit_weight {q : ℕ} [NeZero q] (b : Bool) (h n : ℕ) :
    R11.H10.geoWeight q b h n ⟨1, one_pos, Nat.coprime_one_left _⟩ =
      1 / (Real.sqrt q : ℂ) := by
  simp only [R11.H10.geoWeight, R18.P18.kloosterman_one, Nat.cast_one, one_mul]

theorem unit_weight_ne_zero {q : ℕ} [NeZero q] (b : Bool) (h n : ℕ) :
    R11.H10.geoWeight q b h n ⟨1, one_pos, Nat.coprime_one_left _⟩ ≠ 0 := by
  rw [unit_weight]
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))
  exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')

/-- Negating both residues preserves their product and conjugates the phase. -/
theorem kloosterman_conj {c : ℕ} [NeZero c] (a k : ℤ) :
    conj (kloosterman a k c) = kloosterman a k c := by
  have hchar (z : ZMod c) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  rw [← R11.H03.sum_stdAddChar_eq_kloosterman, map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x ↦ ?_
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun y ↦ ?_
  simp only [Equiv.neg_apply, neg_mul_neg]
  split
  · rw [hchar]
    congr 1
    ring
  · exact map_zero _

/-- The normalizing denominator is real for every admissible modulus. -/
theorem geoWeight_conj {q : ℕ} (b : Bool) (h n : ℕ) (c : AdmC q) :
    conj (R11.H10.geoWeight q b h n c) = R11.H10.geoWeight q b h n c := by
  let : NeZero c.val := ⟨c.property.1.ne'⟩
  rw [R11.H10.geoWeight, map_div₀, kloosterman_conj, Complex.conj_ofReal]

theorem geoWeight_im {q : ℕ} (b : Bool) (h n : ℕ) (c : AdmC q) :
    (R11.H10.geoWeight q b h n c).im = 0 :=
  RCLike.conj_eq_iff_im.mp (geoWeight_conj b h n c)

theorem unit_weight_real {q : ℕ} (b : Bool) (h n : ℕ) :
    (R11.H10.geoWeight q b h n ⟨1, one_pos, Nat.coprime_one_left _⟩).im = 0 :=
  geoWeight_im b h n _

theorem two_weight_real {q : ℕ} (b : Bool) (h n : ℕ) (hc : Nat.Coprime 2 q) :
    (R11.H10.geoWeight q b h n ⟨2, by decide, hc⟩).im = 0 :=
  geoWeight_im b h n _

#print axioms unit_weight
#print axioms unit_weight_ne_zero
#print axioms kloosterman_conj
#print axioms geoWeight_conj
#print axioms geoWeight_im
#print axioms unit_weight_real
#print axioms two_weight_real

end Lemma04
end R43
end GoldbachBelowTwo.Hydra051.Independent
