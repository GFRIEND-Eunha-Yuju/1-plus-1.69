import H01
import Bump11
import N06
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
namespace R18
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
namespace P18

/-- At modulus one the only unit has residue zero, so its phase is 1. -/
theorem kloosterman_one (a k : ℤ) : kloosterman a k 1 = 1 := by
  rw [R11.H01.kloosterman_eq_sum_units,
    Finset.sum_eq_single_of_mem (1 : (ZMod 1)ˣ) (Finset.mem_univ _)]
  · have hz (z : ZMod 1) : z = ((0 : ℤ) : ZMod 1) := Subsingleton.elim _ _
    rw [hz (_ + _), GoldbachBelowTwo.Spectral.R1b.ePhase_intCast]
    simp
  · intro u _ hu
    exact (hu (Units.ext (Subsingleton.elim _ _))).elim

variable {q n : ℕ} {c : AdmC q} {f : ℝ → ℂ}

/-- The actual I,Wq side on a unit sample. The sign is + for false and − for true. -/
theorem mixed_unit (hq : 0 < q) (_hn : 0 < n) (_hf : FoldPairs.test f)
    (_hw : White f) (he : UnitAt q 1 n c f) (b : Bool) :
    kloostermanSide q 1 (fricke q hq) 1 (R10.Kuz.signed b n) f =
      kloosterman 1 (R10.Kuz.signed b n * (invMod q c.val : ℤ)) c.val /
        ((c.val * Real.sqrt q : ℝ) : ℂ) := by
  let : NeZero q := ⟨hq.ne'⟩
  exact (R17.N06.side q true b 1 n f).trans (R11.Sampling.unit_geo b he)

/-- The value and nonvanishing hold for either sign, including level one. -/
theorem mixed_unit_one (hq : 0 < q) (hn : 0 < n) (hf : FoldPairs.test f)
    (hw : White f) (he : UnitAt q 1 n c f) (hc : c.val = 1) (b : Bool) :
    kloostermanSide q 1 (fricke q hq) 1 (R10.Kuz.signed b n) f =
      1 / (Real.sqrt q : ℂ) ∧
    kloostermanSide q 1 (fricke q hq) 1 (R10.Kuz.signed b n) f ≠ 0 := by
  rw [mixed_unit hq hn hf hw he b, hc, kloosterman_one, Nat.cast_one, one_mul]
  have hs : 0 < Real.sqrt q := by positivity
  exact ⟨rfl, div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')⟩

/-- Retain the modulus witness in the bump construction of R11.Sampling.unit_exists. -/
theorem sample_one_exists (hq : 0 < q) (hn : 0 < n) :
    ∃ (c : AdmC q) (f : ℝ → ℂ), c.val = 1 ∧ FoldPairs.test f ∧ White f ∧
      UnitAt q 1 n c f := by
  let x := 4 * Real.pi * Real.sqrt ((1 : ℝ)*n) / Real.sqrt q
  have hx : 0 < x := by unfold x; positivity
  let β : ContDiffBump x := ⟨x/8,x/4,by positivity,by linarith⟩
  let g := fun y => (β y : ℂ)
  have sub : tsupport g ⊆ Metric.closedBall x (x/4) := by
    change tsupport g ⊆ Metric.closedBall x β.rOut
    rw [← β.tsupport_eq]
    apply closure_mono
    intro y
    simp [Function.mem_support,g]
  have tg : FoldPairs.test g := by
    refine ⟨real_smooth β.contDiff, (isCompact_closedBall x (x/4)).of_isClosed_subset (isClosed_tsupport g) sub,?_⟩
    intro y hy
    have t := sub hy
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at t
    exact show 0 < y by linarith
  let c : AdmC q := ⟨1,one_pos,Nat.coprime_one_left _⟩
  refine ⟨c,g,rfl,tg,fun y => ⟨β.nonneg,rfl⟩,?_⟩
  intro d
  have eq : node q 1 n d = x / d.val := by
    unfold node x
    rw [Nat.cast_one, div_div, mul_comm (Real.sqrt q)]
  change g (node q 1 n d) = _
  rw [eq]
  by_cases e : d = c
  · subst d
    have w : β x = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
    simp [g,c,w]
  · have hn1 : d.val ≠ 1 := fun h1 => e (Subtype.ext h1)
    have dp := d.property.1
    have l : 2 ≤ (d.val:ℝ) := by exact_mod_cast (show 2 ≤ d.val by omega)
    have y : x / d.val ≤ x / 2 := div_le_div_of_nonneg_left hx.le (by norm_num) l
    have k : β.rOut ≤ dist (x/d.val) x := by
      rw [Real.dist_eq,abs_of_nonpos (by linarith)]
      change x/4 ≤ _
      linarith
    simp only [g,β.zero_of_le_dist k,Complex.ofReal_zero,ite_eq_right e]

#print axioms kloosterman_one
#print axioms mixed_unit
#print axioms mixed_unit_one
#print axioms sample_one_exists
end P18
end R18
end GoldbachBelowTwo.Hydra051.Independent
