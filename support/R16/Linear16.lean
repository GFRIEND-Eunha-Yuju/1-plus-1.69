import M07
import M08
import M09
import M10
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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Samples
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R14.Fixed14

variable {q h n : ℕ} [NeZero q] {C : Spatial.CuspBasis q} {H : HolData}
  {J : Incident q} {b : Bool} {f g : ℝ → ℂ}

theorem add (s : R7.Published.Sieve) (a : B2.AreaHol q H) (hh : 0<h) (hn : 0<n)
    (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (u : TwoCusps.identity C H J false b h n f) (v : TwoCusps.identity C H J false b h n g) :
    TwoCusps.identity C H J false b h n (f+g) := by
  unfold TwoCusps.identity at *
  rw [M10.geo_add q b hf hg, M07.disc_add s C b hh hn hf hg,
      M08.cont_add J b hf hg, M09.reg_add s a b hh hn hf hg, u, v]
  ring

theorem scale (s : R7.Published.Sieve) (a : B2.AreaHol q H) (hh : 0<h) (hn : 0<n)
    (z : ℂ) (hf : FoldPairs.test f) (u : TwoCusps.identity C H J false b h n f) :
    TwoCusps.identity C H J false b h n (z • f) := by
  unfold TwoCusps.identity at *
  rw [M10.geo_smul q b z hf, M07.disc_smul s C b hh hn z hf, M08.cont_smul J b z hf,
    M09.reg_smul s a b hh hn z hf, u]
  ring

def pt (q h n : ℕ) (d : E11.Moduli q) : ℝ :=
  4 * Real.pi * Real.sqrt ((h : ℝ)*n) / d.val

def Single (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (b : Bool) (h n : ℕ) : Prop :=
  ∀ (c : E11.Moduli q) (f : ℝ → ℂ), FoldPairs.test f → White f →
    (∀ d, f (pt q h n d) = if d = c then 1 else 0) →
      kloosterman h (Kuz.signed b n) c.val / (c.val : ℂ) = Rows14.rhs C H J b f h n

theorem atoms :
    Single C H J b h n ↔
    ∀ (c : E11.Moduli q) (f : ℝ → ℂ), FoldPairs.test f → White f →
      (∀ d, f (pt q h n d) = if d = c then 1 else 0) → TwoCusps.identity C H J false b h n f := by
  unfold Single
  refine forall_congr' fun c => forall_congr' fun f => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hc => ?_
  unfold TwoCusps.identity
  rw [M10.geo_unit q b c hc]
  rfl
#print axioms add
#print axioms scale
#print axioms atoms
end Samples

end R16
end GoldbachBelowTwo.Hydra051.Independent
