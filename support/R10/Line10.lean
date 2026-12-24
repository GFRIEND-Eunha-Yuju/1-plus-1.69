import Arith10
import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Kuz
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ} (D : Original.Bases)
set_option maxHeartbeats 420000
theorem maass_eq (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Paper.M (D.atQ q).S b h n f = maass D q b h n (kernel151 b f) := by
  have E : (D.atQ q).S.F.ev = (D q).ev :=
    (at_level (D q).rows.catalogue.data).choose_spec.1
  have hx : (signed b n) ≠ 0 := by cases b <;> simp [signed,hn.ne']
  refine (G05.M_eq q _ b h n f hf).trans ?_
  unfold maass
  refine congrArg (fun x : ℂ => (Real.sqrt ((h : ℝ) * n) : ℂ) * x) ?_
  refine tsum_congr fun i => ?_
  have t : (D.atQ q).S.t i = spec ((D q).ev i) := by
    exact (congrFun (D.atQ q).branch i).trans (congrArg spec (congrFun E i))
  have f1 := read D 1 (charts (NeZero.pos q)).1 i (by exact_mod_cast hh.ne' : (h:ℤ) ≠ 0)
  have f2 := read D _ (B7.scalingW (NeZero.pos q)) i hx
  unfold signed at f2
  simp only [t,f1,f2,signed]
theorem line_iff (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Paper.line (D.atQ q) b h n f hf ↔
    geo q b h n f = maass D q b h n (kernel151 b f) +
      continuous (D.atQ q).J b h n (kernel151 b f) + hol q (D.atQ q).H b h n f := by
  rw [Paper.line,G07.finiteSide_eq_t17 q b h n hf,maass_eq D b hh hn hf,
      G08.continuous_eq,G06.H_raw q (D.atQ q)]
  have idx : Review101.idx b n = signed b n := by cases b <;> rfl
  simp only [geo,idx,continuous,hol,signed]
#print axioms maass_eq
#print axioms line_iff
end Kuz
end R10
end GoldbachBelowTwo.Hydra051.Independent
