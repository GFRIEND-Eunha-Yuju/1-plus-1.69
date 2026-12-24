import Finish10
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

set_option maxHeartbeats 1200000
namespace Kuz.Fiber
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}
def rho (C : Spatial.CuspBasis q) (σ : SL2R) (i : ℕ) (n : ℤ) : ℂ :=
  G09.coeff (fun z => C.form i (σ • z)) (C.ev i) n
def maass (C : Spatial.CuspBasis q) (b : Bool) (h n : ℕ) (K : ℂ → ℂ) :=
  (Real.sqrt ((h : ℝ) * n) : ℂ) * ∑' i : ℕ,
      conj (rho C 1 i h) * rho C (fricke q (NeZero.pos q)) i (signed b n) /
       Complex.cosh (Real.pi * spec (C.ev i)) * K (spec (C.ev i))

variable (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
theorem canon (a : B2.AreaHol q H) :
    B7.Ordered H 1 (P39.slashCoeff H 1) ∧
    B7.Ordered H (fricke q (NeZero.pos q)) (P39.slashCoeff H (fricke q (NeZero.pos q))) := by
  apply B7.canonical_IW (q:=q)
  intro k
  refine ⟨(a k).1,(a k).2.1,?_⟩
  intro i j
  simpa only [UpperHalfPlane.petersson,zpow_natCast,mul_comm,eq_comm] using (a k).2.2 j i

def level (a : B2.AreaHol q H) : R7.Level q :=
  { C.rows.level with
    H := H, area := a, holI := (canon H a).1, holW := (canon H a).2,
    J := J, unit := Page.unit J }

theorem read (σ : SL2R) (hs : IsScalingMatrix q σ) (i : ℕ) {n : ℤ} (hn : n ≠ 0) :
    C.rows.level.S.F.rhoW i σ n = rho C σ i n := by
  have E : C.rows.level.S.F.ev = C.ev ∧ C.rows.level.S.F.form = C.form :=
    (at_level C.rows.catalogue.data).choose_spec
  rw [G09.rhoW_eq_coeff C.rows.level σ hs i hn,E.1,E.2]
  rfl

theorem maass_eq (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Paper.M C.rows.level.S b h n f = maass C b h n (kernel151 b f) := by
  have E : C.rows.level.S.F.ev = C.ev :=
    (at_level C.rows.catalogue.data).choose_spec.1
  have hx : (signed b n) ≠ 0 := by cases b <;> simp [signed,hn.ne']
  refine (G05.M_eq q _ b h n f hf).trans ?_
  unfold maass
  refine congrArg (fun x : ℂ => (Real.sqrt ((h : ℝ) * n) : ℂ) * x) ?_
  refine tsum_congr fun i => ?_
  have t : C.rows.level.S.t i = spec (C.ev i) := by
    exact (congrFun C.rows.level.branch i).trans (congrArg spec (congrFun E i))
  have f1 := read C 1 (charts (NeZero.pos q)).1 i (by exact_mod_cast hh.ne' : (h:ℤ) ≠ 0)
  have f2 := read C _ (B7.scalingW (NeZero.pos q)) i hx
  unfold signed at f2
  simp only [t,f1,f2,signed]

theorem raw (a : B2.AreaHol q H) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) :
    Paper.line (level C H J a) b h n f hf ↔
      geo q b h n f = maass C b h n (transform b f) +
        continuous J b h n (transform b f) + hol q H b h n f := by
  rw [normalized,Paper.line,G07.finiteSide_eq_t17 q b h n hf,
      G08.continuous_eq,G06.H_raw q (level C H J a)]
  have idx : Review101.idx b n = signed b n := by cases b <;> rfl
  have mm : Paper.M (level C H J a).S b h n f = _ := maass_eq C b hh hn hf
  rw [mm]
  simp only [geo,idx,continuous,hol,signed,level]
  rfl

#print axioms raw
end Kuz.Fiber
end R10
end GoldbachBelowTwo.Hydra051.Independent
