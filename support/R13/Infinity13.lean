import Formula13
import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

set_option maxHeartbeats 550000
namespace TwoCusps
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Kuz
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

theorem same_discrete (C : Spatial.CuspBasis q) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    discrete C false b h n f =
    ∑' i : ℕ, conj (C.rows.level.S.F.rhoW i 1 h) * C.rows.level.S.F.rhoW i 1 (Kuz.signed b n) *
      ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * C.rows.level.S.t i)) *
        kernel151 b f (C.rows.level.S.t i) := by
  have E : C.rows.level.S.F.ev = C.ev :=
    (at_level C.rows.catalogue.data).choose_spec.1
  have hx : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed,hn.ne']
  rw [discrete,Kuz.normalized,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have t : C.rows.level.S.t i = spec (C.ev i) :=
    (congrFun C.rows.level.branch i).trans (congrArg spec (congrFun E i))
  have a := Fiber.read C 1 (charts (NeZero.pos q)).1 i (by exact_mod_cast hh.ne' : (h:ℤ) ≠ 0)
  have d := Fiber.read C 1 (charts (NeZero.pos q)).1 i hx
  rw [t,a,d]
  simp only [chart,Bool.false_eq_true,↓reduceIte,div_eq_mul_inv]
  ring

theorem same (v : Theorem23) : R8.GivenH := by
  intro q hq _ h hh
  obtain ⟨C,H,J,a,t⟩ := v q false
  refine ⟨Fiber.level C H J a,J,?_⟩
  intro n hn f hf
  constructor
  · rw [negative,same_integral]
    have e := t true h n hh hn f hf
    rw [identity,same_discrete C true hh hn,show regular q H false true h n f = 0 by simp [regular],
      add_zero] at e
    exact e
  · rw [same_integral]
    have e := t false h n hh hn f hf
    rw [identity,same_discrete C false hh hn] at e
    exact e

theorem data (u : Audit235.Printed2 false ∧ Audit235.Printed2 true)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Theorem23) : T17Data ∧ F07Data := by
  have k := R10.Journal.kernels.mpr ⟨u.1,u.2,Bounds.j,I26.printed3_true⟩
  exact Existence.legacy (Strip.kernels_iff.mp k) s (mixed v) (same v)

#print axioms same_discrete
#print axioms same
#print axioms data
end TwoCusps
end R13
end GoldbachBelowTwo.Hydra051.Independent
