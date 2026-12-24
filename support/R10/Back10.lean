import Free10
import Scope10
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

namespace Kuz.Fiber
set_option maxHeartbeats 1800000
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

/-- Recover the page equality in any frame, with no gap or GRH input. -/
theorem back (u : Topa24) (s : Sieve) (p : Concrete23) (A : R7.Level q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Paper.line A b h n f hf := by
  obtain ⟨F,K,base,c,d,ei,ew,pe,hsp,r⟩ := p q
  let E : Article4.Pair q := ⟨F,K,base,ei,ew,pe⟩
  obtain ⟨x,y,hm,_,hk,hid⟩ := r b h n hh hn f hf
  have ag (i : IndexB q) : sourceTerm b h n f c d i =ᵐ[volume]
      sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i := by
    filter_upwards [hsp] with t ht
    obtain ⟨hl,hr⟩ := ht i
    have left := fourier_infinityW hl (Int.natCast_ne_zero.mpr hh.ne')
    simp only [regular_fricke] at hr
    have right := fourier_infinityW hr (idx_ne b hn)
    rw [sourceTerm,sourceTerm,left,right]
    rfl
  have ev : SeriesBridge.full b h n f c d =
      SeriesBridge.full b h n f (infinityW q) (frickeRows (infinityW q)) := by
    unfold SeriesBridge.full
    exact congrArg (fun w : ℂ => (1/(4*Real.pi):ℂ)*w)
      (Finset.sum_congr rfl (fun i _ => integral_congr_ae (ag i)))
  let t := selected (classical_large (unpack s))
  obtain ⟨am,ak⟩ := Paper.limits u s A b hh hn hf
  have i := F06.waves u A.J b hh hn hf
  rw [Paper.line,← Geometry17.finite_side q b h n hf,hid,ev,
      tendsto_nhds_unique am (R8.NoGap.mt u t A.S A.area E b hh hn hf),
      tendsto_nhds_unique ak (R7.D19.ht t A.S A.area E b hh hn hf),
      Page.swap A.J b h n f i,A.J.axis_eq b hh hn f,F06.axis (q:=q) u b hh hn hf]
  simp only [E,hm.tsum_eq]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
    rw [hk.tsum_eq]
  · simp only [↓reduceIte] at hk ⊢
    rw [hk]

theorem reverse (u : Topa24) (s : Sieve) (p : Concrete23) : Page.One := by
  apply Paper.to_one u s
  intro q hq b h n hh hn X hx f hf hd hr
  exact back u s p _ b hh hn hf

theorem iff_page (u : Topa24) (s : Sieve) : Concrete23 ↔ Page.One :=
  ⟨reverse u s,fun v => F06.concrete u v s⟩

theorem iff_scalar (D : Original.Bases) (u : Topa24) (s : Original.diBound D) :
    Concrete23 ↔ Restricted D := by
  let w := Spatial.restore (Original.sieve D s)
  refine ⟨?_,Kuz.concrete D u s⟩
  intro p
  apply (Kuz.restricted_iff D).mpr
  intro q hq b h n hh hn X hx f hf hd hr
  exact back u w p _ b hh hn hf

theorem iff_test (D : Original.Bases) (u : Topa24) (s : Original.diBound D) :
    Concrete23 ↔ OneTest :=
  (iff_scalar D u s).trans (fixed_iff D u (Spatial.restore (Original.sieve D s)))

#print axioms back
#print axioms reverse
#print axioms iff_page
#print axioms iff_scalar
#print axioms iff_test
end Kuz.Fiber
end R10
end GoldbachBelowTwo.Hydra051.Independent
