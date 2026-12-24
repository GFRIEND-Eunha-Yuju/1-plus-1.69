import Value18
import P14
import P17
import P18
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
namespace ClassicalTrace
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {w : Bool} {n : ℕ}

/-- The RHS of the trace at finite cutoffs, before it is identified with geometry. -/
def spect (A : Frame q w) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  disc A b h n f N + eis A b h n f N + holPart A b h n f N

/-- For both signs, shrinking the support does not remove the c=1 mass. -/
theorem geometry_one (q : ℕ) [NeZero q] (hn : 0 < n) :
    ∃ c : AdmC q, c.val = 1 ∧
    ∀ U ∈ 𝓝 (node q 1 n c), ∃ f : ℝ → ℂ,
      FoldPairs.test f ∧ White f ∧ UnitAt q 1 n c f ∧ tsupport f ⊆ U ∧
      (∀ᶠ y in 𝓝 (node q 1 n c), f y = 1) ∧
      ∀ b : Bool, Tendsto (geom q true b 1 n f) atTop (𝓝 (1 / (Real.sqrt q : ℂ))) := by
  obtain ⟨c,_,hc,_⟩ := P18.sample_one_exists (NeZero.pos q) hn
  refine ⟨c,hc,?_⟩
  intro U hU
  obtain ⟨f,hf,a,e,u,i,_⟩ := P17.exists_unitAt_plateau hn c hU
  refine ⟨f,hf,a,e,u,i,fun b => ?_⟩
  rw [← (P18.mixed_unit_one (NeZero.pos q) hn hf a e hc b).1]
  exact geom_limit q true b one_pos hn hf

theorem to_spectral {A : Frame q w} {b : Bool} {h n : ℕ} {f : ℝ → ℂ} {g : ℂ}
    (e : Identity A b h n f) (t : Tendsto (geom q w b h n f) atTop (𝓝 g)) :
    Tendsto (spect A b h n f) atTop (𝓝 g) := by
  obtain ⟨_,_,_,_,x,y,z,v,a⟩ := e
  rw [tendsto_nhds_unique t x,a]
  exact (y.add z).add v

theorem spectral_one (v : AtChart true) (q : ℕ) [NeZero q] (hn : 0 < n) :
    ∃ (A : Frame q true) (c : AdmC q), c.val = 1 ∧
    ∀ U ∈ 𝓝 (node q 1 n c), ∃ f : ℝ → ℂ,
      FoldPairs.test f ∧ White f ∧ UnitAt q 1 n c f ∧ tsupport f ⊆ U ∧
      (∀ᶠ y in 𝓝 (node q 1 n c), f y = 1) ∧
      ∀ b : Bool, Tendsto (spect A b 1 n f) atTop (𝓝 (1 / (Real.sqrt q : ℂ))) := by
  obtain ⟨A,hA⟩ := v q
  obtain ⟨c,hc,r⟩ := geometry_one q hn
  refine ⟨A,c,hc,?_⟩
  intro U hU
  obtain ⟨f,hf,a,e,u,i,t⟩ := r U hU
  exact ⟨f,hf,a,e,u,i,fun b => to_spectral (hA b 1 n one_pos hn f hf) (t b)⟩

theorem replaced (A : Frame q w) {X Y : ℝ → A.J.ι → ℤ → ℂ}
    (p : P14.Raw A.J X Y) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) :
    Identity { A with J := p.withRows } b h n f ↔ Identity A b h n f := by
  have eq : eis { A with J := p.withRows } b h n f = eis A b h n f := by
    funext N
    unfold eis
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [p.align] with t ht
    intro _
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hx,hy⟩ := ht j (Kuz.signed b n) (by cases b <;> simp [Kuz.signed,hn.ne'])
    have eh := (ht j h (Int.natCast_ne_zero.mpr hh.ne')).1
    cases w <;> simp only [P14.Raw.withRows,Bool.false_eq_true,↓reduceIte,eh,hx,hy]
  unfold Identity
  rw [eq]
  rfl

#print axioms geometry_one
#print axioms spectral_one
#print axioms replaced
end ClassicalTrace
end R18
end GoldbachBelowTwo.Hydra051.Independent
