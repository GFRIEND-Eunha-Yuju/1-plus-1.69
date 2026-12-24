import ActualCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

open Projective59 SeriesBridge

variable {q : ℕ} [NeZero q]

/-- The translated cusp differs by a single phase for each individual incident
source. Compare the signed coefficients at the same parameter before integrating. -/
theorem source_phase_ae19 {E : IndexB q → Review208.Series} {c d : Unscaled q}
    (he : IncomingSeries E) (hs : IncomingExpansions E c d)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (i : IndexB q) :
    (fun t ↦ FoldPairs.entry q b h n (seedEquiv q i) t * Scalar208.kernel b f t)
      =ᵐ[volume] (fun t ↦ Fricke64.phase q b n * sourceTerm b h n f c d i t) := by
  filter_upwards [hs, Measure.ae_ne (volume : Measure ℝ) 0] with t ht ht0
  obtain ⟨ha,hi,hw⟩ := ht i
  have a := read_incoming (source_germ he i) ht0 ha (σ := 1) (ρ := c t i)
    (by simpa only [one_smul] using hi) (Int.natCast_ne_zero.mpr hh.ne')
  have z := read_incoming (source_germ he i) ht0 ha hw (Z216.Fold.Print.T17.idx_ne b hn)
  rw [PairRead60.entry b i hh hn ht0, PairRead60.mixed, Fricke64.sshift i b hn ht0,
    mul_left_comm, mul_assoc, PairRead60.slot, PairRead60.slot, a, z,
    T17Bridge74.factor, Fricke64.phase, sourceTerm]

/-- The two signs and each incident cusp in the continuous part of Theorem 2.3.
No trace equality or assumption on the convergence of its summands is needed. -/
theorem incoming_integrable19
    (a : LockTrace60.expectedT) (g : Audit217.StandardGRH)
    {E : IndexB q → Review208.Series} {c d : Unscaled q}
    (he : IncomingSeries E) (hs : IncomingExpansions E c d)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∀ i, Integrable (sourceTerm b h n f c d i) := by
  have col := Column51.integrable_columns (Transfer37.page_of_whole a)
    (Axis53.recover (Cut59.raw60 (Bridge75.standard g)))
    (NeZero.pos q) hh hn b hf.1 hf.2.1 hf.2.2
  intro i
  have nz : Fricke64.phase q b n ≠ 0 := Complex.exp_ne_zero _
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr nz) _).mp
  exact (col (seedEquiv q i)).congr (source_phase_ae19 he hs b hh hn f i)

/-- Concrete23 at the prescribed cosets, with only their spatial expansions. -/
theorem spatial_integrable19
    (a : LockTrace60.expectedT) (g : Audit217.StandardGRH)
    {c d : Unscaled q} (hs : SpatialRows c d)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∀ i, Integrable (sourceTerm b h n f c d i) := by
  obtain ⟨E,he,hx⟩ := (spatial_iff c d).mpr hs
  exact incoming_integrable19 a g he hx b hh hn hf

#print axioms source_phase_ae19
#print axioms incoming_integrable19
#print axioms spatial_integrable19
end GoldbachBelowTwo.Hydra051.Independent
