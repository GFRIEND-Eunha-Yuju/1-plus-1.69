import Green6
import Chart6
import C18DI
import C20Petersson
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
namespace R6

open Article4 Article5 FullTest
variable {q : ℕ}

/-- Ordinary paired Fourier expansions at finitely many normalized cusps.
No decay estimate or project interval integral is required as input. -/
structure SeriesRows (q : ℕ) (P : Book) : Prop where
  positive : ∀ i, 0 < P.ev i
  fourier : ∀ i, FourierRow q (P.ev i) (P.form i)
  gram : ∀ i j, (∫ z, P.form i z * conj (P.form j z) ∂areaAt q) = if i = j then 1 else 0
  dense : ∀ (hq : 0 < q) (a : ℝ), 0 < a → ∀ u, ∀ hu : IsMaassCuspForm q (spec a) u,
    (B12.square_integrable hq hu).toLp u ∈
      (Submodule.span ℂ (Set.range (fun i =>
        (B12.square_integrable hq ((fourier i).maass hq (positive i))).toLp
          (P.form i)))).topologicalClosure

theorem SeriesRows.rows {P : Book} (h : SeriesRows q P) (hq : 0 < q) : Rows q P :=
  ⟨h.positive,fun i => (h.fourier i).classical hq (h.positive i),h.gram,h.dense⟩

/-- Bare two-chart Maass data. The auxiliary Book components containing
the holomorphic coordinates play no role in SeriesRows. -/
structure Bare (q : ℕ) [NeZero q] where
  F : Maa
  spectrum : Tendsto F.ev atTop atTop
  rows : SeriesRows q ⟨F.ev,F.form,F.rhoW,fun _ => 0,fun _ _ _ _ => 0⟩
  t : ℕ → ℂ
  eig : ∀ i, 1/4 + t i ^ 2 = (F.ev i : ℂ)
  left : ∀ i, B9.Fourier (t i) (F.rhoW i 1) (fun w => F.form i ((1:SL2R) • w))
  right : ∀ i, B9.Fourier (t i) (F.rhoW i (fricke q (NeZero.pos q)))
    (fun w => F.form i (fricke q (NeZero.pos q) • w))

section
variable [NeZero q]

theorem Bare.forHol (S : Bare q) (H : HolData) : Rows q (table S.F H) :=
  ⟨S.rows.positive,fun i => (S.rows.fourier i).classical (NeZero.pos q)
    (S.rows.positive i),S.rows.gram,S.rows.dense⟩

/-- The holomorphic basis plus both q series are available simultaneously. -/
theorem holomorphic : ∃ H : HolData, B2.AreaHol q H ∧
    B7.Ordered H 1 (P39.slashCoeff H 1) ∧
    B7.Ordered H (fricke q (NeZero.pos q)) (P39.slashCoeff H (fricke q (NeZero.pos q))) := by
  obtain ⟨H,h⟩ := C20.exists_petersson (NeZero.pos q)
  refine ⟨H,?_,B7.canonical_IW h⟩
  intro k
  refine ⟨(h k).1,(h k).2,?_⟩
  intro i j
  simpa only [UpperHalfPlane.petersson,zpow_natCast,mul_comm,eq_comm] using (h k).3 j i

def Bare.extend (S : Bare q) (H : HolData) (h : B2.AreaHol q H)
    (A B : B7.Columns H) (hi : B7.Ordered H 1 A) (hw : B7.Ordered H (fricke q (NeZero.pos q)) B) :
    Family23 q :=
  ⟨S.F,H,S.spectrum,S.forHol H,h,S.t,S.eig,S.left,S.right,A,B,hi,hw⟩

theorem bare_witnesses (S : Bare q) :
    ∃ (D : Family23 q) (_J : Incident q), D.F = S.F ∧ D.t = S.t ∧
      ∀ (h n : ℕ) (f : ℝ → ℂ) (hf : FoldPairs.test f),
      ∃ (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ),
        ∀ γ ∈ Geometry17.moduli q h n hf,
          B10.DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ) := by
  obtain ⟨H,h,hi,hw⟩ := holomorphic (q:=q)
  obtain ⟨J⟩ := hasIncident q
  exact ⟨S.extend H h _ _ hi hw,J,rfl,rfl,fun h n _ hf => systems q h n hf⟩
end

#print axioms bare_witnesses
#print axioms holomorphic
end R6
end GoldbachBelowTwo.Hydra051.Independent
