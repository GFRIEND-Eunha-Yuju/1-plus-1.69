import ArticleEnd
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

variable {q : ℕ} [NeZero q]


open scoped Matrix
open Article4
namespace Article5
variable {h n : ℕ} {f : ℝ → ℂ}

/-- No use of a trace identity to produce the incoming waves. -/
def mixWaves (q : ℕ) [NeZero q] (U : ℝ → Matrix (IndexB q) (IndexB q) ℂ)
    (hU : ∀ᵐ t : ℝ, (U t)ᴴ * U t = 1) : Waves q where
  U := U
  hu := hU
  X := fun t a k => ∑ i, U t a i * infinityW q t i k
  Y := fun t a k => ∑ i, U t a i * frickeRows (infinityW q) t i k
  hw := fun a => (B8.combined_expansions (spatial_constructed q) U).mono (fun _ ht => ht a)

def actualWaves (q : ℕ) [NeZero q] : Waves q :=
  mixWaves q (fun _ => 1) (by simp)

theorem fourier {F : Maa} {σ : SL2R} (e : Expansion F σ)
    (pos : ∀ i, 0 < F.ev i) (i : ℕ) :
    B9.Fourier (spec (F.ev i)) (F.rhoW i σ) (fun w => F.form i (σ • w)) := by
  apply B9.fourier_of_signed (spec_sq _)
  intro w
  exact ((e i).sum (pos i) w).congr_fun (B9.term_eq (spec_sq _) _ w)

def actualSpectra (D : Pair q) : Spectra q where
  F := D.F
  K := D.K
  spectrum := ((B12.basis_iff_area (NeZero.pos q)).mp D.base).1
  positive := D.base.pos
  cusp := D.base.cusp
  gram := ((B12.basis_iff_area (NeZero.pos q)).mp D.base).2.2.2.1
  complete := ((B12.basis_iff_area (NeZero.pos q)).mp D.base).2.2.2.2
  pe := D.hol
  t := fun i => spec (D.F.ev i)
  eig := fun i => spec_sq _
  left := fourier D.ei D.base.pos
  right := fourier D.ew D.base.pos
  A := P39.slashCoeff D.K 1
  B := P39.slashCoeff D.K (fricke q (NeZero.pos q))
  holI := (B7.canonical_IW D.hol).1
  holW := (B7.canonical_IW D.hol).2

theorem systems (q : ℕ) [NeZero q] (h n : ℕ) (hf : FoldPairs.test f) :
    ∃ (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ),
    ∀ γ ∈ Geometry17.moduli q h n hf,
      B10.DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ) := by
  refine ⟨fun γ => B10.liftSet q γ 0 0,fun γ => B10.liftA q γ 0 0 0,?_⟩
  intro γ hγ
  have hpos := ((Geometry17.mem_moduli (q:=q) (h:=h) (n:=n) hf γ).mp hγ).1
  exact B10.lifts_system (B10.shiftsW q) hpos 0 0

/-- The extra existential witnesses in At151 cost no information in either
direction. Any permitted choices have the same value. -/
theorem at_iff (u : Topa24) (s : P39.Selected39) (grh : Audit217.StandardGRH)
    (ks : Exceptional17) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) :
    At151 q b h n hf ↔ Geometry17.finiteSide q b h n hf = mainValue (pick s q) b h n f := by
  refine ⟨read_at u s grh ks b hh hn hf,fun e => ?_⟩
  obtain ⟨Ds,As,valid⟩ := systems q h n hf
  let S := actualSpectra (pick s q)
  let W := actualWaves q
  refine ⟨S,W,Ds,As,valid,?_⟩
  rw [B10.rawW b h n hf valid,S.maass_eq b h n hf,
    W.axis_eq u grh b hh hn hf,S.hol_eq b hh hn f]
  exact e

theorem trace_iff (u : Topa24) (s : P39.Selected39) (grh : Audit217.StandardGRH)
    (ks : Exceptional17) : Trace151 ↔ Concrete23 := by
  refine ⟨fun p => concrete u p s grh ks,?_⟩
  intro c q hq b h n hh hn X _ f hf _ _
  exact (at_iff u s grh ks b hh hn hf).mpr
    ((scalar_iff_concrete u s grh ks).mpr c q b h n hh hn f hf)

#print axioms actualWaves
#print axioms actualSpectra
#print axioms systems
#print axioms at_iff
#print axioms trace_iff
end Article5
end GoldbachBelowTwo.Hydra051.Independent
