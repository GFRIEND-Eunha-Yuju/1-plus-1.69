import Transport7
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

variable {q : ℕ} [NeZero q] {a : ℝ} {f : ℍ → ℂ}

/-- Arbitrary normalized representatives are allowed. The square root of
the spectral parameter is then picked consistently in all the charts. -/
theorem column (p : FourierRow q a f) (ha : 0 < a) {τ : SL2R}
    (ht : IsScalingMatrix q τ) :
    ∃ r : ℤ → ℂ, B9.Fourier (spec a) r (fun z => f (τ • z)) := by
  let s : Review205.Seeds q := ⟨Review205.orbit q τ, τ, ht, rfl⟩
  obtain ⟨i,hi⟩ := (seed_bijective q).2 s
  have e : Review205.orbit q (chart i) = Review205.orbit q τ := congrArg Subtype.val hi
  obtain ⟨t,act⟩ := move (NeZero.pos q) p.inv e
  obtain ⟨κ,r,hκ,hr⟩ := p.expansion i
  have hx := MaaShift42.sym150_shift (B9.sym_of_fourier hκ hr) t
  refine ⟨fun m => eAdd ((m:ℝ)*t) * r m, B9.fourier_of_signed (spec_sq _) ?_⟩
  intro w
  rw [act w]
  exact (hx.sum ha w).congr_fun (B9.term_eq (spec_sq _) _ w)

/-- One array of coefficients covers all normalized charts simultaneously.
No Maass bound or trace formula is used. -/
theorem simultaneous {P : Book} (p : SeriesRows q P) (esc : Tendsto P.ev atTop atTop) :
    ∃ S : Bare q, S.F.ev = P.ev ∧ S.F.form = P.form ∧ S.t = spec ∘ P.ev ∧
      ∀ σ, IsScalingMatrix q σ → ∀ i,
        B9.Fourier (S.t i) (S.F.rhoW i σ) (fun w => S.F.form i (σ • w)) := by
  have cols (i : ℕ) (σ : SL2R) :
      ∃ r : ℤ → ℂ, IsScalingMatrix q σ →
        B9.Fourier (spec (P.ev i)) r (fun z => P.form i (σ • z)) := by
    by_cases c : IsScalingMatrix q σ
    · obtain ⟨r,hr⟩ := column (p.fourier i) (p.positive i) c
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun hc => False.elim (c hc)⟩
  choose r hr using cols
  let F : Maa := ⟨P.ev,P.form,r⟩
  let S : Bare q :=
    ⟨F,esc,⟨p.positive,p.fourier,p.gram,p.dense⟩,spec ∘ P.ev,
     fun i => spec_sq (P.ev i),fun i => hr i 1 (isScalingMatrix_one q),
     fun i => hr i _ (B7.scalingW (NeZero.pos q))⟩
  exact ⟨S,rfl,rfl,rfl,fun σ hs i => hr i σ hs⟩

/-- Only ε=m=L=1 and the identity chart of the large sieve are used.
The full second chart comes from transporting the first collection. -/
theorem bare_from_DI (s : Sources.DI) (q : ℕ) [NeZero q] :
    ∃ S : Bare q, ∀ σ, IsScalingMatrix q σ → ∀ i,
      B9.Fourier (S.t i) (S.F.rhoW i σ) (fun w => S.F.form i (σ • w)) := by
  obtain ⟨_,_,survey⟩ := s 1 one_pos
  obtain ⟨u,hu⟩ := B2.unit_exists (show (1:ℝ)/2 ≤ (1:ℕ)/2 by norm_num)
  obtain ⟨_,P,κ,ρ,I,rows,esc,_⟩ :=
    survey q (NeZero.pos q) 1 (Or.inl rfl) 1 1 le_rfl le_rfl u hu
  obtain ⟨S,_,_,_,done⟩ := simultaneous rows esc
  exact ⟨S,done⟩

#print axioms column
#print axioms simultaneous
#print axioms bare_from_DI
end R7
end GoldbachBelowTwo.Hydra051.Independent
