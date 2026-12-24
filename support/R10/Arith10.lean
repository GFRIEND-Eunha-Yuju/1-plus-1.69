import G05
import G06
import G07
import G08
import G09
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

set_option maxHeartbeats 480000
namespace Kuz
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ} (D : Original.Bases)
def signed (b : Bool) (n : ℕ) : ℤ := if b then -(n:ℤ) else (n:ℤ)
def geo (q : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  ∑' c : AdmC q, kloosterman h (signed b n * (invMod q c.val : ℤ)) c.val /
    ((c.val * Real.sqrt q : ℝ) : ℂ) *
    f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c.val * Real.sqrt q))
def rho (q : ℕ) [NeZero q] (σ : SL2R) (i : ℕ) (n : ℤ) : ℂ :=
  G09.coeff (fun z => (D q).form i (σ • z)) ((D q).ev i) n
theorem read (σ : SL2R) (hs : IsScalingMatrix q σ) (i : ℕ) {n : ℤ} (hn : n ≠ 0) :
    (D.atQ q).S.F.rhoW i σ n = rho D q σ i n := by
  have E : (D.atQ q).S.F.ev = (D q).ev ∧ (D.atQ q).S.F.form = (D q).form :=
    (at_level (D q).rows.catalogue.data).choose_spec
  rw [G09.rhoW_eq_coeff (D.atQ q) σ hs i hn,E.1,E.2]
  rfl
def maass (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (K : ℂ → ℂ) :=
  (Real.sqrt ((h : ℝ) * n) : ℂ) * ∑' i : ℕ,
      conj (rho D q 1 i h) * rho D q (fricke q (NeZero.pos q)) i (signed b n) /
       Complex.cosh (Real.pi * spec ((D q).ev i)) * K (spec ((D q).ev i))
def continuous (J : Incident q) (b : Bool) (h n : ℕ) (K : ℂ → ℂ) :=
  (1 / (4 * Real.pi) : ℂ) * ∑ j : J.ι, ∫ t : ℝ,
    conj (J.X t j (h : ℤ)) * J.Y t j (signed b n) *
      ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) * K t
def hol (q : ℕ) [NeZero q] (H : HolData) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  if b then 0 else
    ∑' k : Weights false, ∑ j : Fin (H.dim k.val),
      Complex.Gamma (k.val : ℂ) *
        conj (PowerSeries.coeff h
          (UpperHalfPlane.qExpansion 1 (slashH 1 k.val (H.form k.val j)))) *
        PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
          (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val j))) /
        (((4 * Real.pi : ℝ) : ℂ) ^ k.val *
          (((h : ℝ) * n) ^ (((k.val : ℝ) - 1) / 2) : ℝ)) *
        (4 * Complex.I ^ k.val *
          ∫ x in Ioi (0 : ℝ), besselJ ((k.val : ℂ) - 1) x * f x / (x : ℂ))


#check charts
#check G05.M_eq
#check G06.H_raw
#check G08.continuous_eq
#print axioms read
end Kuz
end R10
end GoldbachBelowTwo.Hydra051.Independent
