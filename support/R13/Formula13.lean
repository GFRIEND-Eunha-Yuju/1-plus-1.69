import Exist13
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

set_option maxHeartbeats 450000
namespace TwoCusps
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Kuz
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

def chart (q : ℕ) [NeZero q] (w : Bool) : SL2R :=
  if w then fricke q (NeZero.pos q) else 1

def geometric (q : ℕ) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  if w then Kuz.geo q b h n f else
    ∑' a : E11.Moduli q, kloosterman h (Kuz.signed b n) a.val / (a.val : ℂ) *
        f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / a.val)

def discrete (C : Spatial.CuspBasis q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  (Real.sqrt ((h : ℝ) * n) : ℂ) * ∑' i : ℕ,
    conj (Fiber.rho C 1 i h) * Fiber.rho C (chart q w) i (Kuz.signed b n) /
     Complex.cosh (Real.pi * spec (C.ev i)) * Kuz.transform b f (spec (C.ev i))

def integral (J : Incident q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  (1 / (4 * Real.pi) : ℂ) * ∑ j : J.ι, ∫ t : ℝ,
    conj (J.X t j (h : ℤ)) * (if w then J.Y else J.X) t j (Kuz.signed b n) *
    ((Real.sqrt ((h : ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) * Kuz.transform b f t

def regular (q : ℕ) [NeZero q] (H : HolData) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  if b then 0 else ∑' k : Weights false, ∑ i : Fin (H.dim k.val),
    B7.term151 k.val h n f (psiQ k.val (H.form k.val i) 1 h)
      (psiQ k.val (H.form k.val i) (chart q w) n)

def identity (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  geometric q w b h n f =
    discrete C w b h n f + integral J w b h n f + regular q H w b h n f

/-- Theorem 2.3 with the first cusp at infinity, the second scaled by I or Wq.
No compatibility between different levels or between the two charts is needed. -/
def Theorem23 : Prop :=
  ∀ (q : ℕ) [NeZero q] (w : Bool),
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
    ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, FoldPairs.test f → identity C H J w b h n f

theorem at_W (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (a : B2.AreaHol q H) (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    regular q H true b h n f = Kuz.hol q H b h n f := by
  let A := Fiber.level C H J a
  have g : Paper.H H q b h n f = Kuz.hol q H b h n f := G06.H_raw q A b h n f
  rw [← g]
  cases b
  · simp only [regular,Paper.H,Bool.false_eq_true,↓reduceIte]
    refine tsum_congr fun k => Finset.sum_congr rfl fun i _ => ?_
    exact B7.wk_eq_qTerm (B2.hol_of_area a) A.holI A.holW A.S.F k i hh hn f
  · simp only [regular, Paper.H, ↓reduceIte]

theorem mixed (v : Theorem23) : Special.First := by
  apply Special.initial.mpr
  intro q hq b n hn c f hf _ e
  obtain ⟨C,H,J,a,t⟩ := v q true
  refine ⟨C,H,J,a,?_⟩
  have r := t b 1 n one_pos hn f hf
  rw [identity,at_W C H J a b one_pos hn] at r
  rw [← Sampling.unit_geo b e]
  exact r

theorem negative (q h n : ℕ) (f : ℝ → ℂ) :
    (∑' γ : modulusSet q 1 1, kloostermanSum q 1 1 h (-(n:ℤ)) γ / (γ.val:ℂ) *
       f (4 * Real.pi * Real.sqrt ((h:ℝ)*n) / γ.val)) = geometric q false true h n f := by
  rw [← (E11.moduli q).tsum_eq]
  unfold geometric
  simp only [Bool.false_eq_true,↓reduceIte,Kuz.signed]
  refine tsum_congr fun a => ?_
  change kloostermanSum q 1 1 h (-(n:ℤ)) a.val / ((a.val : ℝ) : ℂ) *
    f (4 * Real.pi * Real.sqrt ((h:ℝ)*n) / a.val) = _
  rw [kloostermanSum_one_eq a.property.1 a.property.2,Complex.ofReal_natCast]

theorem same_integral (J : Incident q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    SamePage.incoming J b h n f = integral J false b h n f := by
  rw [integral,Kuz.normalized,Finset.mul_sum]
  cases b <;> simp only [SamePage.incoming,E19.waveII,Kuz.signed,Review101.idx, Bool.false_eq_true, ↓reduceIte]

#print axioms at_W
#print axioms mixed
#print axioms negative
#print axioms same_integral
end TwoCusps
end R13
end GoldbachBelowTwo.Hydra051.Independent
