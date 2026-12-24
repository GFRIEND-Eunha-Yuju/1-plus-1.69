import Family6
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
variable {q : ℕ} [NeZero q]

/-- The Maass sum uses the given spectral parameters, with no principal
branch convention and no use of the completed spectral decomposition. -/
def Family23.term (S : Family23 q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) : ℂ :=
  conj (S.F.rhoW i 1 h) * S.F.rhoW i (fricke q (NeZero.pos q)) (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * S.t i)) * kernel151 b f (S.t i)

/-- It suffices that the identity hold with one complete Hilbert system per
test. Neither a change of basis nor an equality for all systems is required. -/
def Mixed23L2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, ∀ hf : FoldPairs.test f,
      tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      ∃ (S : Family23 q) (J : Incident q) (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ),
      (∀ γ ∈ Geometry17.moduli q h n hf,
        B10.DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ)) ∧
      B10.rawSide q b h n hf Ds As = (∑' i, S.term b h n f i) +
        J.axis b h n f + (if b then 0 else ∑' k, B7.qBlock S.A S.B h n f k)

theorem mixed_to_kuznetsov (h : Mixed23L2) : Kuznetsov23 := by
  intro q hq b l n hl hn X hX f hf ht hr
  obtain ⟨S,J,Ds,As,charts,val⟩ := h q b l n hl hn X hX f hf ht hr
  exact ⟨S.toSpectra,J,Ds,As,charts,val⟩

theorem mixed_to_value (u : B1.HighEnergy) (v : Mixed23L2) (s : Sieve39L2)
    (g : Audit217.StandardGRH) (k : Floor17) : Value23 := by
  have p := mixed_to_kuznetsov v
  exact value_of_paper (B1.energy_topa u) (B2.selected_of_printed (sieve_to_printed s))
    g (gap (trace_of_paper p) k) p

theorem green_mixed (u : B1.HighEnergy) (v : Mixed23L2) (s : Sieve39L2)
    (g : Audit217.StandardGRH) (k : Floor17) : Concrete23 :=
  numerical_mixed u (mixed_to_value u v s g k) (sieve_to_printed s) g k

theorem green_b170 (u : B1.HighEnergy) (v : Mixed23L2) (s : Sieve39L2)
    (r : Point27) (m : Maass215) (h : Hol215)
    (g : Audit217.StandardGRH) (k : Floor17) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  value_b170 u (mixed_to_value u v s g k) (sieve_to_printed s) r m h g k

theorem green_strict (u : B1.HighEnergy) (v : Mixed23L2) (s : Sieve39L2)
    (r : Point27) (m : Maass215) (h : Hol215)
    (g : Audit217.StandardGRH) (k : Floor17) :
    StrictPair.pairs :=
  value_strict u (mixed_to_value u v s g k) (sieve_to_printed s) r m h g k

#print axioms mixed_to_kuznetsov
#print axioms green_mixed
#print axioms green_b170
#print axioms green_strict
end R6
end GoldbachBelowTwo.Hydra051.Independent
