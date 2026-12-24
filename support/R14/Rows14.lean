import K11
import K12
import K15
import K16
import Maass14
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Rows14
open R8 R10.Journal Moves
variable {q : ℕ} [NeZero q] {H : HolData} {f : ℝ → ℂ}

def supported (q h : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ h → p ∣ q

def rhs (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (b : Bool) (f : ℝ → ℂ) (h n : ℕ) :=
  TwoCusps.discrete C false b h n f + TwoCusps.integral J false b h n f +
    TwoCusps.regular q H false b h n f

theorem good (s : R7.Published.Sieve) (C : Spatial.CuspBasis q)
    (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    K13.Good q (rhs C H J b f) := by
  have t : K13.Good q (fun h n => TwoCusps.integral J false b h n f) :=
    K15.continuous_hecke Proven.topa J b hf
  exact ((SameM.maass C s b hf).add t).add (K16.regular_good_of_sieve a b hf s)

theorem same (s : R7.Published.Sieve) (C : Spatial.CuspBasis q)
    (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    (∀ h n, 0 < h → 0 < n → TwoCusps.identity C H J false b h n f) ↔
      (∀ h, 0 < h → supported q h → ∀ n, 0 < n → TwoCusps.identity C H J false b h n f) := by
  refine ⟨fun e h hh _ n hn => e h n hh hn, fun e => ?_⟩
  have v : K13.Good q (K12.geom q b f) := K12.geom_recurs q b hf
  exact v.first (good s C a J b hf) e

theorem mixed (s : R7.Published.Sieve) (C : Spatial.CuspBasis q)
    (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    (∀ h n, 0 < h → 0 < n → TwoCusps.identity C H J true b h n f) ↔
      (∀ n, 0 < n → TwoCusps.identity C H J true b 1 n f) := by
  refine ⟨fun e n hn => e 1 n one_pos hn, fun e h n hh hn => ?_⟩
  rw [TwoCusps.identity,TwoCusps.at_W C H J a b hh hn]
  apply (Absolute.first_row Proven.topa s C a J b hf).mpr _ h n hh hn
  intro m hm
  specialize e m hm
  rw [TwoCusps.identity,TwoCusps.at_W C H J a b one_pos hm] at e
  exact e

def Restricted : Prop :=
  ∀ (q : ℕ) [NeZero q] (w : Bool), w = false ∨ 1 < q →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → (if w then h = 1 else supported q h) →
        ∀ f, FoldPairs.test f → TwoCusps.identity C H J w b h n f

theorem iff_restricted (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    TwoCusps.Theorem23 ↔ Restricted := by
  obtain ⟨D,ds⟩ := s
  have sv := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))
  rw [K11.theorem23_iff]
  constructor
  · intro v q _ w d
    obtain ⟨C,H,J,a,e⟩ := v q w d
    exact ⟨C,H,J,a,fun b h n hh hn _ => e b h n hh hn⟩
  intro v q _ w d
  obtain ⟨C,H,J,a,e⟩ := v q w d
  refine ⟨C,H,J,a,?_⟩
  intro b h n hh hn f hf
  cases w
  · exact (same sv C a J b hf).mpr (fun x hx sup y hy => e b x y hx hy sup f hf) h n hh hn
  · exact (mixed sv C a J b hf).mpr (fun y hy => e b 1 y one_pos hy rfl f hf) h n hh hn

#print axioms good
#print axioms same
#print axioms mixed
#print axioms iff_restricted
end Rows14
end R14
end GoldbachBelowTwo.Hydra051.Independent
