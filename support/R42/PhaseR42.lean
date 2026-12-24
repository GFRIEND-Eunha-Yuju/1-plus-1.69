import ModesR42
import Z42U17
import Z42U18
import Z42U19
import Z42U20
import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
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
namespace R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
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
namespace PhaseR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open ModesR42
variable {σ τ : SL2R}

theorem all_charts (C : Spatial.CuspBasis q) (i : ℕ) (hs : IsScalingMatrix q σ)
    (b : Bool) {n : ℕ} (hn : 0 < n) :
    coeff (C.form i) σ (spec (C.ev i)) b n = Fiber.rho C σ i (Kuz.signed b n) := by
  have h0 : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed,hn.ne']
  apply Tendsto.limUnder_eq
  apply ModesR42.limit _ _ (C.positive i) (spec_sq _) b hn
  intro y hy
  have e : (Kuz.signed b n).natAbs = n := by cases b <;> simp [Kuz.signed]
  unfold ModesR42.integral ModesR42.radial
  rw [Lemma18.full_height C i σ hs _ h0 _ hy,e]

theorem shift_law (C : Spatial.CuspBasis q) (i : ℕ) (hs : IsScalingMatrix q σ)
    (ht : IsScalingMatrix q τ) (hc : SameCusp q σ τ) :
    ∃ a : ℝ, ∀ m : ℤ, m ≠ 0 →
      Fiber.rho C τ i m = eAdd ((m:ℝ)*a) * Fiber.rho C σ i m := by
  have hi : Space23.invariant q (C.form i) := by
    intro γ hγ z
    obtain ⟨d,hd,rfl⟩ := Cast22.of_real hγ
    exact (C.eig i).inv d hd z
  obtain ⟨a,ha⟩ := R41.Lemma14.shift hs ht hc hi
  refine ⟨a, ?_⟩
  intro m hm
  obtain ⟨y,hy,hw⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Lemma03.eventually_ne (C.positive i) (spec_sq _) m.natAbs (Int.natAbs_pos.mpr hm))).exists
  apply mul_right_cancel₀ hw
  rw [mul_assoc (eAdd _) (Fiber.rho C σ i m),← Lemma18.full_height C i τ ht m hm y hy,
    ← Lemma18.full_height C i σ hs m hm y hy]
  have hp (x : ℝ) : Strip22.point x y = hpt x y hy := by
    have h : 0 < ((x : ℂ) + y * Complex.I).im := by simpa using hy
    exact UpperHalfPlane.ofComplex_apply_of_im_pos h
  simp_rw [hp,ha _ y hy]
  apply Lemma17.phase_shift (fun x : ℝ => C.form i (σ • hpt x y hy)) _ m a
  intro x
  have shift : (ModularGroup.T ^ (1 : ℤ)) • hpt x y hy = hpt (x + 1) y hy := by
    rw [UpperHalfPlane.modular_T_zpow_smul, Int.cast_one]
    apply UpperHalfPlane.coe_injective
    rw [UpperHalfPlane.coe_vadd]
    simp only [hpt, Complex.ofReal_add, add_assoc, add_left_comm]
  have e := hi _ (R22.Piece10.normalizes q hs 1) (σ • hpt x y hy)
  rw [mul_smul, inv_smul_smul, mul_smul] at e
  dsimp only
  rw [← shift]
  exact e

theorem unit (C : Spatial.CuspBasis q) (i : ℕ) (w b : Bool) {n : ℕ} (hn : 0 < n)
    {u : ℂ} (hu : ‖u‖ = 1) :
    coeff (fun z => u * C.form i z) (TwoCusps.chart q w) (spec (C.ev i)) b n =
      u * Fiber.rho C (TwoCusps.chart q w) i (Kuz.signed b n) := by
  apply Tendsto.limUnder_eq
  have h := (Lemma19.tendsto_unit_div_iff (radial (spec (C.ev i)) n)
    (ModesR42.integral (C.form i) (TwoCusps.chart q w) (Kuz.signed b n)) hu _).mpr
    (ModesR42.limit _ _ (C.positive i) (spec_sq _) b hn (Lemma01.canonical C i n hn w b))
  unfold ModesR42.integral at *
  simp_rw [Lemma19.unit_factor]
  exact h

theorem finite (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) (w : Bool)
    (N : Finset ℕ) (hn : ∀ n ∈ N, 0 < n) (a : ℕ → ℂ) (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0:ℝ) 1, (D q).form i (TwoCusps.chart q w • Strip22.point x y) *
      ∑ n ∈ N, a n * eAdd (-(n:ℝ)*x)) =
    ∑ n ∈ N, a n * (coeff ((D q).form i) (TwoCusps.chart q w) (spec ((D q).ev i)) false n *
      radial (spec ((D q).ev i)) n y) := by
  rw [Lemma20.fourier_sum q w i D N a y hy]
  apply Finset.sum_congr rfl
  intro n h
  rw [ModesR42.disc (D q) i w false (hn n h)]
  have e := Lemma01.canonical (D q) i n (hn n h) w false y hy
  simp only [Kuz.signed,Bool.false_eq_true,↓reduceIte,Int.cast_natCast] at e
  exact congrArg (a n * ·) e

#print axioms all_charts
#print axioms shift_law
#print axioms unit
#print axioms finite
end PhaseR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
