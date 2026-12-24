import Profile22
import T26
import Norm22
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
namespace R22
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
namespace Support22
open R17.Orbital Profile22
variable {q : ℕ} [NeZero q] {n : ℕ} {F H : ℝ → ℂ}

theorem actual (hn : 0 < n) {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (t : ℝ) :
    Profile22.low n c (t/y) (2*Real.pi*n*y) =
      2*Real.pi*(1/(c^2*y*(1+(t/y)^2))) :=
  (Piece14.height_lower hc hy hn (s := t/y) rfl).symm

theorem smooth_slice (hf : FoldPairs.test F) (H : ℝ → ℂ) (n : ℕ) (y c : ℝ) :
    Continuous (Profile22.profile n F H y c) := by
  have h := hf.1.continuous
  have d : ∀ s : ℝ, Real.sqrt (1 + s ^ 2) ≠ 0 := by intro s; positivity
  have e : ∀ s : ℝ, (Real.sqrt (1 + s ^ 2):ℂ) ≠ 0 := by intro s; exact Complex.ofReal_ne_zero.mpr (d s)
  unfold Profile22.profile Profile22.kernel Profile22.low Jacobian19.lower Heights19.phase
  simp only [div_eq_mul_inv]
  fun_prop (disch := intros; first | exact d _ | exact e _ | positivity)

theorem common (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    ∃ A : ℝ, ∀ y : ℝ, 0 < y → Good q true (Profile22.profile n F H y) ∧
      ∀ c : Mod q true, (∃ t, Profile22.profile n F H y c.val t ≠ 0) → c.val ^ 2 ≤ A := by
  obtain ⟨a,_,ha,_,hF⟩ := Norm22.band hf
  obtain ⟨b,_,hb,_,hH⟩ := Norm22.band hh
  let A := 4 * Real.pi ^ 2 * (n:ℝ) / (a*b)
  refine ⟨A,fun y hy => ?_⟩
  have upper (c : Mod q true) (t : ℝ) (ht : Profile22.profile n F H y c.val t ≠ 0) :
      c.val ^ 2 ≤ A ∧ |t| ≤ Real.sqrt ((2*Real.pi*y)/(a*c.val^2)) := by
    have hc := N05.val_pos q true c
    apply Piece26.cutoff n hn a b c.val y t ha hb hc hy
    · rw [← actual hn hy hc]
      have e : F (Profile22.low n c.val (t/y) (2*Real.pi*n*y)) ≠ 0 := by
        intro ez; apply ht; simp [Profile22.profile,Profile22.kernel,ez]
      simpa only [mul_one] using (hF (Function.mem_support.mpr e)).1
    · have e : H (2*Real.pi*n*y) ≠ 0 := by
        intro ez;apply ht;simp [Profile22.profile,Profile22.kernel,ez]
      simpa only [mul_one] using (hH (Function.mem_support.mpr e)).1
  have bound (c : Mod q true) : (∃ t, Profile22.profile n F H y c.val t ≠ 0) → c.val^2 ≤ A := by
    rintro ⟨t,ht⟩;exact (upper c t ht).1
  refine ⟨⟨fun c => ⟨smooth_slice hf H n y c.val,?_⟩,
    (N05.small q true A).subset (fun c hc => bound c hc)⟩,bound⟩
  let R := Real.sqrt ((2*Real.pi*y)/(a*c.val^2))
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R)) (fun t ht => abs_le.mp (upper c t ht).2)

#print axioms smooth_slice
#print axioms common
end Support22
end R22
end GoldbachBelowTwo.Hydra051.Independent
