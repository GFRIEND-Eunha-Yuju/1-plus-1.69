import ScalarR35
import PoincareR35
import Z35U07
import Z35U08
import Z35U09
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
namespace R35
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
namespace EnergyR35
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R28.FieldR28 R28.PartialR28 R28.PartsR28
set_option maxHeartbeats 490000
variable {F : FieldFn} {k : ℝ}

theorem lower (h : Smooth F) (pf : FieldR28.Periodic F) (p : PDE F k)
    (hm : ∀ u, (∫ x, F u x ∂CollarR26.dx) = 0) {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hk : 2*k + C ≤ T) :
    ∃ g : ℝ → ℝ, (∀ u, HasDerivAt (FieldR28.sq F) (g u) u) ∧
      ∀ u, T ≤ u → ∃ r, HasDerivAt g r u ∧ C * FieldR28.sq F u ≤ r ∧
        Real.exp (2*u) * FieldR28.sq (FieldR28.X F) u ≤ r := by
  obtain ⟨g,hg,hg'⟩ := Lemma08.energy h pf p
  refine ⟨g,hg,fun u hu => ⟨_,hg' u,?_⟩⟩
  have hh : 2*k+C ≤ Real.exp (2*u) := by linarith [Real.add_one_le_exp (2*u)]
  have h1 := mul_le_mul_of_nonneg_right hh (FieldR28.nonneg F u)
  have h2 := mul_le_mul_of_nonneg_left (PoincareR35.mean h u (hm u)) (Real.exp_pos (2*u)).le
  have h3 := mul_nonneg hC (FieldR28.nonneg F u)
  have h4 := mul_nonneg (Real.exp_pos (2*u)).le (FieldR28.nonneg (FieldR28.X F) u)
  unfold FieldR28.weight
  constructor <;> linarith only [h1,h2,h3,h4,FieldR28.nonneg (FieldR28.U F) u]

theorem uniform (h : Smooth F) (pf : FieldR28.Periodic F) (p : PDE F k)
    (hm : ∀ u, (∫ x, F u x ∂CollarR26.dx) = 0) {A m : ℝ}
    (bd : ∀ u, 0 ≤ u → FieldR28.sq F u ≤ A * Real.exp (m*u)) :
    ∃ B : ℝ, ∃ T : ℝ, ∀ u, T ≤ u → ∀ x ∈ Icc (0:ℝ) 1, Real.exp (u/2) * ‖F u x‖ ≤ B := by
  let C := 4*(Real.exp (m+1)+1)
  let T := max 0 (2*k+C)
  have hT : 0 ≤ T := le_max_left _ _
  have hC : 0 ≤ C := by unfold C; positivity
  have hK : 2*k+C ≤ T := le_max_right _ _
  obtain ⟨g,hg,hg'⟩ := lower h pf p hm hT hC hK
  obtain ⟨v,hv,hv'⟩ := lower (sx h) (Lemma09.xperiod h pf) (Lemma07.xpde h p)
    (Lemma09.xmean h pf) hT (C:=0) le_rfl (by linarith)
  have hbd : ∀ u, T ≤ u → FieldR28.sq F u ≤ FieldR28.sq F T := by
    refine ScalarR35.bounded (FieldR28.nonneg F) hg (m:=m) (A:=A)
      (fun u hu => bd u (hT.trans hu)) ?_
    intro u hu
    obtain ⟨r,hr,hle,_⟩ := hg' u hu
    exact ⟨r,hr,hle⟩
  refine ⟨8*FieldR28.sq F T + 1, T+2, fun u hu x hx => ?_⟩
  have hh : Real.exp u * FieldR28.sq (FieldR28.X F) u ≤ 8 * FieldR28.sq F T := by
    refine ScalarR35.force (FieldR28.nonneg F) (FieldR28.nonneg _) hg hv hbd ?_ ?_ hu hT
    · intro z hz
      obtain ⟨r,hr,_,hle⟩ := hg' z hz
      exact ⟨r,hr,hle⟩
    · intro z hz
      obtain ⟨r,hr,hle,_⟩ := hv' z hz
      exact ⟨r,hr,by simpa only [zero_mul] using hle⟩
  have hs : (Real.exp (u/2) * ‖F u x‖)^2 ≤ 8 * FieldR28.sq F T := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, add_halves]
    exact le_trans (mul_le_mul_of_nonneg_left (PoincareR35.point h u (hm u) x hx)
      (Real.exp_pos _).le) hh
  nlinarith only [hs, sq_nonneg (Real.exp (u/2)*‖F u x‖-1/2)]

#print axioms lower
#print axioms uniform
end EnergyR35
end R35
end GoldbachBelowTwo.Hydra051.Independent
