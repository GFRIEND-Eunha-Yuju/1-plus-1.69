import Z30U05
import Z30U06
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
namespace R30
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
namespace GridR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

structure Cuts (P : Fans J) where
  k : ∀ l, ℝ → Fin (P.n l)
  t : J.ι → ℝ → ℝ
  mkIndex : ∀ l, Measurable (k l)
  mt : ∀ l, Measurable (t l)
  pk : ∀ l, Function.Periodic (k l) 1
  pt : ∀ l, Function.Periodic (t l) 1
  branch : ∀ l x, ∃ m : ℤ, FanR29.coord (P.n l) (P.c l) (k l x) (t l x) = x + m
  at_coord : ∀ l (j : Fin (P.n l)) x, x ∈ Set.Ioo GeoR29.left GeoR29.right →
    k l (FanR29.coord (P.n l) (P.c l) j x) = j ∧ t l (FanR29.coord (P.n l) (P.c l) j x) = x

theorem cuts : Nonempty (Cuts P) := by
  choose k t mkIndex mt pk pt br atc using fun l => Lemma05.grid (P.n l) (P.pos l) (P.c l)
  exact ⟨⟨k,t,mkIndex,mt,pk,pt,br,atc⟩⟩

variable {P} (C : Cuts P)
def line (l : J.ι) (u x : ℝ) : ℍ :=
  (P.e ⟨l,C.k l x⟩).val • FanR29.high (P.n l) (P.pos l) (C.t l x) (2*Real.pi*u)
def chart (p : Base J.ι × ℝ) : ℍ :=
  line C ((Fintype.equivFin J.ι).symm p.1.1) p.1.2 p.2

theorem periodic (l : J.ι) (u : ℝ) : Function.Periodic (line C l u) 1 := by
  intro x
  simp only [line,C.pk l x,C.pt l x]

theorem orbit (l : J.ι) (u x : ℝ) : ∃ γ : SL2R, InGamma0 q γ ∧
    line C l u x = γ • EdgeR27.point J l x (2*Real.pi*u) := by
  obtain ⟨γ,hγ,e⟩ := P.orbit l (C.k l x) (C.t l x) (2*Real.pi*u)
  obtain ⟨m,hm⟩ := C.branch l x
  rw [hm] at e
  obtain ⟨δ,hδ,h⟩ := Lemma06.orbit_translate_left J l x (2*Real.pi*u) m γ hγ
  exact ⟨δ,hδ,e.trans h⟩
#print axioms cuts
#print axioms periodic
#print axioms orbit
end GridR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
