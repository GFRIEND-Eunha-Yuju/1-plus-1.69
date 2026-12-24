import Frames21
import Area21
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
namespace R21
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
namespace DI21
open R18.ClassicalTrace
variable {q : ℕ} [NeZero q]

/-- The diagonal and mixed Hilbert-space pairings on compact seeds only. -/
structure Parseval (A : Frame q true) (n : ℕ) : Prop where
  first : ∀ F, FoldPairs.test F → Energy21.left A F (Period21.sq q 1 false F)
  second : ∀ H, FoldPairs.test H → Energy21.right A n H (Period21.sq q n true H)
  cross : ∀ F H, FoldPairs.test F → FoldPairs.test H →
    Energy21.paired A n F H = Period21.pairing q n F H

/-- Geometric relative-orbit unfolding for the actual two Poincaré seeds. -/
def Orbits (q : ℕ) [NeZero q] (n : ℕ) : Prop :=
  ∀ F H, FoldPairs.test F → FoldPairs.test H →
    Period21.pairing q n F H = OrbitSum19.read q 1 n (fun u w => F u * H w)

theorem caps {n : ℕ} (hn : 0 < n) {A : Frame q true} (p : Parseval A n)
    (l : Period21.Strip q 1 false) (r : Period21.Strip q n true) : Seed21.Caps A n := by
  intro a b ha hab
  have hb := ha.trans_le hab
  have h1 : 0 < a / Real.exp 1 := by positivity
  have h2 : a / Real.exp 1 ≤ b * Real.exp 1 :=
    (div_le_self ha.le (Real.one_le_exp_iff.mpr (by norm_num))).trans
      (hab.trans (le_mul_of_one_le_right hb.le (Real.one_le_exp_iff.mpr (by norm_num))))
  have h3 : Real.exp (-2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  refine ⟨Area21.factor _ _ 1,Area21.factor _ _ n,
    Area21.factor_nonneg h1 h2 _,Area21.factor_nonneg (Real.exp_pos _) h3 _,?_⟩
  intro k
  obtain ⟨lk,rk⟩ := Area21.supports (a := a) (d := b) k
  constructor
  · intro F hf hs m hm w
    rw [lk] at hs
    have h := Area21.bound one_pos false l h1 h2 (Real.exp_pos _) hf hs hm w
    rw [Real.exp_neg,inv_inv] at h
    obtain ⟨d,c,t⟩ := p.first F hf
    exact ⟨d,c,t.trans h⟩
  · intro H hf hs w
    rw [rk] at hs
    have h := Area21.bound hn true r (Real.exp_pos _) h3 (Real.exp_pos _) hf hs zero_le_one w
    rw [one_pow,mul_one,← Real.exp_neg] at h
    obtain ⟨d,c,t⟩ := p.second H hf
    exact ⟨d,c,t.trans h⟩

theorem rank_one {n : ℕ} {A : Frame q true} (p : Parseval A n)
    (u : Orbits q n) : Seed21.Bilinear A n :=
  fun F H hf hh => (p.cross F H hf hh).trans (u F H hf hh)

def Spectral : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∃ A : Frame q true, Parseval A n

def Geometry : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n →
    Period21.Strip q 1 false ∧ Period21.Strip q n true ∧ Orbits q n

theorem rank (d : Spectral) (u : Geometry) : Frames21.Seeds := by
  intro q _ n hn
  obtain ⟨A,p⟩ := d q n hn
  obtain ⟨l,r,w⟩ := u q n hn
  exact ⟨A,caps hn p l r, rank_one p w⟩

theorem minus (d : Spectral) (u : Geometry) : Frames21.Row true :=
  Frames21.minus (rank d u)
#print axioms caps
#print axioms rank_one
#print axioms rank
#print axioms minus
end DI21
end R21
end GoldbachBelowTwo.Hydra051.Independent
