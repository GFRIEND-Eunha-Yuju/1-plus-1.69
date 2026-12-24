import ModR29
import AffR29
import Z29U50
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
namespace R29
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
namespace GroupingR29
open R18.ClassicalTrace FanR29 R13.J01 R22.Cast22
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {σ B C : SL2R}
open SpanR29
variable (S : ∀ l : J.ι, Seed (J.σ l))
abbrev Idx (S : ∀ l : J.ι, Seed (J.σ l)) := Σ l, Fin (S l).n
def word (i : Idx S) := SpanR29.W (S i.1) i.2

theorem inj (i j : Idx S) (h : InGamma0 q (liftZ (word S i * (word S j)⁻¹))) : i = j := by
  obtain ⟨l,k⟩ := i
  obtain ⟨l',k'⟩ := j
  let δ := liftZ (SpanR29.W (S l) k * (SpanR29.W (S l') k')⁻¹)
  have h1 : InGamma0 q 1 := by simpa only [map_one] using to_real (CongruenceSubgroup.Gamma0 q).one_mem
  have h2 : InGamma0 q δ := h
  have hL : ent ((1 * J.σ l)⁻¹ * liftZ (SpanR29.W (S l) k)) 1 0 = 0 := by
    rw [one_mul]; exact (SpanR29.data (S l) k).1
  have hR : ent ((δ * J.σ l')⁻¹ * liftZ (SpanR29.W (S l) k)) 1 0 = 0 := by
    simp only [δ,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
    exact (SpanR29.data (S l') k').1
  have e := Lemma28.cusp_index_eq J h1 hL h2 hR
  subst l'
  exact congrArg (fun t => (⟨l,t⟩ : Idx S)) (ModR29.separate (S l) (J.hs l) k k' h)

theorem surj (g : SL(2,ℤ)) : ∃ i : Idx S, InGamma0 q (liftZ (g * (word S i)⁻¹)) := by
  obtain ⟨l,γ,hγ,h⟩ := Lemma28.exists_cusp J g
  obtain ⟨d,_,rfl⟩ := of_real hγ
  have hu : ent ((J.σ l)⁻¹ * liftZ (d⁻¹ * g)) 1 0 = 0 := by
    simpa only [mul_inv_rev,map_mul,map_inv,mul_assoc] using h
  obtain ⟨k,hk⟩ := ModR29.cover (S l) (J.hs l) hu
  refine ⟨⟨l,k⟩,?_⟩
  simpa only [word,← map_mul,← mul_assoc,mul_inv_cancel,one_mul] using inGamma0_mul hγ hk

theorem fans (J : Incident q) : Nonempty (Fans J) := by
  let S := fun l => Classical.choice (seed (J.hs l))
  obtain ⟨e,he⟩ := Lemma50.index (word S) (inj S) (surj S)
  refine ⟨⟨fun l => (S l).n,fun l => (S l).pos,fun l => SpanR29.c (S l),e,?_⟩⟩
  intro l k x u
  refine ⟨_,he ⟨l,k⟩,?_⟩
  change (e ⟨l,k⟩).val • FanR29.high (S l).n (S l).pos x u = liftZ ((e ⟨l,k⟩).val * (SpanR29.W (S l) k)⁻¹) •
    (J.σ l • hpt (FanR29.coord (S l).n (SpanR29.c (S l)) k x) (Real.exp u) (Real.exp_pos _))
  rw [← AffR29.scale (S l) k x u, ← mul_smul (J.σ l) (SpanR29.U (S l) k),
      SpanR29.U,mul_inv_cancel_left,map_mul,map_inv,mul_smul,inv_smul_smul,lift_action]
#print axioms inj
#print axioms surj
#print axioms fans
end GroupingR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
