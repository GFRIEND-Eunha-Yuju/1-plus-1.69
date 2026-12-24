import Cast22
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
namespace Domain22
open ModularGroup CongruenceSubgroup

def region (q : ℕ) (S : Set ℍ) : Set ℍ :=
  ⋃ a ∈ repsAt q, (fun w : ℍ => a • w) '' S

theorem mem {z : ℍ} {q : ℕ} {S : Set ℍ} :
    z ∈ region q S ↔ ∃ a : ↥(repsAt q), ∃ w ∈ S, a.val • w = z := by
  constructor
  · intro h
    obtain ⟨a,ha,w,hw,e⟩ := mem_iUnion₂.mp h
    exact ⟨⟨a,ha⟩,w,hw,e⟩
  · rintro ⟨a,w,hw,rfl⟩
    exact mem_iUnion₂.mpr ⟨a.val,a.property,w,hw,rfl⟩

theorem area (q : ℕ) :
    areaAt q = (volume : Measure ℍ).restrict (region q fd) := rfl

theorem measurable (q : ℕ) : MeasurableSet (region q fd) := by
  apply MeasurableSet.biUnion (repsAt q).countable_toSet
  intro a _
  exact (MeasurableEquiv.smul (Matrix.SpecialLinearGroup.toGL (Cast22.liftZ a)) : ℍ ≃ᵐ ℍ).measurableSet_image.mpr isClosed_fd.measurableSet

theorem small (q : ℕ) : region q fdo ⊆ region q fd := by
  intro z hz
  obtain ⟨a,w,hw,e⟩ := mem.mp hz
  exact mem.mpr ⟨a,w,fdo_subset_fd hw,e⟩

theorem cover (q : ℕ) [NeZero q] (z : ℍ) :
    ∃ g : SL(2,ℤ), g ∈ Gamma0 q ∧ g⁻¹ • z ∈ region q fd := by
  obtain ⟨m,hm⟩ := exists_smul_mem_fd z
  obtain ⟨a,ha,_⟩ := repsAt_ok (NeZero.pos q) m⁻¹
  refine ⟨m⁻¹ * a.val⁻¹,ha,mem.mpr ⟨a,m • z,hm,?_⟩⟩
  simp [mul_smul]

theorem compare (q : ℕ) [NeZero q] {g : SL(2,ℤ)} (hg : g ∈ Gamma0 q)
    {z : ℍ} (hz : z ∈ region q fdo) (hgz : g • z ∈ region q fd) :
    g = 1 ∨ g = -1 := by
  obtain ⟨a,w,hw,rfl⟩ := mem.mp hz
  obtain ⟨b,u,hu,e⟩ := mem.mp hgz
  have h : (b.val⁻¹ * (g * a.val)) • w ∈ fd := by
    rw [mul_smul,mul_smul,← e,inv_smul_smul]
    exact hu
  have A : g * a.val * a.val⁻¹ ∈ Gamma0 q := by simpa using hg
  have z1 := repsAt_ok (NeZero.pos q) (g * a.val)
  rcases eq_one_or_neg_one_of_mem_fdo_mem_fd hw h with c|c
  · have eq : g * a.val = b.val := by exact inv_mul_eq_one.mp c |>.symm
    have B : g * a.val * b.val⁻¹ ∈ Gamma0 q := by rw [eq]; simp
    have ab : a = b := z1.unique A B
    subst b
    left
    exact mul_right_cancel (eq.trans (one_mul a.val).symm)
  · have eq : g * a.val = -b.val := by
      rw [← mul_inv_cancel_left b.val (g * a.val),c]; simp
    have B : g * a.val * b.val⁻¹ ∈ Gamma0 q := by
      rw [eq,neg_mul,mul_inv_cancel,Gamma0_mem]; simp
    have ab : a = b := z1.unique A B
    subst b
    right
    apply mul_right_cancel (b := a.val)
    simpa using eq
#print axioms cover
#print axioms compare
#print axioms measurable
end Domain22
end R22
end GoldbachBelowTwo.Hydra051.Independent
