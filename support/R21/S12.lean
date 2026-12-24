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

namespace Cell12

/-- A common cutoff at small positive heights leaves only finitely many mixed orbits. -/
theorem hasSum_read {ι : Type*} {q h n : ℕ} (hq : 0 < q) (hh : 0 < h) (hn : 0 < n)
    {B : ℝ → ℝ → ℂ} {b : ι → ℝ → ℝ → ℂ}
    (hsum : ∀ x : ℝ, 0 < x →
      HasSum (fun i ↦ Heights19.geometric (b i) x) (Heights19.geometric B x))
    (hcut : ∃ a : ℝ, 0 < a ∧ ∀ i x, 0 < x → x ^ 2 < 4 * a →
      Heights19.geometric (b i) x = 0) :
    HasSum (fun i ↦ OrbitSum19.read q h n (b i)) (OrbitSum19.read q h n B) := by
  obtain ⟨a, ha, hzero⟩ := hcut
  let A := R19.Q06.A q h n
  let x (c : AdmC q) := A / (c.val : ℝ)
  let w (c : AdmC q) := H10.geoWeight q true h n c
  have hcpos (c : AdmC q) : 0 < (c.val : ℝ) := Nat.cast_pos.mpr c.property.1
  have hx (c : AdmC q) : 0 < x c := div_pos (R19.Q06.A_pos hq hh hn) (hcpos c)
  let N := ⌊A / (2 * Real.sqrt a)⌋₊
  have hfin : {c : AdmC q | c.val ≤ N}.Finite :=
    (Set.finite_Iic N).preimage (f := fun c : AdmC q ↦ c.val) Subtype.val_injective.injOn
  let s := hfin.toFinset
  have outside (c : AdmC q) (hc : c ∉ s) (i : ι) : Heights19.geometric (b i) (x c) = 0 := by
    have hlarge : A / (2 * Real.sqrt a) < (c.val : ℝ) := by
      apply lt_of_not_ge
      intro hle
      exact hc (hfin.mem_toFinset.mpr (Nat.le_floor hle))
    have hsmall : x c < 2 * Real.sqrt a :=
      (div_lt_comm₀ (hcpos c) (by positivity : 0 < 2 * Real.sqrt a)).mpr hlarge
    apply hzero i (x c) (hx c)
    calc
      x c ^ 2 < (2 * Real.sqrt a) ^ 2 := pow_lt_pow_left₀ hsmall (hx c).le (by decide)
      _ = 4 * a := by rw [mul_pow, Real.sq_sqrt ha.le]; norm_num
  have truncate (F : ℝ → ℝ → ℂ) (hF : ∀ c ∉ s, Heights19.geometric F (x c) = 0) :
      OrbitSum19.read q h n F = ∑ c ∈ s, w c * Heights19.geometric F (x c) := by
    unfold OrbitSum19.read
    exact tsum_eq_sum fun c hc ↦ mul_eq_zero_of_right _ (hF c hc)
  have hB (c : AdmC q) (hc : c ∉ s) : Heights19.geometric B (x c) = 0 :=
    (hsum (x c) (hx c)).unique (hasSum_zero.congr_fun (outside c hc))
  rw [truncate B hB]
  have hs : HasSum (fun i ↦ ∑ c ∈ s, w c * Heights19.geometric (b i) (x c))
      (∑ c ∈ s, w c * Heights19.geometric B (x c)) :=
    hasSum_sum (f := fun c i ↦ w c * Heights19.geometric (b i) (x c))
      fun c _ ↦ (hsum (x c) (hx c)).mul_left (w c)
  exact hs.congr_fun fun i ↦ truncate (b i) fun c hc ↦ outside c hc i

#print axioms hasSum_read

end Cell12
end R21
end GoldbachBelowTwo.Hydra051.Independent
