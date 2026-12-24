import Assembly19
import Q08
import Q09
import Q10
import Q11
import Q06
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
namespace R19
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
namespace Read19

open ClassicalTrace Functional19 Grid19
variable {q h n : ℕ} [NeZero q]

def row (D : Original.Bases) (q : ℕ) [NeZero q] (w : Bool) : Frame q w :=
  (ClassicalTrace.realize (D q) (D.atQ q).H (D.atQ q).area (D.atQ q).J w).choose

theorem columns (D : Original.Bases) (q : ℕ) [NeZero q] (w : Bool) :
    (row D q w).C = D q ∧ (row D q w).H = (D.atQ q).H ∧
    (row D q w).J = (D.atQ q).J :=
  (ClassicalTrace.realize (D q) (D.atQ q).H (D.atQ q).area (D.atQ q).J w).choose_spec

def mWeight (q : ℕ) (b : Bool) (h n j : ℕ) : ℂ :=
  if hj : 0 < j then
    if hc : Nat.Coprime q j then H10.geoWeight q b h n ⟨j,hj,hc.symm⟩ else 0
  else 0

def aWeight (q : ℕ) (b : Bool) (h n j : ℕ) : ℂ :=
  kloosterman h (Kuz.signed b n) (j * q) / ((j * q : ℕ) : ℂ)

theorem geometry (b : Bool) (hh : 0 < h) (hn : 0 < n) :
    Period (Q06.A q h n) (Kuz.geo q b h n) := by
  intro f hf _
  rw [H10.geo_eq_sum q b h n (twist_test _ hf)]
  apply Finset.sum_eq_zero
  intro c _
  have e : H10.cutoff q h n (twist (Q06.A q h n) f) c = 0 := by
    change twist _ _ (Sampling.node q h n c) = _
    rw [Q06.node_eq_div]
    exact twist_zero (Q06.A_pos (NeZero.pos q) hh hn) f c.val c.property.1
  rw [H10.geoTerm,e,mul_zero]

theorem mixed (D : Original.Bases) (s : Journals.LargeSieve)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) :
    Probes (Q06.A_pos (NeZero.pos q) hh hn)
      (spect (row D q true) b h n) (mWeight q b h n) ↔
    ∀ f, FoldPairs.test f →
      Kuz.geo q b h n f = Moves.side (D q) (D.atQ q).H (D.atQ q).J b f h n := by
  let S (f : Tests) := Moves.side (D q) (D.atQ q).H (D.atQ q).J b f h n
  have lS : Lin S := ⟨fun {_ _} => Q05.side_add D (s D) b hh hn,
    fun z {_} => Q05.side_smul D (s D) b hh hn z⟩
  have lG : Lin (Kuz.geo q b h n) := ⟨fun {_ _} => H10.geo_add q b h n,
    fun z {f} _ => H10.geo_smul q b h n z f⟩
  have z := Original.bases_iff.mp ⟨D⟩
  obtain ⟨c,a,j⟩ := columns D q true
  have t := fun (f : Tests) (hf : FoldPairs.test f) =>
    Q10.spec_mixed_of_eq (Journals.sieve_iff.mp s) z (row D q true) c a j b hh hn hf
  refine Assembly19.criterion _ lS lG t (geometry b hh hn) ?_
  intro i hi
  have ha := Q06.A_pos (NeZero.pos q) hh hn
  rw [mWeight,dite_eq_left hi]
  exact Q06.geo_delta b hi (test_pulse ha hi) (fun _ hj => delta ha hi hj)

theorem same (D : Original.Bases) (s : Journals.LargeSieve)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) :
    Probes (Q08.A_pos (NeZero.pos q) hh hn)
      (spect (row D q false) b h n) (aWeight q b h n) ↔
    ∀ f, FoldPairs.test f →
      TwoCusps.identity (D q) (D.atQ q).H (D.atQ q).J false b h n f := by
  let S (f : Tests) := Rows14.rhs (D q) (D.atQ q).H (D.atQ q).J b f h n
  have d := Rotate.sieve D (s D)
  have lS : Lin S := ⟨fun {_ _} => Q09.rhs_add d _ (D.atQ q).area _ b hh hn,
    fun z {_} => Q09.rhs_smul d _ (D.atQ q).area _ b hh hn z⟩
  have lG : Lin (TwoCusps.geometric q false b h n) :=
    ⟨fun {_ _} => Q09.geo_add q b,fun z {_} => Q09.geo_smul q b z⟩
  have z := Original.bases_iff.mp ⟨D⟩
  have ha := Q08.A_pos (NeZero.pos q) hh hn
  have p : Period (Q08.A q h n) (TwoCusps.geometric q false b h n) :=
    fun f _ _ => Q08.geometric_zero (NeZero.pos q) b (twist_zero ha f)
  have t : ∀ f, FoldPairs.test f → Tendsto (spect (row D q false) b h n f) atTop (𝓝 (S f)) := by
    intro f hf
    obtain ⟨c,a,j⟩ := columns D q false
    have u := Q11.spect_limit (Journals.sieve_iff.mp s) z (row D q false) b hh hn hf
    rw [c,a,j] at u
    exact u
  refine Assembly19.criterion _ lS lG t p ?_
  intro i hi
  exact Q08.geometric_unit (NeZero.pos q) b hi (fun _ hj => delta ha hi hj)

#print axioms mixed
#print axioms same
#print axioms geometry

end Read19
end R19
end GoldbachBelowTwo.Hydra051.Independent
