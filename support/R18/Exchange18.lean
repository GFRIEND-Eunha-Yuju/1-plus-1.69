import Basis18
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
namespace R18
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
namespace Exchange
open Paper39 WitnessMove P39

/-- One independent family, no attachment to a Maaß basis. -/
structure Forms where
  H : ∀ (q : ℕ) [NeZero q], HolData
  area : ∀ (q : ℕ) [NeZero q], B2.AreaHol q (H q)

def canonical (D : Original.Bases) : Forms :=
  ⟨fun q _ => (D.atQ q).H, fun q _ => (D.atQ q).area⟩

/-- Lemma 2.7 (third line) in the p.150 normalization. -/
def topa (H : HolData) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 ⌊T⌋₊).filter Even, ∑ j : Fin (H.dim k),
    ((k-1).factorial : ℝ) *
      ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form k j)) /
        (((4 * Real.pi * n : ℝ) : ℂ) ^ (k / 2))‖^2 * n

def bhm (H : HolData) (T m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 T).filter Even,
    ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
      ∑ i : Fin (H.dim k), (m : ℝ) *
        ‖PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 (H.form k i)) /
          (m : ℂ) ^ (k / 2)‖ ^ 2

theorem normalize (H : HolData) (T : ℝ) {n : ℕ} (_hn : 0 < n) :
    bhm H ⌊T⌋₊ n = 4 * Real.pi * topa H T n := by
  unfold topa bhm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hr,ek⟩ := Finset.mem_filter.mp hk
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    L13.weight_normalization (Finset.mem_Icc.mp hr).1 ek n
      (PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form k i)))

theorem bhm_eq (A B : Forms) (q : ℕ) [NeZero q] (T : ℕ) {n : ℕ} (hn : 0 < n) :
    bhm (A.H q) T n = bhm (B.H q) T n :=
  (G16.diagonal (A.H q) T hn).trans
    ((B5.invariant (NeZero.pos q) (B2.hol_of_area (A.area q)) (B2.hol_of_area (B.area q)) T hn).trans
      (G16.diagonal (B.H q) T hn).symm)

theorem topa_eq (A B : Forms) (q : ℕ) [NeZero q] (T : ℝ) {n : ℕ} (hn : 0 < n) :
    topa (A.H q) T n = topa (B.H q) T n := by
  apply mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
  rw [← normalize _ _ hn,← normalize _ _ hn,bhm_eq A B q _ hn]

def Third (A : Forms) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      topa (A.H q) T n ≤
      H * (T^2 + ((q:ℝ) * n * T)^ε * Real.sqrt ((q.gcd n : ℝ) * 1) *
        (q.gcd (q / q) : ℝ) * (Real.sqrt n / q))

def Upper (A : Forms) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q],
    ∀ T : ℕ, 2 ≤ T → ∀ m : ℕ, 0 < m →
      bhm (A.H q) T m ≤ C * ((q : ℝ) * T * m) ^ ε * (T : ℝ) ^ 2

theorem third (D : Original.Bases) (A : Forms) (e : Third A) : G14.Third D := by
  intro ε hε
  obtain ⟨H,hH,w⟩ := e ε hε
  refine ⟨H,hH,?_⟩
  intro q _ T hT n hn
  exact (topa_eq (canonical D) A q T hn).trans_le (w q T hT n hn)

theorem upper (D : Original.Bases) (A : Forms) (e : Upper A) : G16.Hol D := by
  intro ε hε
  obtain ⟨C,w⟩ := e ε hε
  refine ⟨C,?_⟩
  intro q hq
  letI : NeZero q := ⟨hq.ne'⟩
  intro T hT n hn
  exact (bhm_eq (canonical D) A q T hn).trans_le (w q T hT n hn)

theorem back (D : Original.Bases) (e : G16.Hol D) : Upper (canonical D) := by
  intro ε hε
  obtain ⟨C,w⟩ := e ε hε
  exact ⟨C,fun q _ => w q (NeZero.pos q)⟩

/-- The point estimates are supplied on bases chosen independently in
the two papers. No transfer of individual Hecke eigenvectors is used. -/
def point : Prop := (∃ D : Original.Bases, G14.First D) ∧ (∃ A : Forms, Third A)
def maa : Prop := ∃ D : Original.Bases, G15.BHM215 D
def holomorphic : Prop := ∃ A : Forms, Upper A

theorem point_on (r : point) (D : Original.Bases) : G14.First D ∧ G14.Third D := by
  obtain ⟨⟨E,t⟩,⟨A,a⟩⟩ := r
  exact (Canon.three E D).1.mp ⟨t,third E A a⟩

theorem maa_on (m : maa) (D : Original.Bases) : G15.BHM215 D := by
  obtain ⟨E,w⟩ := m
  exact (Canon.three E D).2.1.mp w

theorem hol_on (h : holomorphic) (D : Original.Bases) : G16.Hol D := by
  obtain ⟨A,w⟩ := h
  exact upper D A w

#print axioms normalize
#print axioms bhm_eq
#print axioms topa_eq
#print axioms point_on
#print axioms maa_on
#print axioms hol_on
end Exchange
end R18
end GoldbachBelowTwo.Hydra051.Independent
