import Both8
import E08
import E09
import E10
import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

def SameAt (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)] (A : R7.Level q) (h : ℕ) : Prop :=
  ∀ n:ℕ, 0 < n → ∀ f : ℝ → ℂ, FoldPairs.test f →
   ((∑' i, negK f (spec (A.S.F.ev i)) * (EKBlock.pair A.S.F h 1 (Review101.idx true n) i * EKBlock.factor h n (A.S.F.ev i))) +
    axisVal (FoldPairs.product (rawF q h) (rawF q (Review101.idx true n))) true f = kloostermanSide q 1 1 h (Review101.idx true n) f) ∧
   (geomII q h n f = ((∑' i, EKBlock.pair A.S.F h 1 n i * wII h n f (A.S.F.ev i)) +
       ∑' k : Weights false, massII A.H h n k * holo f k.val) + axisVal (FoldPairs.product (rawF q h) (rawF q n)) false f)

def Same : Prop := ∀ (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)],
  ∃ A : R7.Level q, ∀ h : ℕ, 0 < h → SameAt q A h

theorem axes (u : Topa24) (s : Sieve) (g : R7.GRH)
    {q : ℕ} [NeZero q] [Fintype (Review205.Seeds q)] (A : R7.Level q)
    {h : ℕ} (hh : 0 < h) (p : SameAt q A h) :
    AxisMinus A.S.F q h (fun n => FoldPairs.product (rawF q h) (rawF q (Review101.idx true n))) ∧
    AxisPlus A.S.F A.H q h (fun n => FoldPairs.product (rawF q h) (rawF q n)) := by
  constructor
  · intro n hn
    refine ⟨E08.measurable_product hh hn true, ?_⟩
    intro f hf
    exact ⟨_, (E10.summable_of_sieve s u A hh hn hf).hasSum,
      E08.integrable_product u g hh hn true hf,(p n hn f hf).1⟩
  · intro n hn f hf
    obtain ⟨hm,hk⟩ := E09.axisPlus_summable u s A hh n hn f hf
    exact ⟨_,_,hm.hasSum,hk.hasSum,E08.integrable_product u g hh hn false hf,(p n hn f hf).2⟩

theorem ii_of_same (u : Topa24) (s : Sieve) (g : R7.GRH) (p : Same) : II := by
  intro q hq h hh
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨A,v⟩ := p q
  obtain ⟨mi,pl⟩ := axes u s g A hh (v h hh)
  exact ⟨A,neg_axis mi (fun j => Eventually.of_forall (infinityCol_rawF q h j)),
    pos_axis pl (fun l _ => Eventually.of_forall (sameII_rawF q h l))⟩

#print axioms axes
#print axioms ii_of_same


end R8
end GoldbachBelowTwo.Hydra051.Independent
