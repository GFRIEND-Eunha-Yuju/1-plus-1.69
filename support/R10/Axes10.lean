import G13
import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace Local
attribute [local instance] Incident.fin
set_option maxHeartbeats 600000
open R8
open R8.NoGap (sums)
open R8.E19 (col borel borel_pair waveII match_II)
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}
theorem on_pair (u : Topa24) (v : Page.One) (s : Sieve)
    (D : Article4.Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    AxisAcross q D.F D.K b h n f (incomingDensity (infinityW q) (frickeRows (infinityW q)) b h n) := by
  let t := selected (classical_large (unpack s))
  have bound := P39.bands_of_pascadi39 (P39.frames_of_selected t) (P39.all_bases t)
  obtain ⟨hm,hk⟩ := sums (estimate24 u) bound D.base D.ei D.ew D.hol b hf.1 hf.2.1 hf.2.2 hh hn
  have val := F06.equality u v s D b hh hn hf
  unfold mainValue at val
  refine E05.axis_of_fixed hm.hasSum (F06.mixed (q:=q) (estimate24 u) b hh hn hf) ?_ val
  cases b
  · exact (hk rfl).hasSum
  · rfl

theorem prod [Fintype (Review205.Seeds q)] (u : Topa24) (J : Incident q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Integrable (fun t => FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t *
      Scalar208.kernel b f t) := by
  let e := (Fintype.equivFin (IndexB q)).symm
  obtain ⟨a,ha⟩ := E19.match_II J e
  have hi := (G13.continuous_II u J e b hh hn hf).2.2.1
  have he : (fun t ↦ ∑ j, E19.waveII J b h n f j t) =ᵐ[volume]
      fun t ↦ FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t *
        Scalar208.kernel b f t := by
    filter_upwards [ha,E16.raw_pair_ae e h (Review101.idx b n)] with t hx hy
    rw [hy, FoldPairs.product, Finset.sum_mul]
    rw [← Equiv.sum_comp a]
    exact Finset.sum_congr rfl fun j _ ↦ hx.2 t (by simp) j b h n hh hn f hf
  exact (join_waves hi he).1
theorem axes (u : Topa24) (s : Sieve)
    {q : ℕ} [NeZero q] [Fintype (Review205.Seeds q)] (A : R7.Level q)
    {h : ℕ} (hh : 0 < h) (p : SameAt q A h) :
    AxisMinus A.S.F q h (fun n => FoldPairs.product (rawF q h) (rawF q (Review101.idx true n))) ∧
    AxisPlus A.S.F A.H q h (fun n => FoldPairs.product (rawF q h) (rawF q n)) := by
  constructor
  · intro n hn
    refine ⟨E08.measurable_product hh hn true, ?_⟩
    intro f hf
    exact ⟨_, (E10.summable_of_sieve s u A hh hn hf).hasSum,
      prod u A.J true hh hn hf,(p n hn f hf).1⟩
  · intro n hn f hf
    obtain ⟨hm,hk⟩ := E09.axisPlus_summable u s A hh n hn f hf
    exact ⟨_,_,hm.hasSum,hk.hasSum,prod u A.J false hh hn hf,(p n hn f hf).2⟩

theorem ii_of_same (u : Topa24) (s : Sieve) (p : Same) : II := by
  intro q hq h hh
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨A,v⟩ := p q
  obtain ⟨mi,pl⟩ := axes u s A hh (v h hh)
  exact ⟨A,neg_axis mi (fun j => Eventually.of_forall (infinityCol_rawF q h j)),
    pos_axis pl (fun l _ => Eventually.of_forall (sameII_rawF q h l))⟩

theorem same (D : Original.Bases) (u : Topa24) (v : Page.One) (s : Sieve)
    (w : Original.Identity D) : R8.Same := by
  intro q hq fin
  by_cases he : q = 1
  · subst q
    let A := D.atQ 1
    refine ⟨A,fun _ hh => E20.one_from_mixed A hh ?_⟩
    exact fun b _ hn _ hf => on_pair u v s A.toPair b hh hn hf
  refine ⟨D.atQ q,?_⟩
  intro h hh
  exact (G13.exact_at u (D.atQ q) (D.atQ q).J hh).mp (w q (by have := NeZero.pos q; omega) h hh)

#print axioms same
#print axioms axes
#print axioms ii_of_same
#print axioms on_pair
end Local
end R10
end GoldbachBelowTwo.Hydra051.Independent
