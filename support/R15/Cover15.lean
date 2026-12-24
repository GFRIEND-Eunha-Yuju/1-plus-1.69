import High15
import L16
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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Ranges
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open WitnessMove Paper39 P39
variable (D : Original.Bases)

theorem restore_point (s : Rotate.Infinity D) (r : Midpoint D)
    (u : SmallM D) (v : SmallH D) : Original.Point D := by
  intro ε he
  obtain ⟨C,hC,hi⟩ := high_bound D s he
  obtain ⟨A,B,hA,hB,mid⟩ := r ε he
  obtain ⟨U,hU,loM⟩ := u ε he
  obtain ⟨V,hV,loH⟩ := v ε he
  refine ⟨max (3/8*C) (max A U),max (3/(8*Real.pi)*C) (max B V),?_⟩
  intro q _ _level N hN n hn
  obtain ⟨tt,_,_⟩ := base_nonneg q N n ε
  change M D q N n ≤ max _ (max A U) * T q N n ε ∧ H D q N n ≤ max _ (max B V) * T q N n ε
  by_cases w : high q N n ε
  · obtain ⟨a,b⟩ := hi q N hN n hn w
    exact ⟨a.trans (mul_le_mul (le_max_left _ _) (tower q N n ε) (by positivity)
      (le_max_of_le_right (le_max_of_le_left hA))),
      b.trans (mul_le_mul (le_max_left _ _) (tower q N n ε) (by positivity)
      (le_max_of_le_right (le_max_of_le_left hB)))⟩
  obtain ⟨f,g⟩ := mid q N hN n hn w
  constructor
  · rcases le_or_gt (m q n) (p q N) with t | t
    · exact (f t).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_left _ _)) tt)
    exact (loM q N hN n hn t).trans (mul_le_mul
      (le_max_of_le_right (le_max_right _ _)) (cost_m (NeZero.pos q) hn hN he t.le)
      (base_nonneg q N n ε).2.1 (le_max_of_le_right (le_max_of_le_right hU)))
  · by_cases h2 : 2 ≤ N
    · rcases le_or_gt (h q n) (p q N) with t | t
      · exact (g h2 t).trans (mul_le_mul_of_nonneg_right
          (le_max_of_le_right (le_max_left _ _)) tt)
      exact (loH q N h2 n hn t).trans (mul_le_mul
        (le_max_of_le_right (le_max_right _ _)) (cost_h (NeZero.pos q) hn hN he t.le)
        (base_nonneg q N n ε).2.2 (le_max_of_le_right (le_max_of_le_right hV)))
    have n1 : N = 1 := by omega
    rw [n1,hol_zero]
    exact mul_nonneg (le_max_of_le_right (le_max_of_le_left hB)) (base_nonneg q 1 n ε).1

theorem restore_m (r : Original.Point D) (u : SmallM D) : G15.BHM215 D := by
  apply (G15.bhm215_iff D).mpr
  apply L16.maass_of_maassNat D
  intro ε he
  obtain ⟨A,_,pt⟩ := r ε he
  obtain ⟨U,hU,low⟩ := u ε he
  let C := max U (|A| * 2)
  refine ⟨C,?_⟩
  intro q _ N hN n hn
  change M D q N n ≤ C * _ * _ * _
  rw [mul_assoc C, mul_assoc C]
  have bm := (base_nonneg q N n ε).2.1
  rcases lt_or_ge (p q N) (m q n) with d|d
  · exact (low q N hN n hn d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) bm)
  calc
    M D q N n ≤ A * T q N n ε := (pt q N hN n hn).1
    _ ≤ |A| * (2 * BM q N n ε) := mul_le_mul (le_abs_self A)
      (price_m (NeZero.pos q) hn hN he d) (base_nonneg q N n ε).1 (abs_nonneg A)
    _ ≤ C * BM q N n ε := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) bm

theorem restore_h (r : Original.Point D) (v : SmallH D) : G16.Hol D := by
  apply (G16.hol_iff D).mpr
  intro ε he
  obtain ⟨_,B,pt⟩ := r ε he
  obtain ⟨V,hV,low⟩ := v ε he
  let C := max V (|B| * 2)
  refine ⟨4*Real.pi*C,?_⟩
  intro q hq
  let _ : NeZero q := ⟨hq.ne'⟩
  intro N hN n hn
  have n1 : 1 ≤ N := by omega
  have bh := (base_nonneg q N n ε).2.2
  change B5.qMoment (D.atQ q).H N n ≤ 4*Real.pi*C * _ * _
  rw [hol_scale D hn,mul_assoc (4*Real.pi*C),mul_assoc (4*Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*Real.pi)
  rcases lt_or_ge (p q N) (h q n) with d|d
  · exact (low q N hN n hn d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) bh)
  calc
    H D q N n ≤ B * T q N n ε := (pt q N n1 n hn).2
    _ ≤ |B| * (2 * BH q N n ε) := mul_le_mul (le_abs_self B)
      (price_h hq hn n1 he d) (base_nonneg q N n ε).1 (abs_nonneg B)
    _ ≤ C * BH q N n ε := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) bh

theorem iff_all (s : Rotate.Infinity D) :
    ((G14.First D ∧ G14.Third D) ∧ G15.BHM215 D ∧ G16.Hol D) ↔
    (Midpoint D ∧ SmallM D ∧ SmallH D) := by
  refine ⟨fun ⟨r,u,v⟩ => ⟨cut_mid D r,cut_m D u,cut_h D v⟩, ?_⟩
  rintro ⟨r,u,v⟩
  have t := restore_point D s r u v
  exact ⟨(G14.point_iff D).mpr t,restore_m D t u,restore_h D t v⟩

#print axioms restore_point
#print axioms restore_m
#print axioms restore_h
#print axioms iff_all
end Ranges
end R15
end GoldbachBelowTwo.Hydra051.Independent
