import Peer7
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace D19
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ}

def pair (S : Bare q) (H : HolData) (p : B2.AreaHol q H) : Article4.Pair q :=
  ⟨S.F,H,S.base H,S.exp,B9.expansion_of_fourier
    (fun i => ⟨S.t i,S.eig i,S.right i⟩),B2.hol_of_area p⟩

theorem transfer (J K : Incident q) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hi : ∀ j, Integrable (Page.wave J b h n f j)) :
    (∀ i, Integrable (Page.wave K b h n f i)) ∧
    Page.continuous K b h n f = Page.continuous J b h n f := by
  obtain ⟨e,he⟩ := J.matching
  obtain ⟨d,hd⟩ := K.matching
  have hk (i : K.ι) : Integrable (Page.wave K b h n f i) := by
    apply (hi (e.symm (d i))).congr
    filter_upwards [he (e.symm (d i)),hd i] with t a c
    have hp := Int.natCast_ne_zero.mpr hh.ne'
    rw [Page.wave,Page.wave,(a h hp).1,(a _ (idx_ne b hn)).2,
      (c h hp).1,(c _ (idx_ne b hn)).2,e.apply_symm_apply]
  exact ⟨hk,by rw [Page.swap K b h n f hk,Page.swap J b h n f hi,
    K.axis_eq b hh hn f,J.axis_eq b hh hn f]⟩

theorem summable_wm (u : Topa24) (s : P39.Selected39) (k : Exceptional17)
    (D : Article4.Pair q) (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (Fricke64.wm q D.F b h n f) := by
  have frames := P39.frames_of_selected s
  have bands := P39.bands_of_pascadi39 frames (P39.all_bases s)
  have gap' := gap_frames frames (parameterBound_of_topa15 k)
  exact (TwoRoot75.sums (estimate24 u) bands gap' D.base D.ei D.ew D.hol b
    hf.1 hf.2.1 hf.2.2 hh hn).1

theorem mt (u : Topa24) (s : P39.Selected39) (k : Exceptional17)
    (S : Bare q) {H : HolData} (p : B2.AreaHol q H) (E : Article4.Pair q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (Ordered23.maassPrefix (Sources.wt S b h n f)) atTop
      (𝓝 (∑' i, Fricke64.wm q E.F b h n f i)) := by
  let D := pair S H p
  have hd := (summable_wm u s k D b hh hn hf).hasSum.comp (mc17_nat_top D.base.discrete)
  have he := (summable_wm u s k E b hh hn hf).hasSum.comp (mc17_nat_top E.base.discrete)
  have eq : (∑' i, Fricke64.wm q D.F b h n f i) = ∑' i, Fricke64.wm q E.F b h n f i := by
    apply tendsto_nhds_unique hd
    exact he.congr (fun j : ℕ => maass_cut E D b hh hn f (j : ℝ))
  rw [← eq, show Sources.wt S b h n f = Fricke64.wm q D.F b h n f by
    funext i
    obtain ⟨e₁,e₂⟩ := parameter_eq hf b (S.eig i)
    rw [Sources.wt,e₁,e₂]
    rfl]
  exact Ordered23.maassPrefix_limit (summable_wm u s k D b hh hn hf)

theorem ht (s : P39.Selected39) (S : Bare q) {H : HolData} (p : B2.AreaHol q H)
    (E : Article4.Pair q) (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (Page.Hsum S H b h n f) atTop
      (𝓝 (if b then 0 else ∑' k : Weights false, ∑ i, Fricke64.wk q E.F E.K h n f k.val i)) := by
  have lim := Page.hlimit s S p b hh hn hf
  obtain ⟨a,c⟩ := B7.canonical_IW (B2.hol_of_area p)
  have eq : (∑' k : Weights false, ∑ i, Fricke64.wk q S.F H h n f k.val i) =
      ∑' k : Weights false, ∑ i, Fricke64.wk q E.F E.K h n f k.val i :=
    tsum_congr fun k => hol_block (pair S H p) E hh hn f k
  rw [B7.tsum_eq (B2.hol_of_area p) a c S.F hh hn f,eq] at lim
  exact lim

theorem one_value (u : Topa24) (s : P39.Selected39) (k : Exceptional17)
    (w : Page.One) : Value := by
  intro q hq A b h n hh hn X hx f hf hd hr hi M L hM hL
  obtain ⟨S,H,J,p,v⟩ := w q b h n hh hn X hx f hf hd hr
  obtain ⟨hj,ej⟩ := transfer A.J J b hh hn hi
  let E := pair A.S A.H A.area
  rw [tendsto_nhds_unique hM (mt u s k A.S A.area E b hh hn hf),
      tendsto_nhds_unique hL (ht s A.S A.area E b hh hn hf),← ej]
  exact v (Page.unit J) hj _ _ (mt u s k S p E b hh hn hf) (ht s S p E b hh hn hf)

theorem value_iff_one_no_grh (u : Topa24) (s : Large) (k : First) : Value ↔ Page.One :=
  ⟨one s,one_value u (selected s) (gap s k)⟩

#print axioms transfer
#print axioms mt
#print axioms ht
#print axioms one_value
#print axioms value_iff_one_no_grh
#check value_iff_one_no_grh
#print FoldPairs.test
#print BesselPort214.Ord.T17Paper.Test
#print C18.price
#print C18.Canonical
#print Audit217.StandardGRH
#print spec
#print Review207.Scalar216.theta
#print Review101.idx
end D19
end R7
end GoldbachBelowTwo.Hydra051.Independent
