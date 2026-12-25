import HydraLocal051
import BMOff39
/-! Transfer each of the two ordinary limits, not a trace carrying a cusp list.
Recover the actual pair using two independent positive infinity projections. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
namespace GoldbachBelowTwo.Hydra051.Column51
variable {z h n : ℕ} {b : Bool} {f : ℝ → ℂ} {v L : ℂ}

/-- The positive diagonal price on independently chosen single columns. -/
def Columns : Prop := ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
  ∀ q : ℕ, 0 < q → ∀ m : ℕ, 0 < m → BMAt C e q m

theorem switch_series {A U : Maa} {H K : HolData} {C D δ : ℝ}
    (u : TwoM (table A H) z) (w : TwoM (table U K) z)
    (p : Petersson (areaAt z) z H) (q : b = false → Petersson (areaAt z) z K)
    (hz : 0 < z) (s : Tests17 u.left.basis.discrete z C D δ) (a : RealTail b f)
    (hh : 0 < h) (hn : 0 < n) (e : Series151 (table U K) z b f v h n L) :
    Series151 (table A H) z b f v h n L := by
  obtain ⟨M,hm,eq⟩ := e
  have t := (u.prefix w u s.m26L (s.m26R b) a hh hn v).add hm
  simp only [zero_add,sub_add_cancel] at t
  refine ⟨M,t,?_⟩
  cases b
  · simp only [Bool.false_eq_true,ite_false] at eq ⊢
    obtain ⟨V,hv,he⟩ := eq
    refine ⟨V,hv.congr' (Eventually.of_forall fun r => ?_),he⟩
    exact sum_congr rfl fun k _ => (p.block (q rfl) hz U k hh hn f).symm
  · exact eq

theorem pair_of_series {A : ℕ → Page} (bm : Columns) (hz : 0 < z)
    (hh : 0 < h) (hn : 0 < n) (hv : atZero (rows A b) f z v)
    (hm : Summable (mTerm (rows A b) z h n f v)) (hk : Summable (hTerm (rows A b) z h n f))
    (e : Series151 (A z).list z b f v h n (geom z b h n f)) :
    KuzAt z b h n f (Geo208.Grid.geomPair f z b h n) ((rows A b).two f z h n) := by
  obtain ⟨_,_,cols⟩ := bm 1 one_pos
  obtain ⟨ι,fi,J,u,hu,_⟩ := cols z hz h hh
  obtain ⟨κ,fj,K,w,hw,_⟩ := cols z hz n hn
  have hr := (Review200.PrintedRaw.rebase (J:=J) hw).right hz b
  refine ⟨ι,fi,J,u,_,hu,hr,?_⟩
  rw [← geom_eq,← discrete_eq hv,← eis_eq_integral J hh hn hu hr]
  obtain ⟨M,m,eq⟩ := e
  rw [tendsto_nhds_unique m (tendM hm)] at eq
  cases b
  · simp only [Bool.false_eq_true,ite_false] at eq
    obtain ⟨V,t,ev⟩ := eq
    rw [ev,tendsto_nhds_unique t (tendH hk),add_right_comm]
  · simp only [ite_true] at eq
    rw [minus_hol,add_zero,eq]

theorem for_bump {A : Maa} {H : HolData} {C D δ X R : ℝ}
    (hp : Page152) (hz : 0 < z) (u : TwoM (table A H) z)
    (s : Tests17 u.left.basis.discrete z C D δ) (p : Petersson (areaAt z) z H)
    (tr : Kuznetsov151) (hx : 0 < X) (hf : BesselBumpClass R X f) (hh : 0 < h) (hn : 0 < n) :
    Series151 (table A H) z b f (value0 X f) h n (geom z b h n f) := by
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hf.2.1
  have hs : tsupport f ⊆ Set.Ioi 0 := fun _ h => hx.trans_le (closure_minimal hf.2.1 isClosed_Icc h).1
  obtain ⟨_,S,hS,hL⟩ := geom_finite (b:=b) (h:=h) (n:=n) hz hc hs
  obtain ⟨U,K,w,q,e⟩ := tr z hz b f hf.1 hc hs h n hh hn S hS
  rw [← hL,actual_zero hx hf] at e
  exact switch_series u w p q hz s ((annulus_of_lemma24 hp.lemma24).cover b hf.1 hc hs).2 hh hn e

#print axioms switch_series
#print axioms pair_of_series
#print axioms for_bump
end GoldbachBelowTwo.Hydra051.Column51
