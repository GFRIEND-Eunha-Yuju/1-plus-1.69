import HydraJoint051
import HydraGeometry051
/- A reading of T17 §2.3, Theorem 2.3 with the two ordinary series
   summed separately. In particular no list of Eisenstein representatives,
   no sInf, no subtraction of divergent series and no simultaneous truncation
   is assumed. This file does not prove the cited trace identity. -/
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
namespace GoldbachBelowTwo.Hydra051
open Audit217
variable {z h n : ℕ} {B D : Book} {b : Bool} {f : ℝ → ℂ} {C G δ : ℝ} {v : ℂ}

/-- T17 p.150, exceptional parameters only, with the printed sign. -/
def Exceptional150 : Prop := ∀ z : ℕ, 0 < z → ∀ ev : ℝ, 0 < ev → ev < 1/4 →
  ∀ u, IsMaassCuspForm z (spec ev) u → u ≠ 0 → (Complex.I * spec ev).re ≤ 7/64

theorem gap_of_exceptional (ks : Exceptional150) (s : Independent areaAt) : GapAll := by
  intro z hz
  obtain ⟨_,hl⟩ := s.ml 1 one_pos
  obtain ⟨U,g⟩ := (hl z hz).source
  apply (first_floor g.basis).mp
  exact fun i he => ks z hz (U.ev i) (g.basis.pos i) he _ (g.basis.cusp i) (g.basis.nz i)

/-- Ordinary scalar equation with full weight blocks.  The order in the
    Maaß sum can be the original order of the cited paper. -/
def Series151 (B : Book) (z : ℕ) (b : Bool) (f : ℝ → ℂ) (v : ℂ) (h n : ℕ) (L : ℂ) : Prop :=
  ∃ M : ℂ, Tendsto (fun r => ∑ j ∈ range r, mBook B z b h n f v j) atTop (𝓝 M) ∧
    (if b then L = M + eisPair f z b h n else
      ∃ V : ℂ, Tendsto (fun r => ∑ k ∈ below b r, ∑ j, hBook B z h n f k.val j)
        atTop (𝓝 V) ∧ L = M + eisPair f z b h n + V)

/-- Use the ordinary finite sum over any set containing all possible
    nonzero summands. No analytic assertion is requested for its support. -/
def Kuznetsov151 : Prop := ∀ z : ℕ, 0 < z → ∀ b : Bool, ∀ f : ℝ → ℂ,
  ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
  ∀ h n : ℕ, 0 < h → 0 < n → ∀ S : Finset (modulusSet z 1 (sigmaCusp z 1)),
  (∀ γ : modulusSet z 1 (sigmaCusp z 1), γ ∉ S → atMod z b h n f γ = 0) →
  ∃ (U : Maa) (K : HolData), TwoM (table U K) z ∧ (b = false → Petersson (areaAt z) z K) ∧
    Series151 (table U K) z b f (realLine false f 0) h n (∑ γ ∈ S, atMod z b h n f γ)

theorem Series151.box (hp : Page152) (bm : BM15) (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (u : TwoM D z) (s : Tests17 u.left.basis.discrete z C G δ) (w : TwoM B z)
    {ι : Type} [Fintype ι] (Q : Cusps z ι) {L : ℂ} (e : Series151 B z b f v h n L) :
    Tendsto (boxRHS w.left.basis.discrete Q b f v h n) atTop (𝓝 L) := by
  obtain ⟨M,hm,eq⟩ := e
  have a := ((annulus_of_lemma24 hp.lemma24).cover b hf hc hs).2
  have ha := w.absolute u s.m26L (s.m26R b) a hh hn v
  have he := boxE_limit hp bm hz hh hn b hf hc hs Q v
  rw [cross_canonical Q hh hn] at he
  have cap := ha.hasSum.comp (caps_top w.left.basis.discrete one_pos)
  rw [tendsto_nhds_unique ha.hasSum.tendsto_sum_nat hm] at cap
  have sum := cap.add he
  cases b
  · simp only [Bool.false_eq_true,ite_false] at eq
    obtain ⟨V,hv,hL⟩ := eq
    rw [hL]; exact sum.add hv
  · simp only [ite_true] at eq
    rw [eq]; exact sum

theorem trace_of_print (hp : Page152) (bm : BM15) (ma : MaassExist) (ho : HoloExist)
    (gap : GapAll) (tr : Kuznetsov151) (s : Independent areaAt) : TraceAll := by
  obtain ⟨C,G,pages⟩ := s.pages (δ:=1) one_pos
  intro z hz
  obtain ⟨D,hD,m⟩ := ma z hz
  obtain ⟨H,p,k⟩ := ho z hz
  let A := projected D.ev D.form
  have u : Actual (table A H) z := rebase_rows s hz hD m p k
  have page := pages z hz A H p u ((arch_first u.basis).mpr (gap z hz))
  have tests : Tests17 u.basis.discrete z C G 1 :=
    ⟨page.m27,page.m26L,page.m26R,page.h27,page.h26L,page.h26R⟩
  obtain ⟨ι,fi,⟨Q⟩⟩ := lists_bm bm hz
  intro b f hf hc hs h n hh hn
  obtain ⟨_,S,hS,hL⟩ := geom_finite (b:=b) (h:=h) (n:=n) hz hc hs
  obtain ⟨U,K,w,q,e⟩ := tr z hz b f hf hc hs h n hh hn S hS
  refine ⟨U,K,ι,fi,Q,w,q,?_⟩
  rw [hL]
  exact e.box hp bm hz hh hn hf hc hs u.both tests w Q

theorem integer_print (grh : StandardGRH) (hp : Page152) (bm : BM15) (he : P26Theorem12)
    (ma : MaassExist) (ho : HoloExist) (ks : Exceptional150) (tr : Kuznetsov151)
    (s : Independent areaAt) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ N = p + r*q ∧
          r^100000000000000 ≤ q^69719243072854) := by
  have g := gap_of_exceptional ks s
  exact integer_joint grh hp bm he ma ho g (trace_of_print hp bm ma ho g tr s) s

#check @integer_print
#print axioms gap_of_exceptional
#print axioms Series151.box
#print axioms trace_of_print
#print axioms integer_print
end GoldbachBelowTwo.Hydra051
