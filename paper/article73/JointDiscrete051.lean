import HydraBHM051
import GapMatch051
/-! One joint limit of the two discrete terms, on any test-dependent
exhaustion of the Maaß indices.  No enumeration of continuous sources,
finite-height integration, or independent limit of either series is input. -/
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
open Audit217 Satake Window Paper39
variable {z h n : ℕ} {B D : Book} {b : Bool} {f : ℝ → ℂ} {C δ : ℝ} {v L : ℂ}

/-- An exhaustion here need not be monotone or consist of complete eigenspaces.
    All rows of a given holomorphic weight are always included together. -/
def JointDiscrete (B : Book) (z : ℕ) (b : Bool) (f : ℝ → ℂ) (v : ℂ) (h n : ℕ) (L : ℂ) : Prop :=
  ∃ s : ℕ → Finset ℕ, Tendsto s atTop atTop ∧
    Tendsto (fun j => (∑ i ∈ s j, mBook B z b h n f v i) +
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook B z h n f k.val i))
        atTop (𝓝 (L - eisPair f z b h n))

/-- Only a scalar formula, with the standard continuous pairing. -/
def Paired151 : Prop := ∀ z : ℕ, 1 ≤ z → ∀ b : Bool, ∀ f : ℝ → ℂ,
    ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ h n : ℕ, 0 < h → 0 < n → ∃ (U : Maa) (K : HolData),
      TwoM (table U K) z ∧ (b = false → Petersson (areaAt z) z K) ∧
      JointDiscrete (table U K) z b f (realLine false f 0) h n (geom z b h n f)

/-- The absolute Maaß estimate is proved using the four-band input, not
    imported as an additional convergence assumption. -/
theorem Series151.of_discrete (hp : Page152) (hh : 0 < h) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (u : TwoM D z) (w : TwoM B z)
    (l : Band26 (mc17 u.left.basis.discrete) (mW D) (rm17 D 1 false) z z C δ)
    (r : Band26 (mc17 u.left.basis.discrete) (mW D) (rm17 D (sigmaCusp z 1) b) z 1 C δ)
    (joint : JointDiscrete B z b f v h n L) : Series151 B z b f v h n L := by
  obtain ⟨s,ht,e⟩ := joint
  have a := ((annulus_of_lemma24 hp.lemma24).cover b hf hc hs).2
  have ha := w.absolute u l r a hh hn v
  have hm := ha.hasSum.comp ht
  refine ⟨_,ha.hasSum.tendsto_sum_nat,?_⟩
  cases b
  · simp only [Bool.false_eq_true,ite_false] at e ⊢
    have hd := e.sub hm
    refine ⟨_,hd.congr' (Eventually.of_forall fun j => ?_),?_⟩
    · simp only [Function.comp_apply]; abel
    · abel
  · simp only [ite_true,add_zero] at e ⊢
    exact sub_eq_iff_eq_add.mp (tendsto_nhds_unique e hm)

/-- Reverse implication for a fixed table, independent of all analytic bounds.
    This is NOT used to supply the input to the forward proof. -/
theorem Series151.discrete (o : Series151 B z b f v h n L) : JointDiscrete B z b f v h n L := by
  obtain ⟨M,hm,he⟩ := o
  refine ⟨range,tendsto_finset_range,?_⟩
  cases b
  · simp only [Bool.false_eq_true,ite_false] at he ⊢
    obtain ⟨V,hV,hL⟩ := he
    rw [show L - eisPair f z false h n = M + V by rw [hL]; abel]
    exact hm.add hV
  · simp only [ite_true,add_zero] at he ⊢
    rw [he,add_sub_cancel_right]; exact hm

namespace Paired151
variable (t : Paired151) (hz : 1 ≤ z)

/-- This is precisely the existential proposition used by Kuznetsov151.source,
not a second assumption on the choice of spectral tables. -/
theorem frames (t : Paired151) (hz : 1 ≤ z) : ∃ U K, TwoM (table U K) z ∧ Petersson (areaAt z) z K := by
  have hs : tsupport (0 : ℝ → ℂ) ⊆ Set.Ioi 0 := by simp [tsupport]
  have hc : HasCompactSupport (0 : ℝ → ℂ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1:ℝ)) (b:=8))
    simp
  obtain ⟨U,K,w,p,_⟩ := t z hz false 0 contDiff_const hc hs 1 1 one_pos one_pos
  exact ⟨U,K,w,p rfl⟩

def preM := (t.frames hz).choose
def preH := (t.frames hz).choose_spec.choose
def preBook := table (t.preM hz) (t.preH hz)

theorem both : TwoM (t.preBook hz) z := (t.frames hz).choose_spec.choose_spec.1

def Bands : Prop := ∀ d : ℝ, 0 < d → ∃ c : ℝ, ∀ q : ℕ, ∀ hq : 1 ≤ q, ∀ σ : SL2R,
  σ = 1 ∨ σ = sigmaCusp q 1 →
  let A := t.preBook hq
  Band (mc17 (t.both hq).left.basis.discrete) (mW A) (fun i n => A.rho i σ n) q |c| d ∧
  Band (hc17 A) (holWeight A) (holColumn (t.preM hq) (t.preH hq) σ) q |c| d

/-- No identification of the trace basis with the large sieve basis. -/
theorem recover (hp : Page152)
    (me : ∀ q : ℕ, 1 ≤ q → ∃ F : Family, PeterssonONB q F ∧
      (∀ i, ∃ a, GoodEigen 0 q (F.form i) a) ∧ (∀ i, 975/4096 ≤ F.ev i))
    (bands : t.Bands) : Kuznetsov151 := by
  obtain ⟨c,H⟩ := bands 1 one_pos
  intro q hq b f hf hc hs h n hh hn S hS
  obtain ⟨U,K,w,p,e⟩ := t q hq b f hf hc hs h n hh hn
  have u := t.both hq
  have hb := u.left.basis
  have ml := (H q hq 1 (Or.inl rfl)).1
  have mr := (H q hq (sigmaCusp q 1) (Or.inr rfl)).1
  have l := Window.toBand (Paper39.maass one_pos hb ml) hq (Or.inl rfl) one_pos
  have r := Window.toBand (Paper39.maass one_pos hb mr) hq (Or.inr rfl) one_pos
  have rs : Band26 (mc17 hb.discrete) (mW (t.preBook hq))
      (rm17 (t.preBook hq) (sigmaCusp q 1) b) q 1 |Window.enlarge 1 c| 1 := by
    cases b
    · exact r
    obtain ⟨F,onb,_,g⟩ := me q hq
    let page := from25 hb.discrete (bound150_iff.mp (bound150_of_onb hb onb g))
    have hw : RightW (t.preBook hq) q := by
      intro i x
      exact ((wseries_iff (B:=t.preBook hq) (i:=i) _).mpr (u.right.read i) x).tsum_eq.symm
    exact negative_band (p:=page) hq hb hw r
  refine ⟨U,K,w,p,?_⟩
  have e' := Series151.of_discrete hp hh hn hf hc hs u w l rs e
  rw [show geom q b h n f = ∑ γ ∈ S, atMod q b h n f γ from tsum_eq_sum hS] at e'
  exact e'

end Paired151
#print axioms Series151.of_discrete
#print axioms Paired151.recover
end GoldbachBelowTwo.Hydra051
