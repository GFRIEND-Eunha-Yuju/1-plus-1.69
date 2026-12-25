import HydraAbsolute051
import Switch236
/- Transfer a scalar Kuznetsov limit with finite symmetric integrals and
   COMPLETE spectral blocks to the ordinary ordered trace. The trace basis
   may be chosen afresh for each test; it need not be the large sieve basis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ComplexConjugate ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
open Audit236 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
namespace GoldbachBelowTwo.Hydra051
variable {z h n : ℕ} {B D : Book} {A U : Maa} {H K : HolData} {μ : Measure ℍ}
  {ι : Type} [Fintype ι] {b : Bool} {v : ℂ} {f : ℝ → ℂ} {C G δ : ℝ}

def boxE (Q : Cusps z ι) (b : Bool) (f : ℝ → ℂ) (v : ℂ) (h n r : ℕ) : ℂ :=
  ∑ i, (1/(4*Real.pi):ℂ) * ∫ t in -(r:ℝ)..(r:ℝ), conj (Q.left i h t) *
    Q.right i (Review101.idx b n) t * ((Real.sqrt ((h:ℝ)*n):ℂ) / Complex.cosh (Real.pi * (t:ℂ))) *
    transform b f v t

theorem boxE_limit (hp : Page152) (bm : BM15) (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (b : Bool) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (Q : Cusps z ι) (v : ℂ) : Tendsto (boxE Q b f v h n) atTop
      (𝓝 (integralPart h n (fun i => Q.left i h) (fun i => Q.right i (Review101.idx b n)) b f v)) := by
  have hr : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  unfold boxE integralPart
  exact tendsto_finsetSum _ fun i _ => (intervalIntegral_tendsto_integral
    (integrable_T17 hp bm hz hh hn b hf hc hs Q i v) (tendsto_neg_atTop_atBot.comp hr) hr).const_mul _

/-- The Maaß block includes every member of each eigenvalue fibre, including
    all exceptional rows. The holomorphic cutoff is by even weight. -/
def boxRHS (d : B.Discrete) (Q : Cusps z ι) (b : Bool) (f : ℝ → ℂ) (v : ℂ) (h n r : ℕ) : ℂ :=
  let M := ∑ i ∈ caps d 1 r, mBook B z b h n f v i
  let E := boxE Q b f v h n r
  if b then M + E else M + E + ∑ k ∈ below b r, ∑ j, hBook B z h n f k.val j

theorem box_ordered (hp : Page152) (bm : BM15) (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (u : TwoM D z) (s : Tests17 u.left.basis.discrete z C G δ) (w : TwoM B z) (Q : Cusps z ι)
    (e : Tendsto (boxRHS w.left.basis.discrete Q b f v h n) atTop (𝓝 (geom z b h n f))) :
    OrderedPair B Q b f v h n := by
  have a := ((annulus_of_lemma24 hp.lemma24).cover b hf hc hs).2
  have ha := w.absolute u s.m26L (s.m26R b) a hh hn v
  have hm := ha.hasSum.tendsto_sum_nat.sub (ha.hasSum.comp (caps_top w.left.basis.discrete one_pos))
  rw [sub_self] at hm
  let E := integralPart h n (fun i => Q.left i h) (fun i => Q.right i (Review101.idx b n)) b f v
  have e0 : Tendsto (fun _ : ℕ => E) atTop (𝓝 E) := tendsto_const_nhds
  have he := e0.sub (boxE_limit hp bm hz hh hn b hf hc hs Q v)
  rw [sub_self] at he
  have total := (hm.add he).add e
  rw [zero_add,zero_add] at total
  refine total.congr' (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply,boxRHS,prefixRHS,E]
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> abel

/-- One numerical identity per test. No component limits, no choice of
    central value, no simultaneous agreement of trace and sieve bases. -/
def Finite23 (μ : Measure ℍ) (z : ℕ) : Prop :=
  ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ h n : ℕ, 0 < h → 0 < n →
      ∃ (U : Maa) (K : HolData) (ι : Type) (_ : Fintype ι) (Q : Cusps z ι)
        (w : TwoM (table U K) z), (b = false → Petersson μ z K) ∧
          Tendsto (boxRHS w.left.basis.discrete Q b f (realLine false f 0) h n)
            atTop (𝓝 (geom z b h n f))

theorem Finite23.physical (hp : Page152) (bm : BM15) (hz : 0 < z)
    (u : TwoM (table A H) z) (s : Tests17 u.left.basis.discrete z C G δ)
    (p : Petersson μ z H) (t : Finite23 μ z) : Physical23 μ z A := by
  intro b f hf hc hs h n hh hn
  obtain ⟨U,K,ι,fi,Q,w,q,e⟩ := t b f hf hc hs h n hh hn
  have hw := box_ordered hp bm hz hh hn hf hc hs u s w Q e
  exact ⟨H,ι,fi,Q,fun _ => p,u.ordered w p q hz s
    (((annulus_of_lemma24 hp.lemma24).cover b hf hc hs).2) hh hn hw⟩

#print axioms boxE_limit
#print axioms box_ordered
#print axioms Finite23.physical
end GoldbachBelowTwo.Hydra051
