import PhaseRows61
import Invariant61
import SeedAnalytic60
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace WindowRows61
open Review189 Review161 Projective59 MixedBlock60 PhaseRows61
open Column51 Single49 Axis53 Cut59
variable {q h n : ℕ} [NeZero q] {b : Bool} {f : ℝ → ℂ}
  {X : Type} [Fintype X] {L : ℝ → X → ℂ} {r : ℝ → X → ℤ → ℂ}

/-- The *remaining* standard scalar fields. The invariant unshifted wave is fixed,
not an existentially chosen series, and no invariance field is requested. -/
def RegularRow (q : ℕ) [NeZero q] (t : ℝ) (i : IndexB q × Bool) : Prop :=
  let w := fun z : ℍ => Regular60.E (turnI q i.1) z (spectral (branch i t))
  (∀ z : ℍ, DifferentiableAt ℝ (↑ₕ w) (z : ℂ)) ∧
  ∃ p s : ℂ, Sym150 (1/4+t^2) (std q t i)
    (fun z => w z - dc (rayAlpha (1/4+t^2)) (rayBeta (1/4+t^2)) p s z.im)

theorem of_regular {t : ℝ} {i : IndexB q × Bool} (reg : RegularRow q t i)
    (grow : PosPower (std q t i)) : ContWRow q (1/4+t^2) (std q t i) := by
  obtain ⟨diff,p,s,sym⟩ := reg
  exact ⟨grow,_,p,s,Invariant61.ray (turnI q i.1) (branch i t),diff,sym⟩

/-- There is only one same/opposite-sign trace on the other table. The standard
integrability is a conclusion, never an extra condition on that table. -/
theorem sameWindow {F : Maa} {K : HolData} (base : (table F K).BasisAt q)
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hh : 0 < h) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (regular : ∀ᵐ t : ℝ, 0 < t → ∀ i, RegularRow q t i)
    (growth : ∀ᵐ t : ℝ, 0 < t → ∀ i, PosPower (std q t i))
    (rows : ∀ᵐ t : ℝ, 0 < t → ∀ i, ContWRow q (1/4+t^2) (r t i))
    (neg : ∀ j : ℕ, windowsAgree (marked q L r (Review101.idx true (j+1)))
      (FoldPairs.density q true h (j+1)))
    (hm : Summable (mBook (table F K) q b h n f (realLine false f 0)))
    (hk : b = false → Summable (fun k : Weights b => ∑ i, hBook (table F K) q h n f k.val i))
    (trace : ((∑' i, mBook (table F K) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑' k : Weights b, ∑ i, hBook (table F K) q h n f k.val i)) +
      halfValue (marked q L r (Review101.idx b n)) b f = geom q b h n f) :
    Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) q h n f k.val i)) +
      (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
        FoldPairs.density q b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom q b h n f)) := by
  have both : ∀ᵐ t : ℝ, 0 < t → (∀ i, ContWRow q (1/4+t^2) (r t i)) ∧
      (∀ i, ContWRow q (1/4+t^2) (std q t i)) := by
    filter_upwards [regular,growth,rows] with t hr hg ha ht
    exact ⟨ha ht, fun i => of_regular (hr ht i) (hg ht i)⟩
  have he : halfValue (marked q L r (Review101.idx b n)) b f =
      halfValue (FoldPairs.density q b h n) b f := by
    unfold halfValue
    apply congrArg (fun x : ℂ => (1/(4*Real.pi):ℂ) * x)
    apply integral_congr_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [PhaseRows61.identify hh both neg] with t e ht
    exact congrArg (· * Scalar208.kernel b f t) (e ht b n hn)
  have hi := (Column51.fold_columns (page_of_whole T24)
    (Axis53.recover (Cut59.raw60 grh)) (NeZero.pos q) hh hn b hf hc hs).1
  have tM := hm.hasSum.comp (mc17_nat_top base.discrete)
  have tH : Tendsto (fun j : ℕ => if b then (0:ℂ) else
      ∑ k ∈ below b j, ∑ i, hBook (table F K) q h n f k.val i) atTop
      (𝓝 (if b then (0:ℂ) else ∑' k : Weights b, ∑ i, hBook (table F K) q h n f k.val i)) := by
    cases b
    · exact (hk rfl).hasSum.comp (below_top false)
    · exact tendsto_const_nhds
  rw [← trace,he]
  exact (tM.add tH).add (FoldPairs.window_limit hi)

#print axioms of_regular
#print axioms sameWindow
end WindowRows61
end GoldbachBelowTwo.Hydra051
