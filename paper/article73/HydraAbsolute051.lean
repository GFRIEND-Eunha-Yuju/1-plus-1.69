import HydraContinuum051
import MassS200
import Tail236
/- Absolute integrability on the whole line, before any Kuznetsov identity.
   Neither a spectral list nor a trace identity is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
noncomputable section
open scoped Classical ComplexConjugate ContDiff
open MeasureTheory Filter Topology GoldbachBelowTwo.V7Port.Spectral
open Z216.Fold.Print.T17 Review200.PrintedRaw Audit236 BesselPort214.Ord.T17Paper
open Review208 Scalar208
namespace GoldbachBelowTwo.Hydra051
variable {z h n : ℕ} {b : Bool} {f : ℝ → ℂ} {ι : Type} [Fintype ι]

theorem integrable_seed (hp : Page152) (bm : BM15) (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (b : Bool) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0) :
    ∀ i, Integrable (factor z b h n f i) := by
  obtain ⟨C,hC,u⟩ := bm.printed (show (0:ℝ) < 1/4 by norm_num)
  have hu := (u z h hz hh).bm hh
  have hv := (u z n hz hn).bm hn
  suffices regular b f ∧ ∀ i, Integrable (factor z b h n f i) from this.2
  refine pieces (P := fun g => regular b g ∧ ∀ i, Integrable (factor z b h n g i)) ?_ ?_ hf hc hs
  · intro X hx D g hg
    obtain ⟨G,L,H,_,_,p⟩ := hp.lemma24.uniform_printed D
    have hm := hg.1.continuous.measurable
    have ht : 0 < 2*X := by positivity
    have hk := Axis.moment (Xf:=X) (η:=1/4) ht (Or.inr (by ring)) (by norm_num)
      (by norm_num) hm (((p X hx g hg).sign b).axis hx)
    exact ⟨regular_bump hx hg b,(bm_absolute hz hh hn hC (billK_nn _ _ _ _) ht hm hu hv hk).1⟩
  · intro g k hg hk
    obtain ⟨reg,add⟩ := hg.1.add hk.1
    refine ⟨reg,fun i => ?_⟩
    have eq : factor z b h n (g+k) i = factor z b h n g i + factor z b h n k i := by
      funext t
      simp only [factor,Pi.add_apply,add t,mul_add]
    rw [eq]
    exact (hg.2 i).add (hk.2 i)

/-- No finite truncation or cancellation between different cusps or signs. -/
theorem integrable_whittaker (hp : Page152) (bm : BM15) (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (b : Bool) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (Q : Cusps z ι) (i : ι) :
    Integrable (wTerm h n (fun j => Q.left j h) (fun j => Q.right j (Review101.idx b n)) b f i) := by
  have hu := Q.read_left (show (h:ℤ) ≠ 0 by omega)
  have hv := Q.read_right (idx_ne b hn)
  have hr : ReadsRight Q.J b n (fun j => Q.right j (Review101.idx b n)) := reads_of_signed Q.J hn hv
  rw [Review200.PrintedRaw.term_eq]
  apply (integrable_seed hp bm hz hh hn b hf hc hs (Q.J i)).congr
  filter_upwards [(hu.left hh i).2, hr i] with t hl ht
  rw [prod,← hl,ht]
  rfl

theorem integrable_T17 (hp : Page152) (bm : BM15) (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (b : Bool) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (Q : Cusps z ι) (i : ι) (v : ℂ) :
    Integrable (fun t : ℝ => conj (Q.left i h t) * Q.right i (Review101.idx b n) t *
      ((Real.sqrt ((h:ℝ)*n):ℂ) / Complex.cosh (Real.pi * (t:ℂ))) * transform b f v t) := by
  apply (integrable_whittaker hp bm hz hh hn b hf hc hs Q i).congr
  filter_upwards [Scalar208.off_zero] with t ht
  rw [real_transform b f v (Or.inl ht),wTerm,Complex.ofReal_cosh,Complex.ofReal_mul,mul_div_assoc]

#print axioms integrable_seed
#print axioms integrable_whittaker
#print axioms integrable_T17
end GoldbachBelowTwo.Hydra051
