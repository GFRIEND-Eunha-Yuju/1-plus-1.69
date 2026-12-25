import HydraSpectral051
import JEMSExact234
import ContinuousBookS200
/-! BM15 (3.9), (3.10) and Lemma 1 supply the actual cusp lists.  The
remaining Kuznetsov identity contains no postulated family of cusp charts,
no residues chosen for a test and no concerted cutoff for the two sums. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
namespace GoldbachBelowTwo.Hydra051
open Audit217
variable {z h n : ℕ} {B : Book} {A : Maa} {H : HolData} {μ : Measure ℍ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {b : Bool}

/-- Ordinary limits as in T17, Theorem 2.3, using a specified continuous
term. It does not have to be the one read from the book subsequently used. -/
def Separate23 (B : Book) (z : ℕ) (b : Bool) (E : (ℝ → ℂ) → ℕ → ℕ → ℂ) : Prop :=
  ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ v : ℂ, (b = false → Tendsto (Scalar208.kernel false f) (𝓝[>] (0:ℝ)) (𝓝 v)) →
      ∀ h n : ℕ, 0 < h → 0 < n →
        ∃ M : ℂ, Tendsto (fun r => ∑ j ∈ range r, mBook B z b h n f v j) atTop (𝓝 M) ∧
          (if b then geom z b h n f = M + E f h n else
            ∃ U : ℂ, Tendsto (fun s => ∑ k ∈ below b s, ∑ j, hBook B z h n f k.val j)
              atTop (𝓝 U) ∧ geom z b h n f = M + E f h n + U)

def Orbit23 (B : Book) (z : ℕ) (b : Bool) : Prop :=
  Separate23 B z b (fun f h n => eisPair f z b h n)

/-- No extra assumption on comparison to canonical continuous spectrum. -/
theorem orbit_iff (Q : Cusps z ι) : Orbit23 B z b ↔ OrdinaryTrace B Q b := by
  unfold Orbit23 Separate23 OrdinaryTrace
  constructor
  · intro u f hf hc hs v hv h n hh hn
    simpa only [cross_canonical Q hh hn] using u f hf hc hs v hv h n hh hn
  · intro u f hf hc hs v hv h n hh hn
    simpa only [cross_canonical Q hh hn] using u f hf hc hs v hv h n hh hn

/-- Even the two positive infinity columns can use different enumerations.
The shift/reflection in the right-hand coefficient is not discarded. -/
theorem orbit_positive (hz : 0 < z) (Q : Cusps z ι) (P : Cusps z κ) :
    Orbit23 B z b ↔ Separate23 B z b (fun f h n => integralPart h n (fun i => Q.left i h)
      (shiftedBM Q.J P.J hz b n (fun i => P.left i n)) b f (realLine false f 0)) := by
  have eq (f : ℝ → ℂ) (h n : ℕ) (hh : 0 < h) (hn : 0 < n) :
      integralPart h n (fun i => Q.left i h)
        (shiftedBM Q.J P.J hz b n (fun i => P.left i n)) b f (realLine false f 0) =
        eisPair f z b h n :=
    two_positive hz hh hn (Q.read_left (by exact_mod_cast hh.ne'))
      (P.read_left (by exact_mod_cast hn.ne')) b f _
  unfold Orbit23 Separate23
  constructor <;> intro u f hf hc hs v hv h n hh hn <;>
    simpa only [eq f h n hh hn] using u f hf hc hs v hv h n hh hn

/-- Construct once for a level, not inside the sign or test quantifier. -/
theorem lists_bm (bm : BM15) (hz : 0 < z) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Cusps z ι) := by
  obtain ⟨C,hC⟩ := bm_one_of_journal bm 1 one_pos
  obtain ⟨ι,fi,Q,_⟩ := hC z 1 hz one_pos
  exact ⟨ι,fi,⟨Q⟩⟩

theorem physical_bm (bm : BM15) (hz : 0 < z) (p : Petersson μ z H)
    (ht : ∀ b, Orbit23 (table A H) z b) : Physical23 μ z A := by
  obtain ⟨ι,fi,⟨Q⟩⟩ := lists_bm bm hz
  intro b f hf hc hs h n hh hn
  have tr := ordinary_trace ((orbit_iff Q).mp (ht b))
  exact ⟨H,ι,fi,Q,fun _ => p,tr f hf hc hs _ (fun _ => physical_limit hf hc hs) h n hh hn⟩

def Scalar23 (F : Lists) : Prop := ∀ z : ℕ, ∀ hz : 1 ≤ z, ∀ b, Orbit23 (F z hz).book z b

theorem trace_bm (bm : BM15) (F : Lists) (ht : Scalar23 F) : Trace23 F :=
  fun z hz => physical_bm bm hz (F z hz).holo (ht z hz)

/-- The SAME BM15 is consumed for the estimate and for existence. The numerical
identity in Scalar23 remains an input; this theorem is not a proof of it. -/
theorem integer_continuum (hz : StandardGRH) (hp : Page152) (bm : BM15)
    (he : P26Theorem12) (F : Lists) (l : LowLevels) (o : OrthLevels) (m : BoundM F) (h : BoundH F)
    (g : ExceptionalBound F) (t : Scalar23 F) (s : PositiveSieve F l) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ N = p + r*q ∧
          r^100000000000000 ≤ q^69719243072854) :=
  integer_spectral hz hp (Audit234.jems15_direct bm) he F l o m h g (trace_bm bm F t) s

#check @integer_continuum
#print axioms orbit_positive
#print axioms physical_bm
#print axioms integer_continuum
end GoldbachBelowTwo.Hydra051
