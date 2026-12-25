import T17Book216

/- T17 p.151: the two discrete series have independent ordinary limits.
   Only the conclusion uses the common prefix of T17Book216. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open Finset Filter Topology GoldbachBelowTwo.V7Port.Spectral
open scoped ContDiff
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
namespace Z216.Fold.Print.T17
variable {z : ℕ} {ι : Type} [Fintype ι]

def OrdinaryTrace (B : Book) (Q : Cusps z ι) (b : Bool) : Prop :=
  ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ v : ℂ, (b = false → Tendsto (Scalar208.kernel false f) (𝓝[>] (0:ℝ)) (𝓝 v)) →
      ∀ h n : ℕ, 0 < h → 0 < n →
        let E := integralPart h n (fun i => Q.left i h)
          (fun i => Q.right i (Review101.idx b n)) b f v
        ∃ M : ℂ, Tendsto (fun r => ∑ j ∈ range r, mBook B z b h n f v j) atTop (𝓝 M) ∧
          (if b then geom z b h n f = M + E else
            ∃ H : ℂ, Tendsto (fun s => ∑ k ∈ below b s, ∑ j, hBook B z h n f k.val j)
              atTop (𝓝 H) ∧ geom z b h n f = M + E + H)

theorem ordinary_trace {B : Book} {Q : Cusps z ι} {b : Bool}
    (ht : OrdinaryTrace B Q b) : TraceAt B Q b := by
  intro f hf hc hs v hv h n hh hn
  obtain ⟨M, hm, hgeom⟩ := ht f hf hc hs v hv h n hh hn
  have hme := hm.add_const (integralPart h n (fun i => Q.left i h)
    (fun i => Q.right i (Review101.idx b n)) b f v)
  unfold OrderedPair
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgeom
    obtain ⟨H, hH, he⟩ := hgeom
    rw [he]
    exact hme.add hH
  · simp only [↓reduceIte] at hgeom
    rw [hgeom]
    exact hme

#check @ordinary_trace
#print axioms ordinary_trace
end Z216.Fold.Print.T17
