import Trace151
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

variable {q : ℕ} [NeZero q]


open WitnessMove Paper39 Finset
namespace P39
variable {σ : SL2R} {K N : ℝ} {H G : HolData}

/-- Each individual estimate can use a different basis, even after the
cutoffs, chart, sequence and level have been fixed. -/
def Selected39 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ch Cm : ℝ, ∀ q : ℕ, 0 < q → ∀ (w : ℕ) (σ : SL2R),
    Chart q w σ → IsScalingMatrix q σ →
    ∀ K : ℝ, ∀ hK : 1/2 ≤ K, ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
    let R := (K^2 + mu q w * N^(1+ε)) * bandNorm N a ^ 2
    (∃ H : HolData, Petersson (areaAt q) q H ∧
      holSum H (slashCoeff H σ) K N a ≤ Ch * R) ∧
    (∃ (P : Book) (b : P.BasisAt q) (ρ : ℕ → ℤ → ℂ),
      MaassExpansion P σ ρ ∧ maassSum b ρ K hK N a ≤ Cm * R)

omit [NeZero q] in
theorem equal_maass {P D : Book} (b : P.BasisAt q) (e : D.BasisAt q)
    {ρ τ : ℕ → ℤ → ℂ} (s : MaassExpansion P σ ρ) (t : MaassExpansion D σ τ)
    (hK : 1/2 ≤ K) (hN : 1/2 ≤ N) (a : ℕ → ℂ) :
    maassSum b ρ K hK N a = maassSum e τ K hK N a := by
  let B : Book := { P with rho := fun j _ ↦ ρ j }
  let C : Book := { D with rho := fun j _ ↦ τ j }
  have u : AtM B q σ := ⟨⟨b.discrete,b.pos,b.cusp,b.gram,b.span⟩,s⟩
  have v : AtM C q σ := ⟨⟨e.discrete,e.pos,e.cusp,e.gram,e.span⟩,t⟩
  have h : MaassExpansion B σ ρ := s
  have k : MaassExpansion C σ τ := t
  change maassSum u.basis ρ K hK N a = maassSum v.basis τ K hK N a
  rw [maassSum_eq u.basis h hK hN, maassSum_eq v.basis k hK hN,
    Projection.form u K N hN, Projection.form v K N hN,
    scaleM22 u K N hN, scaleM22 v K N hN]
  exact congrArg (fun x : ℝ => 4*x) (u.cap v K N a)

omit [NeZero q] in
theorem equal_hol (p : Petersson (areaAt q) q H) (g : Petersson (areaAt q) q G)
    (hs : IsScalingMatrix q σ) {ψ} (e : HolExpansion H σ ψ)
    (hN : 1/2 ≤ N) (a : ℕ → ℂ) :
    holSum H ψ K N a = holSum G (slashCoeff G σ) K N a := by
  have eq (k : Weights false) (j : Fin (H.dim k.val)) (n : ℕ) (hn : 0 < n) :
      ψ k j n = slashCoeff H σ k j n := by
    let r : ℤ → ℂ := fun m => ψ k j m.toNat / holoScale k.val m.toNat
    have hr : hsums k.val r (slashH σ k.val (H.form k.val j)) := by
      intro w
      refine (e k j w).congr_fun ?_
      intro i
      have hn' : holoScale k.val (i+1) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
      simp only [r, Int.toNat_natCast, div_mul_cancel₀ _ hn']
    have hh := q_unique ((p k).cusp j) hs hr hn
    have hz : holoScale k.val n ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
    simp only [r,Int.toNat_natCast,psiQ] at hh
    exact (div_left_inj₀ hz).mp hh
  let F : Maa := ⟨0,0,0⟩
  trans holSum H (slashCoeff H σ) K N a
  · unfold holSum
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine congrArg (fun v : ℂ => ((k.val-1).factorial : ℝ) / (4*Real.pi)^(k.val-1) * ‖v‖^2) ?_
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [eq k j n (Nat.cast_pos.mp (lt_trans (by linarith : 0 < N) ((dyadic_ends n hN).mp hn).1))]
  · rw [holSum_eq H σ F,holSum_eq G σ F,scaleH22 F H σ K N hN,
      scaleH22 F G σ K N hN]
    exact congrArg (fun x : ℝ => (4*Real.pi)*x) ((p.frame hs F).cap (g.frame hs F) K N a)

theorem all_bases (h : Selected39) : Pascadi39 := by
  intro ε hε
  obtain ⟨x,y,w⟩ := h ε hε
  refine ⟨x,y,?_⟩
  intro q hq l σ c hs K hK N hN a
  obtain ⟨⟨H,p,hH⟩,⟨B,e,τ,t,hB⟩⟩ := w q hq l σ c hs K hK N hN a
  exact ⟨fun _ g _ r => (equal_hol g p hs r hN a).trans_le hH,
    fun _ b _ s => (equal_maass b e s t hK hN a).trans_le hB⟩

#print axioms all_bases
end P39
end GoldbachBelowTwo.Hydra051.Independent
