import EndExcess051
/-! Specialize P (Lemma 3.9; Theorem 1.2, Remark 1.4) to the two genuine
frames obtained from the trace hypothesis. Numerical published inequalities
stay visible arguments. No exceptional gap or eigenbasis is used in this step. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 130000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint theta)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051.Transfer37
open Paper39 WitnessMove
variable {q : ℕ} {N : ℝ} {B : Book} {D : Family}

/-- Maximum in Remark 1.4. The empty set contributes exponent zero. -/
def topTheta (D : Family) : ℝ :=
  if h : D.E.Nonempty then D.E.sup' h (fun i => theta (D.ev i)) else 0

theorem loss_at_endpoint (hp : ∀ i, 0 < D.ev i) (hq : 1 ≤ q) (hn : 1/2 ≤ N) :
    (1 + endpoint q N / endpoint q N) ^ (2 * topTheta D) ≤ 2 := by
  have hE : 0 < endpoint q N := one_pos.trans_le (le_max_left _ _)
  have hθ : topTheta D ≤ 1/2 := by
    unfold topTheta
    split
    · refine Finset.sup'_le _ _ fun i _ => ?_
      apply Real.sqrt_le_iff.mpr
      constructor <;> linarith [hp i]
    · norm_num
  rw [div_self hE.ne',show (1:ℝ)+1 = 2 by norm_num]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : 2 * topTheta D ≤ 1)).trans_eq (Real.rpow_one _)

/-- A finite-vector form of the actual spectral quadratic form, without
any ambient coefficients outside the dyadic band. -/
def finiteForm {ι : Type} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ → ℂ)
    {M : ℝ} (a : Vector12 M) : ℝ :=
  ∑ i ∈ S, w i * ‖∑ n : ↥(band12 M), a n * x i n.val‖^2

theorem restrictForm {ι : Type} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ → ℂ)
    (hn : 1/2 ≤ N) (a : ℕ → ℂ) :
    finiteForm S w x (restrict12 N a) = form22 S w x N a := by
  refine sum_congr rfl fun i _ => ?_
  have e := restrict12_sum hn a (fun n => x i n.toNat)
  simp only [Int.toNat_natCast] at e
  rw [e]

section
variable (frames : ∀ q : ℕ, 1 ≤ q → ∃ (F : Maa) (K : HolData),
    (table F K).BasisAt q ∧ Expansion F 1 ∧ Expansion F (sigmaCusp q 1) ∧
    Petersson (areaAt q) q K)
include frames

/-- P Lemma 3.9: only the two discrete inequalities. The use of the two
frames below does not require any spectral estimates in the trace hypothesis. -/
theorem regular
    (P39 : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ → Petersson (areaAt q) q K →
      ∀ T : ℝ, 1/2 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (holColumn F K σ) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => D.rho i σ n) a ≤ R) : Local39 := by
  intro d hd
  obtain ⟨C,hc,h⟩ := P39 d hd
  refine ⟨C,?_⟩
  intro z hz σ hs T ht M hm a
  obtain ⟨F,K,hb,hl,hr,hk⟩ := frames z hz
  have he : Expansion F σ := by rcases hs with rfl|rfl <;> assumption
  have g : AtM (table F K) z σ := ⟨hb,fun i => he.read (hb.pos i) K⟩
  obtain ⟨ho,ma⟩ := h z hz σ hs F K hb he hk T (by linarith) M hm (restrict12 M a)
  rw [restrictForm _ _ _ hm,restrict12_norm hm,l2sq,inv_mul_eq_div] at ma ho
  simp only [abs_of_pos hc]
  exact ⟨⟨_,g,ma⟩,⟨F,K,hk,ho⟩⟩

/-- P Remark 1.4: the factor 2 and projection conversion are proved here.
Unlike OneCut, the input supplies neither a basis nor projected coefficients. -/
theorem exceptional
    (P14 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 0 < X → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∀ q : ℕ, 1 ≤ q → CuspOne q → ∀ D : Family, PeterssonONB q D →
      ∀ r : ℕ → ℤ → ℂ, SeriesDI q D r →
      lhs D r X a ≤ C * ((q:ℝ)*N)^ε * (1+X/endpoint q N)^(2*topTheta D) *
                      (1+N/q) * ‖a‖^2) : Cut34.OneCut := by
  intro e he
  obtain ⟨C,hc,h⟩ := P14 e he
  refine ⟨2*C, by positivity, ?_⟩
  intro z hz M hm a
  obtain ⟨F,K,hb,_,hr,_⟩ := frames z hz
  let B := table F K
  have g : AtM B z (sigmaCusp z 1) := ⟨hb,fun i => hr.read (hb.pos i) K⟩
  have ho := hb.canonical.full_onb hb.full
  have hs := series_of_right hb (show B.Right z from fun i _ => (g.read i).faithful)
  have hp : 0 < endpoint z M := one_pos.trans_le (le_max_left _ _)
  have H := h _ hp M hm a z hz (cusp_one hz) _ ho _ hs
  have hl := loss_at_endpoint hb.full.pos hz hm
  have hM : 0 < M := by linarith
  refine ⟨B,hb,?_⟩
  rw [← Cut34.mass hz hb ho hs hm a]
  refine H.trans ?_
  calc
    _ ≤ C * ((z:ℝ)*M)^e * 2 * (1+M/z) * ‖a‖^2 := by gcongr
    _ = _ := by ring
end
#print axioms loss_at_endpoint
#print axioms restrictForm
#print axioms regular
#print axioms exceptional
end GoldbachBelowTwo.Hydra051.Transfer37
