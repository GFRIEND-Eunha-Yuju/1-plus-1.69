import ActualCosets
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

open Projective59 SeriesBridge
open WitnessMove Paper39 Finset

/- Pascadi, Forum Math. Pi 14 (2026), e8, pp. 10–18.
   The two discrete sums only. DI, Invent. Math. 70 (1982), p. 226 (1.15)
   fixes the frequency of the exponential for the Maaß expansion. -/
namespace P39
variable {q w : ℕ} {σ : SL2R} {P : Book} {H : HolData} {K N : ℝ}

/-- The closed spectral window works down to the exact endpoint K = 1/2.
    In the exceptional range use positivity alone, without a spectral gap. -/
theorem kappa_iff {x : ℝ} (hx : 0 < x) (hK : 1/2 ≤ K) :
    ‖spec x‖ ≤ K ↔ x ≤ 1/4 + K^2 := by
  rcases lt_or_ge x (1/4) with he|he
  · obtain ⟨_,_,_,ht,_,e⟩ := exceptional_param hx he
    rw [e]
    exact iff_of_true (ht.le.trans hK) (by linarith [sq_nonneg K])
  · rw [spec, ite_eq_right (not_lt.mpr he), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    constructor
    · rintro ⟨_,h⟩
      linarith
    · intro h
      constructor <;> linarith

def spectralRows (b : P.BasisAt q) (K : ℝ) (hK : 1/2 ≤ K) : Finset ℕ :=
  let h : {i : ℕ | ‖spec (P.ev i)‖ ≤ K}.Finite :=
    (b.discrete (1/4 + K^2)).subset fun i hi ↦ (kappa_iff (b.pos i) hK).mp hi
  h.toFinset

theorem spectralRows_eq (b : P.BasisAt q) (hK : 1/2 ≤ K) :
    spectralRows b K hK = mc17 b.discrete K := by
  ext i
  simp only [spectralRows, mc17, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact kappa_iff (b.pos i) hK

def evenWeights (K : ℝ) : Finset (Weights false) :=
  let h : {k : Weights false | (k.val : ℝ) ≤ K}.Finite :=
    Set.Finite.of_injOn (f := fun k : Weights false ↦ k.val) (fun _ hk ↦ Nat.le_floor hk)
      Subtype.val_injective.injOn (Set.finite_Iic ⌊K⌋₊)
  h.toFinset

theorem holRows_eq (B : Book) (K : ℝ) :
    hc17 B K = (evenWeights K).sigma (fun _ ↦ Finset.univ : (k : Weights false) →
      Finset (Fin (B.dim k.val))) := by
  ext i
  rw [hc17_iff, Finset.mem_sigma]
  simp only [evenWeights, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ, and_true]

/-- The two charts tested separately, including when q = 1. The right chart
    represents 1/1 with a possible right translation as in (3.8). -/
def Chart (q w : ℕ) (σ : SL2R) : Prop :=
  (w = q ∧ σ = 1) ∨ (w = 1 ∧ σ = sigmaCusp q 1)

def mu (q w : ℕ) : ℝ := (Nat.gcd w (q / w) : ℝ) / q

theorem chart_data (hq : 0 < q) (c : Chart q w σ) :
    IsScalingMatrix q σ ∧ mu q w = 1 / (q:ℝ) := by
  rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(charts hq).1, by simp [mu,Nat.div_self hq]⟩
  · exact ⟨(charts hq).2.1, by simp [mu]⟩

/-- DI (1.15) at the chosen scaling matrix. The zero term vanishes in
    maassWhittaker, and no field of P.rho is used to supply coefficients. -/
def MaassExpansion (P : Book) (σ : SL2R) (ρ : ℕ → ℤ → ℂ) : Prop :=
  ∀ (i : ℕ) (z : ℍ), HasSum
    (fun m : ℤ ↦ ρ i m * maassWhittaker (spec (P.ev i)) m z) (P.form i (σ • z))

/-- The positive-frequency expansion (3.14) of every slash in the basis. -/
def HolExpansion (H : HolData) (σ : SL2R)
    (ψ : (k : Weights false) → Fin (H.dim k.val) → ℕ → ℂ) : Prop :=
  ∀ k j (z : ℍ), HasSum (fun d : ℕ ↦ ψ k j (d+1) *
    Complex.exp (2 * Real.pi * Complex.I * ((d:ℂ) + 1) * (z:ℂ)))
    (slashH σ k.val (H.form k.val j) z)

def slashCoeff (H : HolData) (σ : SL2R) (k : Weights false)
    (j : Fin (H.dim k.val)) (n : ℕ) : ℂ :=
  PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH σ k.val (H.form k.val j)))

theorem slashExpansion (p : Petersson (areaAt q) q H) (hs : IsScalingMatrix q σ) :
    HolExpansion H σ (slashCoeff H σ) := by
  intro k j z
  refine (q_series ((p k).cusp j) hs z).congr_fun ?_
  intro d
  have hn : holoScale k.val (d+1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [psiQ, Int.toNat_natCast, div_mul_cancel₀ _ hn]
  rfl

/-- A genuine expansion lets us read the project's intrinsic positive
    modes even when the unconstrained rho field of the input Book is wrong. -/
theorem recover (b : P.BasisAt q) {ρ : ℕ → ℤ → ℂ} (s : MaassExpansion P σ ρ)
    (i n : ℕ) (hn : 0 < n) : Projection.positive P σ i n = ρ i n := by
  let B : Book := { P with rho := fun j _ ↦ ρ j }
  have a : AtM B q σ := ⟨⟨b.discrete,b.pos,b.cusp,b.gram,b.span⟩,s⟩
  exact Projection.correct a i n hn

def bandNorm (N : ℝ) (a : ℕ → ℂ) : ℝ := Real.sqrt (∑ n ∈ dyadic N, ‖a n‖^2)

theorem bandNorm_sq (hN : 1/2 ≤ N) (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, a n ≠ 0 → N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) :
    bandNorm N a ^ 2 = ∑' n : ℕ, ‖a n‖^2 := by
  rw [bandNorm, Real.sq_sqrt (by positivity)]
  symm
  apply tsum_eq_sum
  intro n hn
  have hz : a n = 0 := by
    by_contra h
    exact hn ((dyadic_ends n hN).mpr (ha n h))
  simp [hz]

/-- DI p. 226 (1.15), one cusp form at a time. This is a separate
    publication input, with no sieve bound or choice of spectral basis. -/
def DI15 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ (w : ℕ) (σ : SL2R), Chart q w σ → IsScalingMatrix q σ →
  ∀ x : ℝ, 0 < x → ∀ f : ℍ → ℂ, IsMaassCuspForm q (spec x) f →
  ∃ r : ℤ → ℂ, ∀ z : ℍ,
    HasSum (fun m : ℤ ↦ r m * maassWhittaker (spec x) m z) (f (σ • z))

def holSum (H : HolData) (ψ : (k : Weights false) → Fin (H.dim k.val) → ℕ → ℂ)
    (K N : ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑ k ∈ evenWeights K,
    ((k.val-1).factorial : ℝ) / (4*Real.pi)^(k.val-1) *
    ∑ j : Fin (H.dim k.val),
      ‖∑ n ∈ dyadic N, a n * (((n:ℝ)^(-(((k.val:ℝ)-1)/2)) : ℝ) : ℂ) * ψ k j n‖^2

def maassSum (b : P.BasisAt q) (ρ : ℕ → ℤ → ℂ) (K : ℝ) (hK : 1/2 ≤ K)
    (N : ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑ i ∈ spectralRows b K hK,
    ((Complex.cosh (Real.pi * spec (P.ev i)))⁻¹).re *
      ‖∑ n ∈ dyadic N, a n * ρ i n‖^2

/-- Pascadi p. 18, Lemma 3.9, first and second displays in the list,
    restricted to the two charts used. The finite sequence is the restriction
    of a to n ∼ N. No support assumption is needed for this version.
    Both implied constants precede all level, basis and sequence choices. -/
def Pascadi39 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ch Cm : ℝ, ∀ q : ℕ, 0 < q → ∀ (w : ℕ) (σ : SL2R),
  Chart q w σ → IsScalingMatrix q σ →
  ∀ K : ℝ, ∀ hK : 1/2 ≤ K, ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
  let R := (K^2 + mu q w * N^(1+ε)) * bandNorm N a ^ 2
  (∀ H : HolData, Petersson (areaAt q) q H →
    ∀ ψ, HolExpansion H σ ψ → holSum H ψ K N a ≤ Ch * R) ∧
  (∀ (P : Book) (b : P.BasisAt q) (ρ : ℕ → ℤ → ℂ), MaassExpansion P σ ρ →
    maassSum b ρ K hK N a ≤ Cm * R)

theorem holSum_eq (H : HolData) (σ : SL2R) (F : Maa) (K N : ℝ) (a : ℕ → ℂ) :
    holSum H (slashCoeff H σ) K N a =
      form22 (hc17 (table F H) K) (holWeight (table F H)) (holColumn F H σ) N a := by
  rw [holSum, form22, holRows_eq, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine congrArg (fun z : ℂ ↦ ((k.val-1).factorial : ℝ) / (4*Real.pi)^(k.val-1) * ‖z‖^2) ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [holColumn, slashCoeff, power17, Int.cast_natCast, Real.rpow_neg (Nat.cast_nonneg n),
    Complex.ofReal_inv, div_eq_mul_inv]
  ring

theorem maassSum_eq (b : P.BasisAt q) {ρ : ℕ → ℤ → ℂ} (s : MaassExpansion P σ ρ)
    (hK : 1/2 ≤ K) (hN : 1/2 ≤ N) (a : ℕ → ℂ) :
    maassSum b ρ K hK N a =
      form22 (mc17 b.discrete K) (mW P) (Projection.positive P σ) N a := by
  rw [maassSum, spectralRows_eq, form22]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← spectral_weight, Complex.ofReal_re]
  refine congrArg (fun z : ℂ ↦ mW P i * ‖z‖^2) ?_
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' : 0 < n := Nat.cast_pos.mp
    (lt_trans (by linarith : 0 < N) ((dyadic_ends n hN).mp hn).1)
  rw [recover b s i n hn']

theorem bound {ε C D : ℝ} (hC : C ≤ |D|) (hq : 0 < q) (c : Chart q w σ)
    (K : ℝ) (hN : 1/2 ≤ N) (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, a n ≠ 0 → N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) :
    C * ((K^2 + mu q w * N^(1+ε)) * bandNorm N a ^ 2) ≤
      |D| * (K^2 + N^(1+ε)/q) * ∑' n : ℕ, ‖a n‖^2 := by
  have hN' : 0 ≤ N := by linarith
  rw [(chart_data hq c).2, ← bandNorm_sq hN a ha, one_div, mul_comm ((q:ℝ)⁻¹),
    ← div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
    (sq_nonneg _)

/-- Only the two published analytic inputs remain. No GRH is needed here. -/
theorem toLemma39 (fourier : DI15) (sieve : Pascadi39) : Projection.Lemma39 := by
  intro ε hε
  obtain ⟨Ch,Cm,L⟩ := sieve ε hε
  refine ⟨max Ch Cm, ?_⟩
  intro q hq σ hσ K hK N hN a ha
  obtain ⟨w,c⟩ : ∃ w, Chart q w σ := by
    rcases hσ with h|h
    · exact ⟨q, Or.inl ⟨rfl,h⟩⟩
    · exact ⟨1, Or.inr ⟨rfl,h⟩⟩
  have hs := (chart_data hq c).1
  obtain ⟨lh,lm⟩ := L q hq w σ c hs K hK N hN a
  constructor
  · intro P b
    choose ρ hr using fun i ↦ fourier q hq w σ c hs _ (b.pos i) _ (b.cusp i)
    have s : MaassExpansion P σ ρ := hr
    rw [← maassSum_eq b s hK hN]
    exact (lm P b ρ s).trans (bound ((le_max_right Ch Cm).trans (le_abs_self _)) hq c K hN a ha)
  · intro F H p
    rw [← holSum_eq]
    exact (lh H p _ (slashExpansion p hs)).trans
      (bound ((le_max_left Ch Cm).trans (le_abs_self _)) hq c K hN a ha)

#print axioms kappa_iff
#print axioms recover
#print axioms holSum_eq
#print axioms maassSum_eq
#print axioms toLemma39
end P39
end GoldbachBelowTwo.Hydra051.Independent
