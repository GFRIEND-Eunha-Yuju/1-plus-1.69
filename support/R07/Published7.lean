import Final7
import One6
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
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

open GoldbachBelowTwo.Hydra051
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace Published
open WitnessMove Paper39 P39 B2 C18 Finset
variable {q m : ℕ} {σ : SL2R} {N A : ℝ} {u : ℕ → ℂ}

/-- Translate DI (1.15) at the level of the symmetric partial sums, for either root. -/
theorem shiftMaass (t : ℝ) (h : line230 q σ m N (C18.twist t u) A) :
    line230 q (σ * Review205.shift t) m N u A := by
  obtain ⟨P, κ, ρ, S, e, f, cut, bound⟩ := h
  refine ⟨P, κ, C18.move t ρ, S, e, ?_, cut, ?_⟩
  · intro i z
    dsimp only
    rw [mul_smul]
    have hr : (Review205.shift t • z).re = z.re + t := by
      rw [← UpperHalfPlane.coe_re, Review205.shift_action]
      simp
    have hi : (Review205.shift t • z).im = z.im := by
      rw [← UpperHalfPlane.coe_im, Review205.shift_action]
      simp
    refine (f i (Review205.shift t • z)).congr' (Eventually.of_forall ?_)
    intro L
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n = 0
    · simp [hn, maassWhittaker]
    simp only [C18.move, maassWhittaker, ite_eq_right hn, hr, hi, mul_add, Kl.eAdd_add]
    ring
  · have same (i : ℕ) : (∑ n ∈ dyadic N, u n * C18.move t ρ i n) =
        ∑ n ∈ dyadic N, C18.twist t u n * ρ i n := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [C18.move, C18.twist, Int.cast_natCast]
      ring
    simpa only [same] using bound

/-- A single test on the exact p.240 matrices suffices. No global sieve assumption.
The two squared sums can use the very same input sequence on that chart. -/
theorem pullback (hq : 0 < q) (hs : C18.Canonical q hq σ) (hu : UnitTest N u) :
    ∃ (w : ℕ) (τ : SL2R) (v : ℕ → ℂ), P39.Chart q w τ ∧ IsScalingMatrix q τ ∧
      UnitTest N v ∧
      (∀ (ε : ℝ) (M : ℕ), ((M:ℝ)^2 + P39.mu q w * N^(1+ε)) * bandNorm N v ^ 2 =
        C18.price ε q M N) ∧
      (∀ (H : HolData) (ψ : B7.Columns H), B7.Ordered H τ ψ →
        ∃ ψ' : B7.Columns H, B7.Ordered H σ ψ' ∧ holSum H ψ' m N u = holSum H ψ m N v) ∧
      (∀ a : ℝ, line230 q τ m N v a → line230 q σ m N u a) := by
  have chooseChart : ∃ (w : ℕ) (τ : SL2R) (t : ℝ), P39.Chart q w τ ∧
      σ = τ * Review205.shift t := by
    rcases hs with rfl | ⟨_,rfl⟩
    · refine ⟨q,1,0,.inl ⟨rfl,rfl⟩,?_⟩
      rw [one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Review205.shift]
    · exact ⟨1,sigmaCusp q 1,-1/(q:ℝ),.inr ⟨rfl,rfl⟩,(fricke_shift hq).symm⟩
  obtain ⟨w,τ,t,c,rfl⟩ := chooseChart
  obtain ⟨sc,μ⟩ := P39.chart_data hq c
  have unit := unit_twist hu t
  refine ⟨w,τ,C18.twist t u,c,sc,unit,?_,?_,fun _ h => shiftMaass t h⟩
  · intro ε M
    rw [bandNorm, unit.2,Real.sqrt_one,one_pow,mul_one,μ,C18.price]
    ring
  · intro H ψ e
    exact ⟨_,B7.ordered_iff.mpr (translate_hol (B7.ordered_iff.mp e) t),sum_hol H ψ t⟩

def Sieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (_hq : 0 < q),
  ∀ w σ, P39.Chart q w σ → ∀ m L : ℕ, 1 ≤ m → 1 ≤ L →
  ∀ u, UnitTest ((L:ℝ)/2) u →
    let A := C * ((((m:ℝ)^2 + P39.mu q w * ((L:ℝ)/2)^(1+ε)) * bandNorm ((L:ℝ)/2) u ^ 2))
    (∃ H : HolData, B2.AreaHol q H ∧ ∃ ψ, B7.Ordered H σ ψ ∧
      holSum H ψ m ((L:ℝ)/2) u ≤ A) ∧ line230 q σ m ((L:ℝ)/2) u A

theorem unpack (s : Sieve) : DI82 := by
  intro ε he
  obtain ⟨C,hC,F⟩ := s ε he
  refine ⟨C,hC,?_⟩
  intro q hq σ hs m L hm hL u hu
  obtain ⟨w,τ,v,c,_,hv,price,hol,maass⟩ := pullback (m:=m) hq hs hu
  obtain ⟨⟨H,hH,ψ,a,h⟩,b⟩ := F q hq w τ c m L hm hL v hv
  obtain ⟨ψ',ord,e⟩ := hol H ψ a
  rw [price ε m] at h b
  exact ⟨⟨H,hH,ψ',ord,e.trans_le h⟩,maass _ b⟩

def P26 : Prop := Review207.Scalar216.P26 firstValue

theorem specialize (p : P26) : First := by
  have nn : ∀ q : ℕ, 1 ≤ q → 0 ≤ firstValue q := by
    intro q _
    unfold firstValue
    exact Real.sInf_nonneg (fun a ha => ha.1.le)
  unfold First
  intro q hq
  have lo : 975 / 4096 ≤ firstValue q :=
    (Review207.Paper.p26_nn (first := firstValue) nn).mp p q hq
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 7/64)]
  exact max_le (sq_nonneg _) (by linarith only [lo])

theorem trace (u : Topa24) (v : Page.One) (s : Sieve) (g : GRH) (k : P26) :
    Concrete23 :=
  journal_concrete u v (unpack s) g (specialize k)

theorem target (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : GRH) (k : P26) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  journal_b170 u v (unpack s) r m h g (specialize k)

theorem target_strict (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : GRH) (k : P26) :
    StrictPair.pairs :=
  journal_strict u v (unpack s) r m h g (specialize k)

theorem target_1697 (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : GRH) (k : P26) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ)-1) N :=
  journal_1697 u v (unpack s) r m h g (specialize k)

theorem target_real (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : GRH) (k : P26) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, p.Prime ∧ p < N ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r*q ∧
          (r : ℝ) < (q : ℝ)^((69719243072854 : ℝ)/100000000000000) ∧
          (r : ℝ) < (q : ℝ)^((349999 : ℝ)/500000)) :=
  journal_real u v (unpack s) r m h g (specialize k)


#print Sieve
#print P39.Chart
#print P26
#print Review207.Scalar216.P26
#check @target
#check @target_1697
#check @target_real
#print axioms trace
#print axioms target
#print axioms target_strict
#print axioms target_1697
#print axioms target_real
end Published
end R7
end GoldbachBelowTwo.Hydra051.Independent
