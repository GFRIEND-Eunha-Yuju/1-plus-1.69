import HydraMatched051
/-! Two exact changes of window. Neither result assumes a dyadic bound on real
    endpoints or an exceptional sieve estimate at the largest printed scale. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint rate14)
open Review207.Budget.Fold.Print (root)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051
namespace Window
variable {N δ C : ℝ} {q w : ℕ} {ι : Type} {J : ℝ → Finset ι} {W : ι → ℝ} {x : ι → ℕ → ℂ}

/-- BHM (2.14), integer left endpoint, in the book's normalization. -/
def Block (J : ℝ → Finset ι) (W : ι → ℝ) (x : ι → ℕ → ℂ) (q : ℕ) (C δ : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∀ M : ℕ, 1 ≤ M → ∀ b : ℕ → ℂ,
    (∑ i ∈ J T, ‖(Real.sqrt (W i) : ℂ) * (∑ n ∈ Ico M (2*M), b n * x i n * root n)‖^2) ≤
      C * (T^2 + (M:ℝ)^(1+δ)/q) * (∑ n ∈ Ico M (2*M), ‖b n‖^2)

theorem cover (hn : 1/2 ≤ N) :
    let M := ⌊N⌋₊ + 1
    (M:ℝ) ≤ 2*N ∧ dyadic N ⊆ Ico M (2*M) := by
  have h0 : 0 ≤ N := by linarith
  dsimp only
  constructor
  · by_cases h : N < 1
    · rw [Nat.floor_eq_zero.mpr h]; norm_num; linarith
    · push_cast; linarith [Nat.floor_le h0]
  · intro n h
    have hn' := (dyadic_ends n hn).mp h
    refine mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.floor_lt h0).mpr hn'.1), ?_⟩
    have hh : (n:ℝ) < 2*((⌊N⌋₊:ℝ)+1) := by linarith [Nat.lt_floor_add_one N]
    exact_mod_cast hh

def pad (N : ℝ) (a : ℕ → ℂ) (n : ℕ) := if n ∈ dyadic N then a n else 0

theorem padded {A : Type} [AddCommMonoid A] {s : Finset ℕ} (hs : dyadic N ⊆ s)
    (a : ℕ → ℂ) (F : ℕ → ℂ → A) (hF : ∀ n, F n 0 = 0) :
    (∑ n ∈ s, F n (pad N a n)) = ∑ n ∈ dyadic N, F n (a n) := by
  rw [← Finset.sum_subset hs (f := fun n => F n (pad N a n)) (fun n _ hn => by simp [pad,hn,hF])]
  exact sum_congr rfl fun n hn => by simp [pad,hn]

def enlarge (δ C : ℝ) := |C| * (2:ℝ)^(1+δ)

theorem toBand (h : Block J W x q |C| δ) (hq : 1 ≤ q) (hw : w = q ∨ w = 1) (hd : 0 < δ) :
    Band26 J W x q w |enlarge δ C| δ := by
  intro T hT N hn a
  let M := ⌊N⌋₊ + 1
  obtain ⟨hM,hsub⟩ := cover hn
  have hl := h T hT M (Nat.succ_pos _) (pad N a)
  have he (i : ι) : (∑ n ∈ Ico M (2*M), pad N a n * x i n * root n) =
      ∑ n ∈ dyadic N, a n * x i n * root n :=
    padded hsub a (fun n b => b * x i n * root n) (by simp)
  have hnorm : (∑ n ∈ Ico M (2*M), ‖pad N a n‖^2) = l2sq N a :=
    padded hsub a (fun _ b => ‖b‖^2) (by simp)
  simp only [he,hnorm] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_right _ (by unfold l2sq; positivity)
  rw [rhs26,den_gcd hq hw,Nat.cast_one,Real.sqrt_one,one_mul,one_mul,
      abs_of_nonneg (show 0 ≤ enlarge δ C by unfold enlarge; positivity)]
  have hn0 : 0 ≤ N := by linarith
  have hd0 : 0 ≤ 1 + δ := by linarith
  have hb : (M:ℝ)^(1+δ) ≤ (2:ℝ)^(1+δ)*N^(1+δ) := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn0]
    exact Real.rpow_le_rpow (Nat.cast_nonneg M) hM hd0
  have hk : 1 ≤ (2:ℝ)^(1+δ) := Real.one_le_rpow (by norm_num) hd0
  unfold enlarge
  rw [mul_assoc |C|,mul_add ((2:ℝ)^(1+δ)),← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (sq_nonneg _) hk)
    (div_le_div_of_nonneg_right hb (Nat.cast_nonneg q))) (abs_nonneg C)

/-- It suffices to have one (possibly data-dependent) scale at least E/R.
    R is uniform in q, N and a. No lower bound of 1 on X. -/
def SmallDI : Prop := ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧
  ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
    ∃ (D : Family) (r : ℕ → ℤ → ℂ) (X : ℝ),
      PeterssonONB q D ∧ SeriesDI q D r ∧ endpoint q N / R ≤ X ∧
      lhs D r X a ≤ C * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2

theorem toEndpoint (tr : Kuznetsov151) (h : SmallDI) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
        ∃ (D : Family) (r : ℕ → ℤ → ℂ) (u : ℝ),
          PeterssonONB q D ∧ SeriesDI q D r ∧ 2*u ≤ 1 ∧
          lhs D r (endpoint q N) a ≤
            C * ((q:ℝ)*N)^ε * (2:ℝ)^(2*u) * (1+N/q) * ‖a‖^2 := by
  intro ε he
  obtain ⟨C,R,hc,hr,H⟩ := h ε he
  have hr' := one_pos.trans_le hr
  refine ⟨R*C,mul_pos hr' hc,?_⟩
  intro q hq N hn a
  obtain ⟨D,r,X,hd,hs,hX,hm⟩ := H q hq N hn a
  have hp : 0 < endpoint q N := one_pos.trans_le (le_max_left _ _)
  have ht := tr.scaled_mass hq a hp hr le_rfl
  rw [← tr.same_mass hq hd hs _ hn a, ← tr.same_mass hq hd hs _ hn a] at ht
  have hx : lhs D r (endpoint q N/R) a ≤ lhs D r X a := by
    unfold lhs
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (div_pos hp hr').le hX (by positivity)) (sq_nonneg _)
  refine ⟨D,r,0,hd,hs,by norm_num,ht.trans ((mul_le_mul_of_nonneg_left (hx.trans hm) hr'.le).trans_eq ?_)⟩
  rw [mul_zero,Real.rpow_zero]; ring
end Window
end GoldbachBelowTwo.Hydra051
