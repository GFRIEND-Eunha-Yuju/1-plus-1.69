import HydraPaper39_051
/-! The unweighted right band already controls part of the exceptional estimate.
    Keep an external estimate only where the spectral loss exceeds the spare epsilon. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (theta endpoint)
open Audit255.Paper12 (lhs lhs_eq)
namespace GoldbachBelowTwo.Hydra051.Short
open Paper39 Window
variable {N ε C : ℝ} {q : ℕ} {B : Book}

/-- Only the strict complement of the range provided by the ordinary right band. -/
def ResidualDI : Prop := ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧
  ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ((q:ℝ)*N)^(ε/2) < (endpoint q N)^(7/32:ℝ) →
    ∀ a : Vector12 N, ∃ (D : Family) (r : ℕ → ℤ → ℂ) (X : ℝ),
      PeterssonONB q D ∧ SeriesDI q D r ∧ endpoint q N / R ≤ X ∧
      lhs D r X a ≤ C * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2

theorem long_free (hq : 1 ≤ q) (hn : (q:ℝ) ≤ N) (he : 0 < ε) :
    (endpoint q N)^(7/32:ℝ) ≤ ((q:ℝ)*N)^(ε/2) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn' := hq'.trans hn
  have hp := one_pos.trans_le hn'
  have h₁ : (q:ℝ)/N ≤ 1 := (div_le_one hp).mpr hn
  have h₂ : (q:ℝ)^2/N^3 ≤ 1 := (div_le_one (by positivity)).mpr
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2).trans (pow_le_pow_right₀ hn' (by decide : 2 ≤ 3)))
  rw [Review207.Scalar216.endpoint,max_eq_left (max_le h₁ h₂),Real.one_rpow]
  exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hq' hn') (by positivity)

theorem budget (hq : 1 ≤ q) (hn : 1/2 ≤ N) (he : 0 < ε)
    (hd : (endpoint q N)^(7/32:ℝ) ≤ ((q:ℝ)*N)^(ε/2)) :
    (endpoint q N)^(7/32:ℝ) * (1 + N^(1+ε/2)/q) ≤ ((q:ℝ)*N)^ε * (1+N/q) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < N := by linarith
  have h₁ : 1 ≤ ((q:ℝ)*N)^(ε/2) :=
    (Real.one_le_rpow (le_max_left (1:ℝ) (max ((q:ℝ)/N) ((q:ℝ)^2/N^3))) (by norm_num : (0:ℝ) ≤ 7/32)).trans hd
  have h₂ : N^(ε/2) ≤ ((q:ℝ)*N)^(ε/2) :=
    Real.rpow_le_rpow hp.le (le_mul_of_one_le_left hp.le hq') (by positivity)
  have h₃ : 1 + N^(1+ε/2)/q ≤ ((q:ℝ)*N)^(ε/2) * (1+N/q) := by
    rw [Real.rpow_add hp,Real.rpow_one,mul_add,mul_one,← mul_div_assoc,mul_comm (((q:ℝ)*N)^(ε/2)) N]
    exact add_le_add h₁ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hp.le) (Nat.cast_nonneg _))
  refine (mul_le_mul hd h₃ (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← Real.rpow_add (by positivity : 0 < (q:ℝ)*N),show ε/2+ε/2=ε by ring]

theorem unweight (hb : B.BasisAt q) (hg : B.Gap) (i : ℕ) (hi : B.ev i < 1/4) :
    (endpoint q N)^(2*theta (B.ev i)) ≤ (endpoint q N)^(7/32:ℝ) * mW B i := by
  have hx : 0 < endpoint q N := one_pos.trans_le (le_max_left _ _)
  have hw := weight_pos_of_pos (hb.pos i)
  rw [mWeight,ite_eq_left hi] at hw
  have hc := inv_pos.mp hw
  have hw' : 1 ≤ mW B i := by
    rw [mW,mWeight,ite_eq_left hi,← one_div]
    exact (one_le_div hc).mpr (Real.cos_le_one _)
  exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ endpoint q N from le_max_left _ _)
    (by linarith [hg i hi] : 2*theta (B.ev i) ≤ 7/32)).trans (le_mul_of_one_le_right (by positivity) hw')

theorem free (hq : 1 ≤ q) (hb : B.BasisAt q) (hg : B.Gap)
    (band : Band (mc17 hb.discrete) (mW B) (fun i n => B.rho i (sigmaCusp q 1) n) q |C| (ε/2))
    (hn : 1/2 ≤ N) (he : 0 < ε) (hd : (endpoint q N)^(7/32:ℝ) ≤ ((q:ℝ)*N)^(ε/2)) (a : Vector12 N) :
    lhs (B.fullList hb.discrete) (fun i => B.rho i (sigmaCusp q 1)) (endpoint q N) a ≤
      |C| * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2 := by
  let v := fun i => ‖∑ n ∈ dyadic N, extend12 a n * B.rho i (sigmaCusp q 1) n‖^2
  have hv (i : ℕ) : 0 ≤ v i := sq_nonneg _
  have hmem (i : ℕ) (hi : i ∈ (B.fullList hb.discrete).E) : B.ev i < 1/4 := by
    simpa only [fullList,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hi
  have hsub : (B.fullList hb.discrete).E ⊆ mc17 hb.discrete 1 := by
    intro i hi
    rw [mc17,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    linarith [hmem i hi]
  have hx : 0 < endpoint q N := one_pos.trans_le (le_max_left _ _)
  have hs : ∑ i ∈ mc17 hb.discrete 1, mW B i * v i ≤ |C| * (1 + N^(1+ε/2)/q) * ‖a‖^2 := by
    have hh := band 1 le_rfl N hn (extend12 a)
    have hnorm := restrict12_norm hn (extend12 a)
    rw [restrict12_extend,l2sq] at hnorm
    rw [one_pow,← hnorm] at hh
    exact hh
  rw [lhs_eq _ _ _ hn,sum14]
  calc
    _ ≤ ∑ i ∈ (B.fullList hb.discrete).E, (endpoint q N)^(7/32:ℝ) * (mW B i * v i) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (unweight hb hg i (hmem i hi)) (hv i)
    _ ≤ ∑ i ∈ mc17 hb.discrete 1, (endpoint q N)^(7/32:ℝ) * (mW B i * v i) := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ?_
      exact mul_nonneg (by positivity) (mul_nonneg (weight_pos_of_pos (hb.pos i)).le (hv i))
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (endpoint q N)^(7/32:ℝ))).trans ?_
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (budget hq hn he hd) (abs_nonneg C)) (sq_nonneg ‖a‖)
      convert h using 1 <;> ring

/-- Only the right Maaß band is used to recover the omitted region. -/
theorem recover (ma : MaaSources) (h : ResidualDI)
    (mr : ∀ d : ℝ, 0 < d → ∃ L : ℝ, ∀ q : ℕ, 1 ≤ q →
      ∃ (B : Book) (w : AtM B q (sigmaCusp q 1)),
        Band (mc17 w.basis.discrete) (mW B) (fun i n => B.rho i (sigmaCusp q 1) n) q |L| d) :
    SmallDI := by
  intro ε he
  obtain ⟨C,R,hC,hR,H⟩ := h ε he
  obtain ⟨L,F⟩ := mr (ε/2) (by positivity)
  refine ⟨max C |L|,R,hC.trans_le (le_max_left _ _),hR,?_⟩
  intro q hq N hn a
  have hp : 0 < N := by linarith
  rcases lt_or_ge (((q:ℝ)*N)^(ε/2)) ((endpoint q N)^(7/32:ℝ)) with hd|hd
  · obtain ⟨D,r,X,ho,hs,hx,hm⟩ := H q hq N hn hd a
    refine ⟨D,r,X,ho,hs,hx,hm.trans ?_⟩
    gcongr
    exact le_max_left _ _
  · obtain ⟨D,_,ho,_,hf,_,_⟩ := ma q hq
    obtain ⟨B,w,hw⟩ := F q hq
    have hg : B.Gap := arch_iff.mp (bound150_iff.mp (bound150_of_onb w.basis ho hf))
    have hr : B.Right q := fun i _ => (w.read i).faithful
    have he' : 0 ≤ endpoint q N := zero_le_one.trans (le_max_left _ _)
    refine ⟨_,_,endpoint q N,w.basis.canonical.full_onb w.basis.full,series_of_right w.basis hr,
      div_le_self he' hR,(free hq w.basis hg hw hn he hd a).trans ?_⟩
    gcongr
    exact le_max_right _ _

#print axioms long_free
#print axioms budget
#print axioms unweight
#print axioms free
#print axioms recover
end GoldbachBelowTwo.Hydra051.Short
