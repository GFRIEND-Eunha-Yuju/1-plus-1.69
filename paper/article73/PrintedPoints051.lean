import HydraPaired051
/- Conversion of T, Lemmas 2.7 and 2.8, AFTER block calibration. -/set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (raw)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
open Window Paper39
open FixedP
open Review207.Budget.Fold.Print (root)
namespace PrintedPoints
open WindowGrowth
variable {ι : Type} {J : ℝ → Finset ι} {V W : ι → ℝ} {x y : ι → ℕ → ℂ}
  {q : ℕ} {C δ a : ℝ}

/-- Exact equality of the two window masses. The normalization is not
inferred by reversing an inequality with a discarded factor. -/
theorem mass (S : Finset ι) (n : ℕ) (hn : 0 < n) (u : ι → ℂ)
    (hW : ∀ i, V i * ‖u i‖^2 = a * W i)
    (hy : ∀ i, y i n = u i * (x i n * root n)) :
    (∑ i ∈ S, V i * ‖y i n‖^2) = a * Audit236.point S W x n := by
  rw [Audit236.point,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hy i,norm_mul,norm_mul,mul_pow,mul_pow,root,root_norm,
      Real.sq_sqrt (Nat.cast_nonneg _),← mul_assoc,hW]
  ring

theorem from27 (hq : 1 ≤ q) (ha : 0 ≤ a) (u : ι → ℂ)
    (hW : ∀ i, V i * ‖u i‖^2 = a * W i)
    (hy : ∀ i n, 0 < n → y i n = u i * (x i n * root n))
    (h : Point27 J W x q C δ) {D : ℝ} (hD : a * C ≤ D) :
    Single J V y q D δ 1 := by
  intro T ht n hn
  rw [mass (J T) n hn u hW (fun i => hy i n hn)]
  have hp := h T ht n hn
  rw [rhs27,den_gcd hq (Or.inl rfl),Nat.cast_one,mul_one,mul_one] at hp
  refine (mul_le_mul_of_nonneg_left hp ha).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hD (by positivity)

/-- T 2.7 lines one and three specialized to weight zero, trivial
character and the infinity chart. The constants are independent. -/
def T27 (t : Paired151) : Prop := ∀ δ : ℝ, 0 < δ → ∃ M H : ℝ,
  ∀ q : ℕ, ∀ hq : 1 ≤ q, let B := t.preBook hq
  Point27 (mc17 (t.both hq).left.basis.discrete) (mW B) (rm17 B 1 false) q M δ ∧
  Point27 (hc17 B) (wh17 B) (rh17 B 1) q H δ

theorem supply38 {t : Paired151} (h : T27 t) :
    ∀ δ : ℝ, 0 < δ → ∃ C L : ℝ, 1 ≤ L ∧ ∀ z : ℕ, ∀ hz : 1 ≤ z,
      let A := t.preBook hz
      Single (mc17 (t.both hz).left.basis.discrete) (mW A) (fun i n => A.rho i 1 n) z |C| δ L ∧
      Single (hc17 A) (holWeight A) (holColumn (t.preM hz) (t.preH hz) 1) z |C| δ L := by
  intro e he
  obtain ⟨M,H,g⟩ := h e he
  refine ⟨max (4*M) (4*Real.pi*H),1,le_rfl,fun z hz => ?_⟩
  obtain ⟨m,k⟩ := g z hz
  constructor
  · refine from27 (a:=4) hz (by norm_num) (fun _ => 2) ?_ ?_ m
      ((le_max_left _ _).trans (le_abs_self _))
    · intro i; rw [Complex.norm_two]; ring
    · intro i n hn
      have hp : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      simp only [rm17,Review101.idx,Bool.false_eq_true,ite_false,wh,Int.natAbs_natCast,root]
      field_simp
  · exact from27 (a:=4*Real.pi) hz (by positivity) (fun i => ((4*Real.pi:ℝ):ℂ)^(i.1.val/2))
      (holWeight_eq _) (fun i n hn => holColumn_eq i n hn) k
      ((le_max_right _ _).trans (le_abs_self _))

/-- T (2.5),(2.7). No estimate for Eisenstein series is included. -/
def T28 (t : Paired151) : Prop := ∀ d : ℝ, 0 < d → ∃ M H : ℝ,
  ∀ q : ℕ, ∀ hq : 1 ≤ q, ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ, 0 < n →
    let B := t.preBook hq
    Audit236.point (mc17 (t.both hq).left.basis.discrete T) (mW B) (rm17 B 1 false) n ≤
      M * ((q:ℝ)*n*T)^d * T^2 * (n:ℝ)^(2*(7/64):ℝ) ∧
    Audit236.point (hc17 B T) (wh17 B) (rh17 B 1) n ≤ H * ((q:ℝ)*n*T)^d * T^2

theorem supplyW {t : Paired151} (h : T28 t) (tr : Kuznetsov151) : FixedWindows tr := by
  intro z hz T ht
  have ht' : 0 < T := one_pos.trans_le ht
  change Column (Audit236.point (mc17 (t.both hz).left.basis.discrete T)
    (mW (t.preBook hz)) (rm17 (t.preBook hz) 1 false)) (7/64) ∧
    Column (Audit236.point (hc17 (t.preBook hz) T) (wh17 (t.preBook hz)) (rh17 (t.preBook hz) 1)) 0
  constructor
  · intro d hd
    obtain ⟨M,_,p⟩ := h d hd
    refine ⟨M * ((z:ℝ)*T)^d * T^2,fun n hn => (p z hz T ht n hn).1.trans (le_of_eq ?_)⟩
    have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [mul_right_comm (z:ℝ) (n:ℝ) T,Real.mul_rpow (by positivity) hnp.le,Real.rpow_add hnp]
    ring
  · intro d hd
    obtain ⟨_,H,p⟩ := h d hd
    refine ⟨H * ((z:ℝ)*T)^d * T^2,fun n hn => (p z hz T ht n hn).2.trans (le_of_eq ?_)⟩
    rw [mul_right_comm (z:ℝ) (n:ℝ) T,Real.mul_rpow (by positivity) (Nat.cast_nonneg _),mul_zero,zero_add]
    ring
end PrintedPoints
end GoldbachBelowTwo.Hydra051
