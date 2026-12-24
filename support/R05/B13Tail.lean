import Page151
import B13Window
import B4Journal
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

namespace B13
open GoldbachBelowTwo.Hydra051
variable {q m : ℕ} {T : ℝ}

/-- The gcd test includes the entire old spike range, since (q,m) ≤ m. -/
theorem spike_subset (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hs : (m:ℝ)^(25/32:ℝ) ≤ (q:ℝ)*T^2) : Window q T m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hg : (q.gcd m:ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.gcd_le_right q hm
  unfold Window error27
  apply (div_le_iff₀ qp).mpr
  calc
    _ ≤ Real.sqrt m * Real.sqrt m :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)
    _ = (m:ℝ) := Real.mul_self_sqrt hp.le
    _ = (m:ℝ)^(25/32:ℝ) * (m:ℝ)^(7/32:ℝ) := by
      rw [← Real.rpow_add hp, show (25/32:ℝ)+7/32 = 1 by norm_num, Real.rpow_one]
    _ ≤ ((q:ℝ)*T^2) * (m:ℝ)^(7/32:ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

/-- Infinitely many strict gains even on dyadic radii. At level one,
m = Y^4 is in our window and outside the old spike range for every Y > 1. -/
theorem strict_gain (Y : ℕ) (hY : 1 < Y) :
    Window 1 Y (Y^4) ∧ (1:ℝ)*(Y:ℝ)^2 < ((Y^4:ℕ):ℝ)^(25/32:ℝ) := by
  have hy : 1 < (Y:ℝ) := by exact_mod_cast hY
  have h4 : 1 < (Y:ℝ)^4 := one_lt_pow₀ hy (by decide)
  have hr : Real.sqrt ((Y:ℝ)^4) = (Y:ℝ)^2 := by
    rw [show (Y:ℝ)^4 = ((Y:ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  constructor
  · unfold Window error27
    rw [Nat.gcd_one_left, Nat.cast_one, Real.sqrt_one, one_mul, div_one, Nat.cast_pow, hr]
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow h4.le (by norm_num))
  · rw [one_mul, Nat.cast_pow, ← hr, Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt h4 (by norm_num)

/-- Full analytic lower line on the window, with its actual horizontal
coefficient, spectral parameter, and sum over the closed subtype. -/
theorem ens_window (p : Transfer38.Printed27) (s : P39.Selected39) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m → Window q T m →
    ∃ (F : Review207.Budget.Fold.Journal.Family) (t r : ℕ → ℂ),
      PeterssonONB q F ∧
      (∀ j, 1/4 + t j ^ 2 = (F.ev j : ℂ)) ∧
      (∀ j, ‖t j‖ ≤ T → ∀ w : ℍ,
        Z216.Fold.Print.T17.mode (Z216.Fold.Print.T17.lineAt (F.form j) w) m =
          r j * W0 (Complex.I * t j) (4 * Real.pi * m * w.im)) ∧
      (∑' j : {i : ℕ // ‖t i‖ ≤ T},
        (m : ℝ) * ‖r j‖ ^ 2 / ‖Complex.cosh (Real.pi * t j)‖) ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (7/32 : ℝ) := by
  intro ε hε
  obtain ⟨C,_,h⟩ := on_window p hε
  refine ⟨C, ?_⟩
  intro q hq T hT m hm hw
  obtain ⟨A,_,a,_⟩ := P39.chart_basis s hq (w:=q) (σ:=1) (Or.inl ⟨rfl,rfl⟩)
  refine ⟨A.fullList a.basis.discrete, fun i ↦ spec (A.ev i),
    fun i ↦ B4.rhoInfinity (A.ev i) (A.form i) m,
    a.basis.canonical.full_onb a.basis.full, fun i ↦ spec_sq (A.ev i),
    fun i _ ↦ B4.read704 a i hm, ?_⟩
  rw [show (7/32:ℝ) = 2*(7/64) by norm_num]
  exact (B4.window_eq a hT m).trans_le (h q hq T hT m hm hw A a)

/-- Only the lower line on dyadic radii starting at 2 and strictly outside
the gcd window. The paper can choose its own ONB after the frequency. -/
def DyadicTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ k : ℕ,
    let Y := (2:ℝ)^(k+1)
    ∀ m : ℕ, 1 ≤ m → Y^2 * (m:ℝ)^(7/32:ℝ) < error27 q m →
    ∃ F : Review207.Budget.Fold.Journal.Family, PeterssonONB q F ∧
      ∀ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖spec (F.ev i)‖ ≤ Y) →
      B4.moment F.ev F.form S m ≤
        C * ((q:ℝ)*Y*m)^ε * Y^2 * (m:ℝ)^(2*(7/64):ℝ)

theorem restrict_journal (src : B4.JournalTail) : DyadicTail := by
  intro ε hε
  obtain ⟨C,h⟩ := src ε hε
  refine ⟨C, ?_⟩
  intro q hq k Y m hm ht
  have hy : ((2^(k+1):ℕ):ℝ) = Y := by simp [Y]
  have old : (q:ℝ)*Y^2 < (m:ℝ)^(25/32:ℝ) :=
    lt_of_not_ge (fun hs ↦ ht.not_ge (spike_subset hq hm hs))
  have h' := h q hq (2^(k+1)) (Nat.one_le_iff_ne_zero.mpr (by positivity)) m hm
  rw [hy] at h'
  exact h' old

/-- At the next dyadic radius use T17 on the closed window and the
restricted BHM estimate only on its strict complement. Transfer back to the
real radius by positivity, with a uniform factor 4 * 2^ε. -/
theorem finite_of_dyadic (p : Transfer38.Printed27) (s : P39.Selected39)
    (src : DyadicTail) : B4.Finite215 s := by
  intro ε hε
  obtain ⟨M,hM,inner⟩ := on_window p hε
  obtain ⟨C,outer⟩ := src ε hε
  let D := max C M
  have hD : 0 ≤ D := hM.trans (le_max_right _ _)
  refine ⟨D * (2:ℝ)^ε * 4, ?_⟩
  intro q hq T hT m hm
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near hT (by norm_num : (1:ℝ) < 2)
  let Y := (2:ℝ)^(k+1)
  have ty : T ≤ Y := hi.le
  have hy : 1 ≤ Y := hT.trans ty
  have yt : Y ≤ 2*T := by
    unfold Y
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left lo (by norm_num)
  have ht : 0 < T := zero_lt_one.trans_le hT
  have yp : 0 < Y := ht.trans_le ty
  have qp := NeZero.pos q
  refine (B4.monotone_window (B4.refAt s q) hT ty m).trans ?_
  calc
    _ ≤ D * ((q:ℝ)*Y*m)^ε * Y^2 * (m:ℝ)^(2*(7/64):ℝ) := by
      rcases lt_or_ge (Y^2 * (m:ℝ)^(7/32:ℝ)) (error27 q m) with h|h
      · obtain ⟨F,hF,est⟩ := outer q qp k m hm h
        obtain ⟨S,cut,eq⟩ := B4.transport s hF hy hm
        exact (eq.trans_le (est S cut)).trans (by gcongr; exact le_max_left _ _)
      · exact (inner q qp Y hy m hm h _ (B4.refAt s q)).trans
          (by gcongr; exact le_max_right _ _)
    _ ≤ D * ((q:ℝ)*(2*T)*m)^ε * (2*T)^2 * (m:ℝ)^(2*(7/64):ℝ) := by gcongr
    _ = _ := by
      rw [show (q:ℝ)*(2*T)*m = 2*((q:ℝ)*T*m) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      ring

theorem printed_of_dyadic (p : Transfer38.Printed27) (s : P39.Selected39)
    (src : DyadicTail) : B4.Printed215 := by
  intro ε hε
  obtain ⟨C,h⟩ := finite_of_dyadic p s src ε hε
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let : NeZero q := NeZero.of_pos hq
  have a := B4.refAt s q
  refine ⟨(B4.refBook s q).fullList a.basis.discrete,
    a.basis.canonical.full_onb a.basis.full, ?_⟩
  intro S cut
  have e : S = mc17 a.basis.discrete T := Finset.ext fun i ↦
    (cut i).trans (mc17_iff a.basis.discrete (a.basis.pos i) hT).symm
  rw [e]
  exact h q T hT m hm

theorem ens215_of_dyadic (p : Transfer38.Printed27) (s : P39.Selected39)
    (src : DyadicTail) : MichelA13.ENS215 :=
  B4.ens215_of_finite s (finite_of_dyadic p s src)

#print axioms strict_gain
#print axioms ens_window
#print axioms spike_subset
#print axioms restrict_journal
#print axioms printed_of_dyadic
#print axioms ens215_of_dyadic
end B13
end GoldbachBelowTwo.Hydra051.Independent
