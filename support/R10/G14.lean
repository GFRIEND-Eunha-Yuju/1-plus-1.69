import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G14
open Paper39 WitnessMove P39

/- Topacogullari, Acta Arith. 181 (2017), pp. 150 and 153, Lemma 2.7.
   At infinity use I, with denominator w=q in the representative 1/q.
   The character is trivial, q₀=1, κ=0. Only the positive frequency is used. -/

/-- First line. The coefficient of W is the sampled coefficient of √y K divided
by 2√n. Index j runs through the original basis, with all multiplicities. -/
def First (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      let t : ℕ → ℂ := fun j =>
        if (D q).ev j < 1/4 then -Complex.I * (Real.sqrt (1/4 - (D q).ev j) : ℂ)
        else (Real.sqrt ((D q).ev j - 1/4) : ℂ)
      (∑' j : ℕ, if ‖t j‖ ≤ T then
        (1 + ‖t j‖)^0 / (Complex.cosh (Real.pi * t j)).re *
          ‖sampleDI ((D q).ev j) ((D q).form j) n / (2 * (Real.sqrt n : ℂ))‖^2 * n
        else 0) ≤
      M * (T^2 + ((q:ℝ) * n * T)^ε * Real.sqrt ((q.gcd n : ℝ) * 1) *
        (q.gcd (q / q) : ℝ) * (Real.sqrt n / q))

/-- Third line. The coefficient read from the width-one q-expansion must be
divided by (4πn)^(k/2) before squaring. Fin starts at zero. -/
def Third (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ (Finset.Icc 2 ⌊T⌋₊).filter Even, ∑ j : Fin ((D.atQ q).H.dim k),
        ((k-1).factorial : ℝ) *
          ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ((D.atQ q).H.form k j)) /
            (((4 * Real.pi * n : ℝ) : ℂ) ^ (k / 2))‖^2 * n) ≤
      H * (T^2 + ((q:ℝ) * n * T)^ε * Real.sqrt ((q.gcd n : ℝ) * 1) *
        (q.gcd (q / q) : ℝ) * (Real.sqrt n / q))

variable (D : Original.Bases) (q : ℕ) [NeZero q] (T : ℝ) (n : ℕ)

/-- Only the cusp gcd disappears. No coprimality of q and n is required. -/
theorem infinity_rhs (ε : ℝ) :
    T^2 + ((q:ℝ) * n * T)^ε * Real.sqrt ((q.gcd n : ℝ) * 1) *
      (q.gcd (q / q) : ℝ) * (Real.sqrt n / q) =
    T^2 + ((q:ℝ) * n * T)^ε * Real.sqrt (q.gcd n) * Real.sqrt n / q := by
  rw [Nat.div_self (NeZero.pos q), Nat.gcd_one_right, Nat.cast_one, mul_one, mul_one,
    ← mul_div_assoc]

/-- Identify the closed spectral window and each of its Whittaker coefficients.
Outside that finite window the displayed series vanishes term by term. -/
theorem first_sum (hT : 1 ≤ T) (hn : 1 ≤ n) :
    let t : ℕ → ℂ := fun j =>
      if (D q).ev j < 1/4 then -Complex.I * (Real.sqrt (1/4 - (D q).ev j) : ℂ)
      else (Real.sqrt ((D q).ev j - 1/4) : ℂ)
    (∑' j : ℕ, if ‖t j‖ ≤ T then
      (1 + ‖t j‖)^0 / (Complex.cosh (Real.pi * t j)).re *
        ‖sampleDI ((D q).ev j) ((D q).form j) n / (2 * (Real.sqrt n : ℂ))‖^2 * n
      else 0) =
    ∑ j ∈ mc17 ((D.atQ q).S.base (D.atQ q).H).discrete T,
      (n:ℝ) * ‖(D.atQ q).S.F.rhoW j 1 n‖^2 /
        (Complex.cosh (Real.pi * (D.atQ q).S.t j)).re := by
  intro t
  let A := D.atQ q
  have E : A.S.F.ev = (D q).ev ∧ A.S.F.form = (D q).form :=
    (at_level (D q).rows.catalogue.data).choose_spec
  have et : t = A.S.t := by rw [A.branch, E.1]; rfl
  have mem (j : ℕ) : j ∈ mc17 (A.S.base A.H).discrete T ↔ ‖t j‖ ≤ T := by
    rw [et, R9.F02.mem_window _ _ hT]
  rw [tsum_eq_sum (s := mc17 (A.S.base A.H).discrete T)
    (fun j hj => ite_eq_right (mt (mem j).mpr hj))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have rho : sampleDI ((D q).ev j) ((D q).form j) n / (2 * (Real.sqrt n : ℂ)) =
      A.S.F.rhoW j 1 n := by
    rw [← E.1, ← E.2]
    exact A.S.sample A.H j hn
  rw [ite_eq_left ((mem j).mp hj), pow_zero, rho, et]
  dsimp only [A]
  ring

/-- Unpack the dependent index into all even k in [2,T] and all their rows. -/
theorem third_sum (F : Maa) (K : HolData) :
    (∑ k ∈ (Finset.Icc 2 ⌊T⌋₊).filter Even, ∑ j : Fin (K.dim k),
      ((k-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form k j)) /
          (((4 * Real.pi * n : ℝ) : ℂ) ^ (k / 2))‖^2 * n) =
    ∑ i ∈ hc17 (table F K) T, ((i.1.val-1).factorial : ℝ) *
      ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2)) /
        holoScale i.1.val n‖^2 * n := by
  symm
  rw [hc_sigma, Finset.sum_sigma]
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [below, Finset.mem_preimage, Finset.mem_range, Nat.lt_succ_iff] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨k.property.2.1, hk⟩, k.property.1⟩
  · intro k _ l _ e
    exact Subtype.ext e
  · intro k hk
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hk
    obtain ⟨h2, ht⟩ := Finset.mem_Icc.mp hr
    refine ⟨⟨k, he, h2, rfl⟩, ?_, rfl⟩
    simpa only [below, Finset.mem_preimage, Finset.mem_range, Nat.lt_succ_iff] using ht
  · intro k _
    rfl

/-- Restriction to natural heights costs nothing. The two constants are
chosen before the level, the height and the frequency. -/
theorem point_of_lines (m : First D) (h : Third D) : R9.Original.Point D := by
  intro ε hε
  obtain ⟨M, _, mε⟩ := m ε hε
  obtain ⟨H, _, hε'⟩ := h ε hε
  refine ⟨M, H, ?_⟩
  intro q hq A N hN n hn
  have ht : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have x := mε q N ht n hn
  have y := hε' q N ht n hn
  dsimp only at x
  rw [first_sum D q N n ht hn, infinity_rhs] at x
  rw [third_sum N n A.S.F A.H, infinity_rhs] at y
  exact ⟨x, y⟩

omit [NeZero q] in
/-- Ceiling a real height enlarges the main and error terms by at most
2² and 2^ε, respectively. The extra 1 permits an arbitrary signed input C. -/
theorem ceil_cost (ε C : ℝ) (hε : 0 < ε) (hT : 1 ≤ T) :
    C * B3.majorant q n ⌈T⌉₊ ε ≤
      (|C| * (2^2 + (2:ℝ)^ε) + 1) * B3.majorant q n T ε := by
  have hpos : 0 < T := one_pos.trans_le hT
  have hceil : (⌈T⌉₊ : ℝ) ≤ 2*T := by
    linarith [Nat.ceil_lt_add_one hpos.le]
  refine (B3.cost q n C hε hpos (by norm_num : (0:ℝ) < 2)
    (Nat.cast_nonneg ⌈T⌉₊) hceil).trans ?_
  apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
  unfold B3.majorant
  positivity

/-- Recover the whole real closed window, including imaginary spectral parameters. -/
theorem first_of_point (p : R9.Original.Point D) : First D := by
  intro ε hε
  obtain ⟨M, H, e⟩ := p ε hε
  refine ⟨|M| * (2^2 + (2:ℝ)^ε) + 1, by positivity, ?_⟩
  intro q hq T hT n hn
  have hc := Nat.le_ceil T
  have hN : 1 ≤ ⌈T⌉₊ := Nat.ceil_pos.mpr (one_pos.trans_le hT)
  let A := D.atQ q
  have bound := (e q ⌈T⌉₊ hN n hn).1
  dsimp only
  rw [first_sum D q T n hT hn, infinity_rhs]
  refine le_trans ?_ (bound.trans (ceil_cost q T n ε M hε hT))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    apply (R9.F02.mem_window A.S A.H (hT.trans hc) j).mpr
    exact ((R9.F02.mem_window A.S A.H hT j).mp hj).trans hc
  · intro j _ _
    have hd : 0 < (Complex.cosh (Real.pi * A.S.t j)).re := by
      rw [R6.Sources.cosh_param]
      exact B3.denominator_pos ((A.S.base A.H).pos j)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) hd.le

/-- The weight cut is closed, even when T is exactly an even integer. -/
theorem third_of_point (p : R9.Original.Point D) : Third D := by
  intro ε hε
  obtain ⟨M, H, e⟩ := p ε hε
  refine ⟨|H| * (2^2 + (2:ℝ)^ε) + 1, by positivity, ?_⟩
  intro q hq T hT n hn
  have hc := Nat.le_ceil T
  have hN : 1 ≤ ⌈T⌉₊ := Nat.ceil_pos.mpr (one_pos.trans_le hT)
  let A := D.atQ q
  have bound := (e q ⌈T⌉₊ hN n hn).2
  rw [third_sum T n A.S.F A.H, infinity_rhs]
  refine le_trans ?_ (bound.trans (ceil_cost q T n ε H hε hT))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact (hc17_iff i).mpr (((hc17_iff i).mp hi).trans hc)
  · intro i _ _
    positivity

/-- Precisely the two discrete, positive-frequency lines at infinity for
the given bases. No continuous-spectrum estimate is assumed or concluded. -/
theorem point_iff : First D ∧ Third D ↔ R9.Original.Point D := by
  constructor
  · rintro ⟨m, h⟩
    exact point_of_lines D m h
  · intro p
    exact ⟨first_of_point D p, third_of_point D p⟩

#print axioms infinity_rhs
#print axioms first_sum
#print axioms third_sum
#print axioms point_of_lines
#print axioms ceil_cost
#print axioms first_of_point
#print axioms third_of_point
#print axioms point_iff
end G14
end R10
end GoldbachBelowTwo.Hydra051.Independent
