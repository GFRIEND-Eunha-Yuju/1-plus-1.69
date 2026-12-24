import Page151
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
namespace B9

/-! T17, Acta Arith. 181.2 (2017), §2.3, p.150, weight zero.
The parameter has no branch restriction. The two coefficients at k and -k
are independent. The index k in a prefix runs from 1 through N. -/

variable {x : ℝ} {t : ℂ} {r : ℤ → ℂ} {g : ℍ → ℂ}

theorem branches (ht : 1/4 + t ^ 2 = (x : ℂ)) : t = spec x ∨ t = -spec x :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel (ht.trans (spec_sq x).symm))

theorem radial_eq (ht : 1/4 + t ^ 2 = (x : ℂ)) (u : ℝ) :
    W0 (Complex.I * t) u = W0 (Complex.I * spec x) u := by
  rcases branches ht with h | h
  · rw [h]
  · rw [h, mul_neg, W0, W0, Review207.Scalar216.besselK_even]

/-- A two-sided finite sum split by newly inserted endpoints, including N = 0. -/
theorem signed_prefix (a : ℤ → ℂ) (N : ℕ) :
    ∑ m ∈ Review200.PrintedRaw.window N, a m =
      a 0 + ∑ j ∈ Finset.range N, (a (↑(j+1)) + a (-↑(j+1))) := by
  induction N with
  | zero => simp [Review200.PrintedRaw.window]
  | succ N ih =>
    have e : Review200.PrintedRaw.window (N+1) =
        insert (↑(N+1) : ℤ) (insert (-↑(N+1) : ℤ) (Review200.PrintedRaw.window N)) := by
      ext m
      simp only [Review200.PrintedRaw.window, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hp : (↑(N+1) : ℤ) ∉ insert (-↑(N+1) : ℤ) (Review200.PrintedRaw.window N) := by
      simp only [Review200.PrintedRaw.window, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : (-↑(N+1) : ℤ) ∉ Review200.PrintedRaw.window N := by
      simp only [Review200.PrintedRaw.window, Finset.mem_Icc]
      omega
    rw [e, Finset.sum_insert hp, Finset.sum_insert hn, ih, Finset.sum_range_succ]
    ring

/-- At weight zero the same W factor multiplies both signs. -/
def wave (t : ℂ) (r : ℤ → ℂ) (w : ℍ) (k : ℕ) : ℂ :=
  W0 (Complex.I * t) (4 * Real.pi * k * w.im) *
    (r k * eAdd ((k : ℝ) * w.re) + r (-(k : ℤ)) * eAdd (-((k : ℝ) * w.re)))

/-- Ordinary convergence of the single series of pairs. -/
def Fourier (t : ℂ) (r : ℤ → ℂ) (g : ℍ → ℂ) : Prop :=
  ∀ w : ℍ, Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, wave t r w (j+1))
    atTop (𝓝 (g w))

theorem poly_eq (ht : 1/4 + t ^ 2 = (x : ℂ)) (r : ℤ → ℂ) (w : ℍ) (N : ℕ) :
    Review200.PrintedRaw.poly 0 (mode150 x r w.im) (Review200.PrintedRaw.window N) w.re =
      ∑ j ∈ Finset.range N, wave t r w (j+1) := by
  rw [Review200.PrintedRaw.poly, zero_add, signed_prefix]
  have h0 : mode150 x r w.im 0 = 0 := by simp [mode150]
  rw [h0, zero_mul, zero_add]
  refine Finset.sum_congr rfl ?_
  intro j _
  have nz : (↑(j+1) : ℤ) ≠ 0 := by omega
  simp only [wave, radial_eq ht, mode150, ite_eq_right nz, ite_eq_right (neg_ne_zero.mpr nz),
    Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_mul]
  ring

theorem sym_of_fourier (ht : 1/4 + t ^ 2 = (x : ℂ)) (h : Fourier t r g) :
    Sym150 x r g := by
  intro y hy u
  let w := Review200.PrintedRaw.line y hy u
  have hi : w.im = y := by simp [w, Review200.PrintedRaw.line]
  have hr : w.re = u := by simp [w, Review200.PrintedRaw.line]
  have e := fun N ↦ poly_eq ht r w N
  simp only [hi, hr] at e
  simp_rw [e]
  exact h w

/-- Each eigenfunction may have its own complex square root. -/
theorem expansion_of_fourier {A : Maa} {σ : SL2R}
    (h : ∀ i, ∃ t : ℂ, 1/4 + t ^ 2 = (A.ev i : ℂ) ∧
      Fourier t (A.rhoW i σ) (fun w ↦ A.form i (σ • w))) :
    Audit236.Expansion A σ := by
  intro i
  obtain ⟨t, ht, hf⟩ := h i
  exact sym_of_fourier ht hf

/-- The full signed summand in the paper, extended by zero only at m = 0. -/
def term (t : ℂ) (r : ℤ → ℂ) (w : ℍ) (m : ℤ) : ℂ :=
  if m = 0 then 0 else
    r m * W0 (Complex.I * t) (4 * Real.pi * |(m : ℝ)| * w.im) * eAdd ((m : ℝ) * w.re)

theorem term_eq (ht : 1/4 + t ^ 2 = (x : ℂ)) (r : ℤ → ℂ) (w : ℍ) (m : ℤ) :
    term t r w m = mode150 x r w.im m * eAdd ((m : ℝ) * w.re) := by
  by_cases h : m = 0
  · simp [term, mode150, h]
  simp [term, mode150, h, radial_eq ht]

/-- An unordered series interpretation of the printed display also suffices. -/
theorem fourier_of_signed (ht : 1/4 + t ^ 2 = (x : ℂ))
    (h : ∀ w : ℍ, HasSum (term t r w) (g w)) : Fourier t r g := by
  intro w
  have e := (h w).comp Review200.PrintedRaw.window_top
  simp_rw [← poly_eq ht]
  simp only [Review200.PrintedRaw.poly, zero_add]
  simp only [term_eq ht] at e
  exact e

/-- With positive eigenvalue, ordinary paired convergence on all heights
implies the unordered sum by the project's Whittaker height comparison. -/
theorem signed_of_fourier (hx : 0 < x) (ht : 1/4 + t ^ 2 = (x : ℂ))
    (h : Fourier t r g) (w : ℍ) : HasSum (term t r w) (g w) := by
  exact ((sym_of_fourier ht h).sum hx w).congr_fun (term_eq ht r w)

theorem expansion_of_signed {A : Maa} {σ : SL2R}
    (h : ∀ i, ∃ t : ℂ, 1/4 + t ^ 2 = (A.ev i : ℂ) ∧
      ∀ w : ℍ, HasSum (term t (A.rhoW i σ) w) (A.form i (σ • w))) :
    Audit236.Expansion A σ := by
  apply expansion_of_fourier
  intro i
  obtain ⟨t, ht, hs⟩ := h i
  exact ⟨t, ht, fourier_of_signed ht hs⟩

/-- Reflection is in the local chart of the cusp. -/
def mirror (w : ℍ) : ℍ := Review200.PrintedRaw.line w.im w.im_pos (-w.re)

theorem reflected (h : Fourier t r g) :
    Fourier t (fun m ↦ r (-m)) (fun w ↦ g (mirror w)) := by
  intro w
  have e (k : ℕ) : wave t (fun m ↦ r (-m)) w k = wave t r (mirror w) k := by
    have hi : (mirror w).im = w.im := by simp [mirror, Review200.PrintedRaw.line]
    have hr : (mirror w).re = -w.re := by simp [mirror, Review200.PrintedRaw.line]
    simp only [wave, hi, hr, mul_neg, neg_neg]
    ring
  simp_rw [e]
  exact h (mirror w)

theorem scaled (h : Fourier t r g) (c : ℂ) :
    Fourier t (fun m ↦ c * r m) (fun w ↦ c * g w) := by
  intro w
  have e (k : ℕ) : wave t (fun m ↦ c * r m) w k = c * wave t r w k := by
    unfold wave
    ring
  simp_rw [e, ← Finset.mul_sum]
  exact (h w).const_mul c

/-- The criterion to fold negative coefficients. Use c = 1 for even and
c = -1 for odd. No constraint on the unused zeroth coefficient. -/
theorem parity_iff (hx : 0 < x) (ht : 1/4 + t ^ 2 = (x : ℂ)) (h : Fourier t r g) (c : ℂ) :
    (∀ w, g (mirror w) = c * g w) ↔ (∀ m : ℤ, m ≠ 0 → r (-m) = c * r m) := by
  constructor
  · intro he m hm
    have hr := reflected h
    simp_rw [he] at hr
    exact EKBlock.sym_unique hx hm (sym_of_fourier ht hr) (sym_of_fourier ht (scaled h c))
  · intro he w
    have e (j : ℕ) : wave t (fun m ↦ r (-m)) w (j+1) =
        wave t (fun m ↦ c * r m) w (j+1) := by
      have hn : (↑(j+1) : ℤ) ≠ 0 := by omega
      dsimp only [wave]
      rw [he _ (neg_ne_zero.mpr hn), he _ hn]
    have hr := reflected h w
    simp_rw [e] at hr
    exact tendsto_nhds_unique hr (scaled h c w)

/-- Two independently converging ordinary tails also yield the paired series.
Only their sum is identified with the value at the point. -/
theorem fourier_of_tails (h : ∀ w : ℍ, ∃ p n : ℂ, p + n = g w ∧
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, term t r w (↑(j+1))) atTop (𝓝 p) ∧
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, term t r w (-↑(j+1))) atTop (𝓝 n)) :
    Fourier t r g := by
  intro w
  obtain ⟨p, n, e, hp, hn⟩ := h w
  have hw (j : ℕ) : wave t r w (j+1) =
      term t r w (↑(j+1)) + term t r w (-↑(j+1)) := by
    have nz : (↑(j+1) : ℤ) ≠ 0 := by omega
    simp only [wave, term, ite_eq_right nz, ite_eq_right (neg_ne_zero.mpr nz),
      Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j+1)),
      neg_mul]
    ring
  simp_rw [hw, Finset.sum_add_distrib, ← e]
  exact hp.add hn

/-- A test of the logical scope of the Fourier assumption only. A single
positive frequency gives no reflection eigenvalue. No automorphy is asserted. -/
theorem single_frequency :
    ∃ (a : ℤ → ℂ) (f : ℍ → ℂ), Fourier 0 a f ∧ Sym150 (1/4) a f ∧
      ∀ c : ℂ, ¬ ∀ w : ℍ, f (mirror w) = c * f w := by
  let a : ℤ → ℂ := fun m ↦ if m = 1 then 1 else 0
  let f : ℍ → ℂ := fun w ↦ wave 0 a w 1
  have hf : Fourier 0 a f := by
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    symm
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
    · intro j _ hj
      have hp : (↑(j+1) : ℤ) ≠ 1 := by omega
      have hn : (-↑(j+1) : ℤ) ≠ 1 := by omega
      simp only [wave, a, ite_eq_right hp, ite_eq_right hn, zero_mul, add_zero, mul_zero]
  have ht : 1/4 + (0 : ℂ) ^ 2 = ((1/4 : ℝ) : ℂ) := by norm_num
  refine ⟨a, f, hf, sym_of_fourier ht hf, ?_⟩
  intro c hc
  have eq := (parity_iff (by norm_num) ht hf c).mp hc (-1) (by norm_num)
  norm_num [a] at eq

/-- Recover either signed coefficient by a horizontal integral at some
height. The chosen height avoids possible zeros of the radial factor. -/
theorem recover (hx : 0 < x) (ht : 1/4 + t ^ 2 = (x : ℂ)) (h : Fourier t r g)
    {m : ℤ} (hm : m ≠ 0) :
    ∃ (y : ℝ) (hy : 0 < y), W0 (Complex.I * t) (4 * Real.pi * m.natAbs * y) ≠ 0 ∧
      (∫ u in (0 : ℝ)..1, g (Review200.PrintedRaw.line y hy u) * eAdd (-(m : ℝ) * u)) /
        W0 (Complex.I * t) (4 * Real.pi * m.natAbs * y) = r m := by
  obtain ⟨y, hy, hw⟩ := EKBlock.height_ne hx hm
  have hs := sym_of_fourier ht h
  refine ⟨y, hy, ?_⟩
  rw [radial_eq ht]
  refine ⟨hw, (div_eq_iff hw).mpr ?_⟩
  have e := extract (a := mode150 x r y) (v := fun u ↦ g (Review200.PrintedRaw.line y hy u))
    (fun u _ ↦ by simpa only [sub_zero] using (hs y hy).hasSum (hs.abs hx hy) u) m
  simpa only [mode150, ite_eq_right hm] using e

#print axioms signed_prefix
#print axioms sym_of_fourier
#print axioms expansion_of_fourier
#print axioms expansion_of_signed
#print axioms fourier_of_tails
#print axioms signed_of_fourier
#print axioms parity_iff
#print axioms single_frequency
#print axioms recover
end B9
end GoldbachBelowTwo.Hydra051.Independent
