import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace H11

abbrev W := Weights false
abbrev Ix (H : HolData) (k : W) := Fin (H.dim k.val)

/-- Normalization used in the DI columns. -/
def scale (k : W) (m : ℕ) : ℂ :=
  (((m : ℝ) ^ (-(((k.val : ℝ) - 1) / 2)) : ℝ) : ℂ)

def col (H : HolData) (σ : SL2R) (k : W) (m : ℕ) (j : Ix H k) : ℂ :=
  scale k m * P39.slashCoeff H σ k j m

def weight (k : W) (f : ℝ → ℂ) : ℂ :=
  Complex.Gamma (k.val : ℂ) / ((4 * Real.pi : ℝ) : ℂ) ^ k.val *
    Z216.Fold.Print.holo f k.val

def pairing {ι : Type} [Fintype ι] (X Y : ι → ℂ) : ℂ :=
  ∑ j, conj (X j) * Y j

variable {q : ℕ} [NeZero q]

def entry (q : ℕ) [NeZero q] (H : HolData) (k : W) (h n : ℕ) : ℂ :=
  pairing (col H 1 k h) (col H (fricke q (NeZero.pos q)) k n)

def row (q : ℕ) [NeZero q] (H : HolData) (b : Bool) (f : ℝ → ℂ)
    (h n : ℕ) (k : W) : ℂ :=
  if b then 0 else weight k f * entry q H k h n

theorem term_eq (k : W) (h n : ℕ) (f : ℝ → ℂ) (u v : ℂ) :
    B7.qTerm k.val h n f u v =
      weight k f * (conj (scale k h * u) * (scale k n * v)) := by
  unfold B7.qTerm B7.denominator weight scale
  rw [G06.gamma_weight, Real.mul_rpow (Nat.cast_nonneg h) (Nat.cast_nonneg n),
    Real.rpow_neg (Nat.cast_nonneg h), Real.rpow_neg (Nat.cast_nonneg n),
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]
  simp only [Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem block_eq (q : ℕ) [NeZero q] (H : HolData) (h n : ℕ) (f : ℝ → ℂ) (k : W) :
    B7.qBlock (P39.slashCoeff H 1) (P39.slashCoeff H (fricke q (NeZero.pos q))) h n f k =
      weight k f * entry q H k h n := by
  unfold B7.qBlock entry pairing col
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => term_eq k h n f _ _)

theorem paper_hol (q : ℕ) [NeZero q] (H : HolData) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    R9.Paper.H H q b h n f = R10.Kuz.hol q H b h n f := by
  simp only [R9.Paper.H, R10.Kuz.hol, B7.qBlock, B7.qTerm, B7.denominator,
    P39.slashCoeff, G06.gamma_weight, Z216.Fold.Print.holo]

theorem hol_eq (q : ℕ) [NeZero q] (H : HolData) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    R10.Kuz.hol q H b h n f = ∑' k : W, row q H b f h n k := by
  rw [← paper_hol]
  cases b
  · simp only [R9.Paper.H, row, Bool.false_eq_true, ↓reduceIte]
    exact tsum_congr (block_eq q H h n f)
  · simp [R9.Paper.H, row]

/-- Good-prime action on a normalized column, with the divisor term zero
when the lower frequency is absent. -/
def step {ι : Type} (p m : ℕ) (X : ℕ → ι → ℂ) (i : ι) : ℂ :=
  X (p*m) i + if p ∣ m then X (m/p) i else 0

def Four (p h n : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  F (p*h) n + (if p ∣ h then F (h/p) n else 0) =
  F h (p*n) + (if p ∣ n then F h (n/p) else 0)

section Matrix
variable {ι : Type} [Fintype ι]

theorem transfer (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    pairing (fun i => ∑ j, M i j * x j) y =
    pairing x (fun j => ∑ i, conj (M i j) * y i) := by
  simp only [pairing, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem finite_four (p h n : ℕ) (X Y : ℕ → ι → ℂ) (M : Matrix ι ι ℂ)
    (L : ∀ i, step p h X i = ∑ j, M i j * X h j)
    (R : ∀ j, step p n Y j = ∑ i, conj (M i j) * Y n i) :
    Four p h n (fun a c => pairing (X a) (Y c)) := by
  have t : pairing (step p h X) (Y n) = pairing (X h) (step p n Y) := by
    rw [funext L, funext R]
    exact transfer M _ _
  unfold Four
  by_cases a : p ∣ h <;> by_cases c : p ∣ n <;>
    simpa only [pairing, step, a, c, ↓reduceIte, add_zero, map_add, add_mul,
      mul_add, Finset.sum_add_distrib] using t

end Matrix

/-- Two local column equations, using one matrix and its adjoint.
Only the inputs at h and n are needed. -/
def Dual (q : ℕ) [NeZero q] (H : HolData) (k : W) (p h n : ℕ) : Prop :=
  ∃ M : Matrix (Ix H k) (Ix H k) ℂ,
    (∀ i, step p h (col H 1 k) i = ∑ j, M i j * col H 1 k h j) ∧
    (∀ j, step p n (col H (fricke q (NeZero.pos q)) k) j =
      ∑ i, conj (M i j) * col H (fricke q (NeZero.pos q)) k n i)

variable {H : HolData} {k : W} {p h n : ℕ} {f : ℝ → ℂ}

theorem entry_four (d : Dual q H k p h n) : Four p h n (entry q H k) := by
  obtain ⟨M,L,R⟩ := d
  exact finite_four p h n _ _ M L R

theorem row_four (b : Bool) (f : ℝ → ℂ) (d : Dual q H k p h n) :
    Four p h n (fun a c => row q H b f a c k) := by
  cases b
  · have w := congrArg (fun z => weight k f * z) (show
      entry q H k (p*h) n + (if p ∣ h then entry q H k (h/p) n else 0) =
      entry q H k h (p*n) + (if p ∣ n then entry q H k h (n/p) else 0) from entry_four d)
    simpa [Four, row, mul_add, mul_ite] using w
  · simp [Four, row]

def trunc (q : ℕ) [NeZero q] (H : HolData) (b : Bool) (f : ℝ → ℂ)
    (S : Finset W) (a c : ℕ) : ℂ := ∑ w ∈ S, row q H b f a c w

private theorem sum_finset_four (b : Bool) (f : ℝ → ℂ) (S : Finset W)
    (d : ∀ w ∈ S, Four p h n (fun x y => row q H b f x y w)) : Four p h n (trunc q H b f S) := by
  unfold Four trunc
  by_cases a : p ∣ h <;> by_cases c : p ∣ n <;>
    simp only [a, c, ↓reduceIte, add_zero, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun w hw => by
      simpa only [Four, a, c, ↓reduceIte, add_zero] using d w hw

theorem trunc_four (b : Bool) (f : ℝ → ℂ) (S : Finset W)
    (d : ∀ w ∈ S, Dual q H w p h n) : Four p h n (trunc q H b f S) :=
  sum_finset_four b f S fun w hw => row_four b f (d w hw)

theorem row_sum (s : P39.Selected39) (a : B2.AreaHol q H) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (row q H b f h n) := by
  cases b
  · obtain ⟨o₁,o₂⟩ := B7.canonical_IW (B2.hol_of_area a)
    have hs : Summable (B7.qBlock (P39.slashCoeff H 1)
        (P39.slashCoeff H (fricke q (NeZero.pos q))) h n f) :=
      Summable.of_norm_bounded (B7.absolute s (B2.hol_of_area a) o₁ o₂ hh hn
        hf.1.continuous hf.2.1) (fun _ => norm_sum_le _ _)
    exact hs.congr fun w => block_eq q H h n f w
  · exact summable_zero

/-- The same relation for the exact signed R10 sum. Absolute convergence
comes from the holomorphic majorant, with no mixed trace input. -/
private theorem sum_four (s : P39.Selected39) (a : B2.AreaHol q H) (b : Bool)
    (hp : 0 < p) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (d : ∀ w : W, Four p h n (fun x y => row q H b f x y w)) :
    Four p h n (fun x y => R10.Kuz.hol q H b x y f) := by
  have lim (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
      Tendsto (fun S => trunc q H b f S x y) atTop (𝓝 (R10.Kuz.hol q H b x y f)) := by
    rw [hol_eq]
    exact (row_sum s a b hx hy hf).hasSum
  have L : Tendsto (fun S => if p ∣ h then trunc q H b f S (h/p) n else 0)
      atTop (𝓝 (if p ∣ h then R10.Kuz.hol q H b (h/p) n f else 0)) := by
    by_cases u : p ∣ h
    · simp only [ite_eq_left u]
      exact lim _ _ (Nat.div_pos (Nat.le_of_dvd hh u) hp) hn
    · simp only [ite_eq_right u]
      exact tendsto_const_nhds
  have R : Tendsto (fun S => if p ∣ n then trunc q H b f S h (n/p) else 0)
      atTop (𝓝 (if p ∣ n then R10.Kuz.hol q H b h (n/p) f else 0)) := by
    by_cases u : p ∣ n
    · simp only [ite_eq_left u]
      exact lim _ _ hh (Nat.div_pos (Nat.le_of_dvd hn u) hp)
    · simp only [ite_eq_right u]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique (((lim _ _ (Nat.mul_pos hp hh) hn).add L).congr'
    (Eventually.of_forall fun S => show
      trunc q H b f S (p*h) n + (if p ∣ h then trunc q H b f S (h/p) n else 0) =
      trunc q H b f S h (p*n) + (if p ∣ n then trunc q H b f S h (n/p) else 0)
      from sum_finset_four b f S fun w _ => d w)) ((lim _ _ hh (Nat.mul_pos hp hn)).add R)

/-- The same relation for the exact signed R10 sum. Absolute convergence
comes from the holomorphic majorant, with no mixed trace input. -/
theorem hol_four (s : P39.Selected39) (a : B2.AreaHol q H) (b : Bool)
    (hp : 0 < p) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (d : ∀ w : W, Dual q H w p h n) :
    Four p h n (fun x y => R10.Kuz.hol q H b x y f) :=
  sum_four s a b hp hh hn hf fun w => row_four b f (d w)

theorem scale_mul (k : W) (p m : ℕ) :
    scale k (p*m) = scale k p * scale k m := by
  unfold scale
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg m),
    Complex.ofReal_mul]

theorem scale_cancel (k : W) (hp : 0 < p) :
    scale k p * scale k p * (p : ℂ) ^ (k.val - 1) = 1 := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp
  have e : (↑(k.val - 1) : ℝ) = (k.val : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) k.property.2.1), Nat.cast_one]
  unfold scale
  rw [← Complex.ofReal_natCast p, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add h, ← Real.rpow_add h, e]
  rw [show -(((k.val : ℝ)-1)/2) + -(((k.val : ℝ)-1)/2) + ((k.val : ℝ)-1) = 0 by ring,
    Real.rpow_zero, Complex.ofReal_one]

theorem scale_lower (k : W) (hp : 0 < p) {m : ℕ} (u : p ∣ m) :
    scale k (p*m) * (p : ℂ) ^ (k.val - 1) = scale k (m/p) := by
  rw [scale_mul k p m]
  have e : scale k m = scale k p * scale k (m/p) := by
    rw [← scale_mul, Nat.mul_div_cancel' u]
  rw [e, ← mul_assoc, mul_right_comm, scale_cancel k hp, one_mul]

/-- Local q-expansion law of the classical, unnormalized Hecke operator. -/
def RawAt (H : HolData) (σ : SL2R) (k : W) (p m : ℕ)
    (M : Matrix (Ix H k) (Ix H k) ℂ) : Prop :=
  ∀ i, P39.slashCoeff H σ k i (p*m) +
    (if p ∣ m then (p : ℂ) ^ (k.val-1) * P39.slashCoeff H σ k i (m/p) else 0) =
    ∑ j, M i j * P39.slashCoeff H σ k j m

theorem normalize {m : ℕ} {σ : SL2R} {M : Matrix (Ix H k) (Ix H k) ℂ}
    (hp : 0 < p) (a : RawAt H σ k p m M) (i : Ix H k) :
    step p m (col H σ k) i = ∑ j, (scale k p * M i j) * col H σ k m j := by
  have e := congrArg (fun z => scale k (p*m) * z) (a i)
  rw [mul_add, mul_ite, mul_zero, Finset.mul_sum] at e
  unfold step col
  suffices t : (if p ∣ m then scale k (m/p) * P39.slashCoeff H σ k i (m/p) else 0) =
      (if p ∣ m then scale k (p*m) * ((p : ℂ) ^ (k.val-1) *
        P39.slashCoeff H σ k i (m/p)) else 0) by
    rw [t, e, scale_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  split
  · rename_i u
    rw [← mul_assoc, scale_lower k hp u]
  · rfl

/-- One Hermitian Hecke matrix in the given basis at both charts.
It is not necessary to choose an eigenbasis. -/
def Same (q : ℕ) [NeZero q] (H : HolData) (k : W) (p h n : ℕ) : Prop :=
  ∃ M : Matrix (Ix H k) (Ix H k) ℂ, M.IsHermitian ∧
    RawAt H 1 k p h M ∧ RawAt H (fricke q (NeZero.pos q)) k p n M

theorem dual_of_same (hp : 0 < p) (a : Same q H k p h n) :
    Dual q H k p h n := by
  obtain ⟨M,hm,L,R⟩ := a
  refine ⟨Matrix.of fun i j => scale k p * M i j, normalize hp L, ?_⟩
  intro j
  rw [normalize hp R j]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : conj (M i j) = M j i := congrArg (fun N : Matrix (Ix H k) (Ix H k) ℂ => N j i) hm
  change scale k p * M j i * _ = conj (scale k p * M i j) * _
  rw [map_mul, e, show conj (scale k p) = scale k p from Complex.conj_ofReal _]

theorem row_four_of_same (b : Bool) (f : ℝ → ℂ) (hp : 0 < p)
    (a : Same q H k p h n) :
    Four p h n (fun x y => row q H b f x y k) :=
  row_four b f (dual_of_same hp a)

theorem hol_four_of_same (s : P39.Selected39) (a : B2.AreaHol q H) (b : Bool)
    (hp : 0 < p) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (m : ∀ w : W, Same q H w p h n) :
    Four p h n (fun x y => R10.Kuz.hol q H b x y f) :=
  hol_four s a b hp hh hn hf fun w => dual_of_same hp (m w)

/-- The signed row is unchanged by replacing the Petersson frame. -/
theorem row_change (A B : R7.Level q) (b : Bool) (f : ℝ → ℂ) (k : W)
    (hh : 0 < h) (hn : 0 < n) :
    row q A.H b f h n k = row q B.H b f h n k := by
  cases b
  · simp only [row, Bool.false_eq_true, ↓reduceIte, ← block_eq]
    exact (B7.block_eq A.toPair B.toPair A.holI A.holW hh hn f k).trans
      (B7.block_eq B.toPair B.toPair B.holI B.holW hh hn f k).symm
  · rfl

theorem row_four_change (A B : R7.Level q) (b : Bool) (f : ℝ → ℂ)
    (hp : 0 < p) (hh : 0 < h) (hn : 0 < n) (m : Same q B.H k p h n) :
    Four p h n (fun x y => row q A.H b f x y k) := by
  have L : (if p ∣ h then row q A.H b f (h/p) n k else 0) =
      (if p ∣ h then row q B.H b f (h/p) n k else 0) := by
    split
    · rename_i u
      exact row_change A B b f k (Nat.div_pos (Nat.le_of_dvd hh u) hp) hn
    · rfl
  have R : (if p ∣ n then row q A.H b f h (n/p) k else 0) =
      (if p ∣ n then row q B.H b f h (n/p) k else 0) := by
    split
    · rename_i u
      exact row_change A B b f k hh (Nat.div_pos (Nat.le_of_dvd hn u) hp)
    · rfl
  simp only [Four]
  rw [L, R, row_change A B b f k (Nat.mul_pos hp hh) hn,
    row_change A B b f k hh (Nat.mul_pos hp hn)]
  exact row_four_of_same b f hp m

/-- Only the positive sign needs a Hecke action, and a separate auxiliary
Petersson frame may be used for each weight. -/
theorem level_four (s : Sieve) (A : R7.Level q) (b : Bool)
    (hp : 0 < p) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (m : b = false → ∀ w : W, ∃ B : R7.Level q, Same q B.H w p h n) :
    Four p h n (fun x y => R10.Kuz.hol q A.H b x y f) := by
  cases b
  · apply sum_four (selected (classical_large (unpack s))) A.area false hp hh hn hf
    intro w
    obtain ⟨B,t⟩ := m rfl w
    exact row_four_change A B false f hp hh hn t
  · simp [Four, R10.Kuz.hol]

end H11
end R11
end GoldbachBelowTwo.Hydra051.Independent
