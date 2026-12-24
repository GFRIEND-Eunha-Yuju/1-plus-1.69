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
namespace B7

/- T17 pp.150–151. The coefficients A below multiply e(mz) directly.
   There is no condition at m = 0. -/
abbrev Columns (K : HolData) := (k : Weights false) → Fin (K.dim k.val) → ℕ → ℂ

variable {q h n : ℕ} {K : HolData} {σ : SL2R} {A B : Columns K}

/-- Ordinary ordered positive-frequency expansions, with upper endpoint included. -/
def Ordered (K : HolData) (σ : SL2R) (A : Columns K) : Prop :=
  ∀ k i (w : ℍ), Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N,
    A k i m * Complex.exp (2 * Real.pi * Complex.I * (m:ℂ) * (w:ℂ)))
    atTop (𝓝 (slashH σ k.val (K.form k.val i) w))

theorem ordered_iff : Ordered K σ A ↔ P39.HolExpansion K σ A := by
  have shift (k : Weights false) (i : Fin (K.dim k.val)) (w : ℍ) (N : ℕ) :
      (∑ m ∈ Finset.Icc 1 N, A k i m *
        Complex.exp (2 * Real.pi * Complex.I * (m:ℂ) * (w:ℂ))) =
      ∑ d ∈ Finset.range N, hMode (fun j ↦ A k i (j+1)) w d := by
    symm
    refine Finset.sum_bij (fun d _ ↦ d+1) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_range] at hd
      rw [Finset.mem_Icc]
      omega
    · intro d _ e _ hde
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m-1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro d _
      simp only [hMode, Nat.cast_add, Nat.cast_one]
  constructor
  · intro e k i
    have ep : Pos150 (fun j ↦ A k i (j+1)) (slashH σ k.val (K.form k.val i)) := by
      intro w
      simpa only [shift] using e k i w
    exact ep.sum
  · intro e k i w
    simp only [shift]
    exact (e k i w).tendsto_sum_nat

/-- This scaling follows from the primitive column (0,1) of width q.
The corresponding proof in HolPhase64.lean is private. -/
theorem scalingW (hq : 0 < q) : IsScalingMatrix q (fricke q hq) := by
  let u : Review200.PrintedRaw.Lift := ⟨0, -1, 1, 0, by norm_num⟩
  have hw : (0 : ℤ) < q := by exact_mod_cast hq
  have hd : ∀ j : ℤ, (q : ℤ) ∣ u.c ^ 2 * j ↔ (q : ℤ) ∣ j := by simp [u]
  have he : u.mat * Projective59.diag q hw = fricke q hq := by
    ext i j
    fin_cases i <;> fin_cases j <;> change ent _ _ _ = ent _ _ _ <;>
      simp only [lsEnt_mul] <;>
      simp [u, Review200.PrintedRaw.Lift.mat, Projective59.diag, fricke, ent, div_eq_mul_inv]
  rw [← he]
  exact (Projective59.scale_diag u q hw hd (Bridge38.conj_iff q u)).1

theorem scale_ne (k : ℕ) (hn : 0 < n) : holoScale k n ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))

/-- Read any positive column by uniqueness. The input contains only ordinary limits. -/
theorem read_psi (p : Petersson (areaAt q) q K) (s : IsScalingMatrix q σ)
    (e : Ordered K σ A) (F : Maa) (k : Weights false) (i : Fin (K.dim k.val))
    (hn : 0 < n) :
    (table F K).psi k.val i σ n = A k i n / ((4 * Real.pi * n : ℝ) : ℂ)^(k.val / 2) := by
  let r : ℤ → ℂ := fun m ↦ A k i m.toNat / holoScale k.val m.toNat
  have hr : hsums k.val r (slashH σ k.val (K.form k.val i)) := by
    intro w
    refine (ordered_iff.mp e k i w).congr_fun ?_
    intro d
    simp only [r, Int.toNat_natCast, div_mul_cancel₀ _ (scale_ne k.val (Nat.succ_pos d))]
  have hu := q_unique ((p k).cusp i) s hr hn
  simp only [r, Int.toNat_natCast] at hu
  exact hu.symm

/-- Conversely every Petersson family provides such ordered series, and the
ordinary positive coefficients are exactly Mathlib's q-expansion coefficients. -/
theorem ordered_iff_coeff (p : Petersson (areaAt q) q K) (s : IsScalingMatrix q σ) :
    Ordered K σ A ↔ ∀ k i (n : ℕ), 0 < n → A k i n = P39.slashCoeff K σ k i n := by
  constructor
  · intro e k i n hn
    let F : Maa := ⟨0, 0, 0⟩
    have hu := read_psi p s e F k i hn
    simp only [table, psiQ, Int.toNat_natCast] at hu
    exact (div_left_inj₀ (scale_ne k.val hn)).mp hu.symm
  · intro he
    apply ordered_iff.mpr
    intro k i w
    refine (P39.slashExpansion p s k i w).congr_fun ?_
    intro d
    rw [he k i (d+1) (Nat.succ_pos d)]

/-- The literal p.150 series uses psi(m) times (4 pi m)^(k/2). -/
def Printed (K : HolData) (σ : SL2R) (ψ : Columns K) : Prop :=
  Ordered K σ (fun k i m ↦ ψ k i m * ((4 * Real.pi * m : ℝ) : ℂ)^(k.val / 2))

theorem printed_iff (p : Petersson (areaAt q) q K) (s : IsScalingMatrix q σ)
    (F : Maa) {ψ : Columns K} :
    Printed K σ ψ ↔ ∀ k i (n : ℕ), 0 < n → ψ k i n = (table F K).psi k.val i σ n := by
  rw [Printed, ordered_iff_coeff p s]
  refine forall_congr' fun k ↦ forall_congr' fun i ↦ forall_congr' fun n ↦
    forall_congr' fun hn ↦ ?_
  simp only [table, psiQ, Int.toNat_natCast, P39.slashCoeff]
  exact (eq_div_iff (scale_ne k.val hn)).symm

variable [NeZero q]

theorem canonical_IW (p : Petersson (areaAt q) q K) :
    Ordered K 1 (P39.slashCoeff K 1) ∧
    Ordered K (fricke q (NeZero.pos q)) (P39.slashCoeff K (fricke q (NeZero.pos q))) :=
  ⟨ordered_iff.mpr (P39.slashExpansion p (charts (NeZero.pos q)).1),
   ordered_iff.mpr (P39.slashExpansion p (scalingW (NeZero.pos q)))⟩

/-- No phase at W. The project chart J picks up the positive translation. -/
theorem read_IW (p : Petersson (areaAt q) q K)
    (a : Ordered K 1 A) (b : Ordered K (fricke q (NeZero.pos q)) B)
    (F : Maa) (k : Weights false) (i : Fin (K.dim k.val)) (hh : 0 < h) (hn : 0 < n) :
    (table F K).psi k.val i 1 h = A k i h / holoScale k.val h ∧
    (table F K).psi k.val i (fricke q (NeZero.pos q)) n = B k i n / holoScale k.val n ∧
    (table F K).psi k.val i (sigmaCusp q 1) n =
      eAdd ((n:ℝ)/q) * (B k i n / holoScale k.val n) := by
  have hw := read_psi p (scalingW (NeZero.pos q)) b F k i hn
  refine ⟨read_psi p (charts (NeZero.pos q)).1 a F k i hh, hw, ?_⟩
  rw [Fricke64.hshift (NeZero.pos q) hn p F k i, hw]
  rfl

/-- T17 Theorem 2.3, same sign, one row in the p.150 convention. -/
def term151 (k h n : ℕ) (f : ℝ → ℂ) (u v : ℂ) : ℂ :=
  ((k-1).factorial : ℂ) * conj u * v * (Real.sqrt ((h:ℝ)*n) : ℂ) *
    Z216.Fold.Print.holo f k

theorem printed_wk (p : Petersson (areaAt q) q K)
    (a : Printed K 1 A) (b : Printed K (fricke q (NeZero.pos q)) B)
    (F : Maa) (k : Weights false) (i : Fin (K.dim k.val)) (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) :
    term151 k.val h n f (A k i h) (B k i n) = Fricke64.wk q F K h n f k.val i := by
  rw [(printed_iff p (charts (NeZero.pos q)).1 F).mp a k i h hh,
    (printed_iff p (scalingW (NeZero.pos q)) F).mp b k i n hn]
  rfl

/-- Denominator remaining after cancellation of sqrt(hn). -/
def denominator (k h n : ℕ) : ℂ :=
  ((4 * Real.pi : ℝ) : ℂ)^k *
    ((((h:ℝ)*n) ^ (((k:ℝ)-1)/2) : ℝ) : ℂ)

theorem scale_pair (k : Weights false) (hh : 0 < h) (hn : 0 < n) :
    holoScale k.val h * holoScale k.val n =
    (Real.sqrt ((h:ℝ)*n) : ℂ) * denominator k.val h n := by
  have he : k.val / 2 + k.val / 2 = k.val := by
    obtain ⟨d, hd⟩ := k.property.1
    omega
  have hp (m : ℕ) (hm : 0 < m) :
      holoScale k.val m = ((4 * Real.pi : ℝ) : ℂ)^(k.val/2) *
        ((Real.sqrt m : ℂ) * ((((m:ℝ) ^ (((k.val:ℝ)-1)/2)) : ℝ) : ℂ)) := by
    rw [holoScale, Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow,
      ← root_power k.property.1 hm, power17, Int.cast_natCast]
    rfl
  rw [hp h hh, hp n hn, denominator, Real.sqrt_mul (Nat.cast_nonneg h),
    Real.mul_rpow (Nat.cast_nonneg h) (Nat.cast_nonneg n),
    Complex.ofReal_mul (Real.sqrt h) (Real.sqrt n),
    Complex.ofReal_mul _ ((n:ℝ)^(((k.val:ℝ)-1)/2)),
    show ((4 * Real.pi : ℝ) : ℂ)^k.val =
      ((4 * Real.pi : ℝ) : ℂ)^(k.val / 2) * ((4 * Real.pi : ℝ) : ℂ)^(k.val / 2)
      by rw [← pow_add, he]]
  ring

/-- The same row in ordinary q coefficients. The transform includes 4 i^k. -/
def qTerm (k h n : ℕ) (f : ℝ → ℂ) (u v : ℂ) : ℂ :=
  ((k-1).factorial : ℂ) * conj u * v / denominator k h n * Z216.Fold.Print.holo f k

theorem wk_eq_qTerm (p : Petersson (areaAt q) q K)
    (a : Ordered K 1 A) (b : Ordered K (fricke q (NeZero.pos q)) B)
    (F : Maa) (k : Weights false) (i : Fin (K.dim k.val)) (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) :
    Fricke64.wk q F K h n f k.val i = qTerm k.val h n f (A k i h) (B k i n) := by
  obtain ⟨u,v,_⟩ := read_IW p a b F k i hh hn
  have hc : conj (holoScale k.val h) = holoScale k.val h := by
    rw [holoScale, map_pow, Complex.conj_ofReal]
  have hr : (Real.sqrt ((h:ℝ)*n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Fricke64.wk, u, v, map_div₀, hc, qTerm,
    ← mul_div_assoc _ _ (holoScale k.val h), div_mul_div_comm,
    scale_pair k hh hn, div_mul_eq_mul_div _ _ (Real.sqrt _ : ℂ),
    mul_comm (Real.sqrt _ : ℂ) (denominator _ _ _),
    mul_div_mul_right _ _ hr]

def qBlock (A B : Columns K) (h n : ℕ) (f : ℝ → ℂ) (k : Weights false) : ℂ :=
  ∑ i, qTerm k.val h n f (A k i h) (B k i n)

/-- Equality at each weight, including k = 2, also for a different target basis. -/
theorem block_eq (D E : Article4.Pair q) {U V : Columns D.K}
    (a : Ordered D.K 1 U) (b : Ordered D.K (fricke q (NeZero.pos q)) V)
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (k : Weights false) :
    qBlock U V h n f k = ∑ i, Fricke64.wk q E.F E.K h n f k.val i := by
  rw [← Article4.hol_block D E hh hn f k]
  exact Finset.sum_congr rfl fun i _ ↦ (wk_eq_qTerm D.hol a b D.F k i hh hn f).symm

/-- The ordered Fourier inputs imply the p.151 identity termwise, with
no summability assumption needed for this congruence. -/
theorem tsum_eq (p : Petersson (areaAt q) q K)
    (a : Ordered K 1 A) (b : Ordered K (fricke q (NeZero.pos q)) B)
    (F : Maa) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    (∑' k, qBlock A B h n f k) =
      ∑' k : Weights false, ∑ i, Fricke64.wk q F K h n f k.val i := by
  exact tsum_congr fun k ↦ Finset.sum_congr rfl fun i _ ↦
    (wk_eq_qTerm p a b F k i hh hn f).symm

/-- Absolute convergence uses only the sieve input for the holomorphic
majorant. No trace identity, spectral gap or Maaß expansion is used here. -/
theorem absolute (s : P39.Selected39) (p : Petersson (areaAt q) q K)
    (a : Ordered K 1 A) (b : Ordered K (fricke q (NeZero.pos q)) B)
    (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Summable (fun k : Weights false ↦
      ∑ i, ‖qTerm k.val h n f (A k i h) (B k i n)‖) := by
  let F : Maa := ⟨0,0,0⟩
  have bands := P39.bands_of_pascadi39 (P39.frames_of_selected s) (P39.all_bases s)
  refine (HolSum63.absolute bands (NeZero.pos q) F p hf hc hh hn).congr fun k ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have phase : hBook (table F K) q h n f k.val i =
      eAdd ((n:ℝ)/q) * Fricke64.wk q F K h n f k.val i := by
    unfold hBook Fricke64.wk
    rw [Fricke64.hshift (NeZero.pos q) hn p F k i]
    ring
  rw [phase, wk_eq_qTerm p a b F k i hh hn f, norm_mul, Kl.norm_eAdd, one_mul]

/-- Ordinary even weight prefixes 2 ≤ k ≤ N tend to the exact wk sum. -/
theorem limit_IW (s : P39.Selected39) (p : Petersson (areaAt q) q K)
    (a : Ordered K 1 A) (b : Ordered K (fricke q (NeZero.pos q)) B)
    (F : Maa) (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ below false (N+1), qBlock A B h n f k) atTop
      (𝓝 (∑' k : Weights false, ∑ i, Fricke64.wk q F K h n f k.val i)) := by
  have hs : Summable (qBlock A B h n f) :=
    Summable.of_norm_bounded (absolute s p a b hh hn hf hc) (fun _ ↦ norm_sum_le _ _)
  rw [← tsum_eq p a b F hh hn f]
  exact hs.hasSum.comp ((below_top false).comp (tendsto_add_atTop_nat 1))

/-- Same ordered weight limit directly in the journal's psi convention.
The positive Fourier series, also ordered, are the only coefficient input. -/
theorem limit_printed (s : P39.Selected39) (p : Petersson (areaAt q) q K)
    (a : Printed K 1 A) (b : Printed K (fricke q (NeZero.pos q)) B)
    (F : Maa) (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ below false (N+1),
      ∑ i, term151 k.val h n f (A k i h) (B k i n)) atTop
      (𝓝 (∑' k : Weights false, ∑ i, Fricke64.wk q F K h n f k.val i)) := by
  unfold Printed at a b
  have e := limit_IW s p a b F hh hn hf hc
  refine e.congr' (Eventually.of_forall fun N ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact (wk_eq_qTerm p a b F k i hh hn f).symm.trans
    (printed_wk p (A := A) (B := B) a b F k i hh hn f).symm

#print axioms ordered_iff_coeff
#print axioms printed_iff
#print axioms scale_pair
#print axioms absolute
#print axioms limit_printed
#print axioms read_IW
#print axioms printed_wk
#print axioms wk_eq_qTerm
#print axioms canonical_IW
#print axioms block_eq
#print axioms tsum_eq
#print axioms limit_IW
end B7
end GoldbachBelowTwo.Hydra051.Independent
