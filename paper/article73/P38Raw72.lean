import Article71
/-! Pascadi, Lemma 3.8 (first display), at infinity. Only the two discrete
sums are used. The analytic estimate is an input, not a new axiom. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
namespace GoldbachBelowTwo.Hydra051.Cut59
open WitnessMove Paper39

/-- The constants and the large-window threshold precede even the level.
`table.rho` is the coefficient of sqrt(y) K, not the W coefficient.
`mc17` includes exceptional rows; `hc17` sums over all positive even weights
up to T, with multiplicity. The holomorphic numerator is the actual q-series
coefficient, with no power of n absorbed into it. -/
def Raw27 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C L : ℝ, 1 ≤ L ∧
    ∀ q : ℕ, 1 ≤ q → ∀ (F : Maa) (K : HolData) (b : (table F K).BasisAt q),
    Expansion F 1 → Petersson (areaAt q) q K → ∀ T : ℝ, L ≤ T → ∀ n : ℕ, 0 < n →
    let R := |C| * (T^2 + ((q:ℝ)*n*T)^d * Real.sqrt (q.gcd n) * Real.sqrt n / q)
    (∑ i ∈ mc17 b.discrete T, mW (table F K) i * ‖(table F K).rho i 1 n‖^2) ≤ R ∧
    (∑ i ∈ hc17 (table F K) T,
      ((i.1.val-1).factorial : ℝ) / (4*Real.pi*n)^(i.1.val-1) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2))‖^2) ≤ R

/-- Split the printed (4πn)^(k-1) exactly, including k=2. -/
theorem p38_hol_term72 (F : Maa) (K : HolData) (i : (table F K).Hol false) (n : ℕ) :
    holWeight (table F K) i * ‖holColumn F K 1 i n‖^2 =
      ((i.1.val-1).factorial : ℝ) / (4*Real.pi*n)^(i.1.val-1) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2))‖^2 := by
  have hk : 1 ≤ i.1.val := by have h := i.1.property.2.1; omega
  have hs : slashH 1 i.1.val (K.form i.1.val i.2) = K.form i.1.val i.2 := by
    funext w
    simp [slashH, ent]
  have hp : ‖power17 (i.1.val : ℤ) n‖^2 = (n:ℝ)^(i.1.val-1) := by
    rw [power17, Int.cast_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show ((i.1.val:ℝ)-1)/2 * ((2:ℕ):ℝ) = ((i.1.val-1:ℕ):ℝ) by
        rw [Nat.cast_sub hk]; push_cast; ring,
      Real.rpow_natCast]
  rw [holWeight, wh17, holColumn, hs, norm_div, div_pow, hp,
    mul_pow (4*Real.pi) (n:ℝ), div_mul_div_comm, div_mul_eq_mul_div]

/-- Source62 supplies a frame at the zero test only. FixedP.maass and
FixedP.holo compare the two masses (factors 4 and 4π) and pass from T to
L*T, allowing the printed lower cutoff without a loss depending on q or n. -/
theorem local27_of_raw72 (tr : Source62) (r : Raw27) : WitnessMove.Local27 := by
  intro d hd
  obtain ⟨C,L,hl,est⟩ := r d hd
  refine ⟨FixedP.enlarge C d L, FixedP.enlarge C d L, ?_⟩
  intro q hq T ht n hn
  obtain ⟨F,K,b,e,_,p,_⟩ := tr q hq false 0
    (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (0:ℂ)) from contDiff_const)
    (by simp [HasCompactSupport, tsupport]) (by simp [tsupport]) 1 1 one_pos one_pos
  have u : AtM (table F K) q 1 := ⟨b, fun j ↦ e.read (b.pos j) K⟩
  have hm : FixedP.Single (mc17 b.discrete) (mW (table F K))
      (fun i m ↦ (table F K).rho i 1 m) q |C| d L :=
    fun Y hy m h ↦ (est q hq F K b e p Y hy m h).1
  have hh : FixedP.Single (hc17 (table F K)) (holWeight (table F K))
      (holColumn F K 1) q |C| d L := by
    intro Y hy m h
    simp_rw [p38_hol_term72]
    exact (est q hq F K b e p Y hy m h).2
  exact ⟨⟨table F K, u, FixedP.maass hq hd hl b hm T ht n hn⟩,
    ⟨F, K, p, FixedP.holo (A:=F) (K:=K) hq hd hl hh T ht n hn⟩⟩

#print axioms p38_hol_term72
#print axioms local27_of_raw72
end GoldbachBelowTwo.Hydra051.Cut59
