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

namespace G17
open WitnessMove Paper39 P39
open R9.Original

/- Deshouillers–Iwaniec, Invent. Math. 70, p.230, Theorem 2, on the two
   charts used by R9. The two constants are quantified independently.
   No restriction on the values of a outside the indicated interval. -/

/-- (1.28). The Fourier coefficient is the unscaled slash coefficient. -/
def Hol128 (D : Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ch : ℝ, ∀ (q : ℕ) [NeZero q] (σ : SL2R),
    σ = 1 ∨ σ = sigmaCusp q 1 →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
    let I := (Finset.range (⌊2*N⌋₊ + 1)).filter fun (n : ℕ) => N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N
    let H := (D.atQ q).H
    (∑ k ∈ (Finset.Icc 2 ⌊K⌋₊).filter Even,
      ((k-1).factorial : ℝ) / (4*Real.pi)^(k-1) *
      ∑ j : Fin (H.dim k),
        ‖∑ n ∈ I, a n * (((n:ℝ)^(-(((k:ℝ)-1)/2)) : ℝ) : ℂ) *
          PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH σ k (H.form k j)))‖^2) ≤
      Ch * ((K^2 + N^(1+ε)/(q:ℝ)) * ∑ n ∈ I, ‖a n‖^2)

/-- (1.29). The DI coefficient at positive n is 2√n times the W coefficient.
    The closed window counts all indices, including exceptional parameters. -/
def Maass129 (D : Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Cm : ℝ, ∀ (q : ℕ) [NeZero q] (σ : SL2R),
    σ = 1 ∨ σ = sigmaCusp q 1 →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
    ∀ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖spec ((D q).ev i)‖ ≤ K) →
    let I := (Finset.range (⌊2*N⌋₊ + 1)).filter fun (n : ℕ) => N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N
    (∑ i ∈ S, ‖∑ n ∈ I, a n *
        ((D.atQ q).S.F.rhoW i σ n * (2 * (Real.sqrt (n:ℝ) : ℂ)))‖^2 /
      (Complex.cosh (Real.pi * spec ((D q).ev i))).re) ≤
      Cm * ((K^2 + N^(1+ε)/(q:ℝ)) * ∑ n ∈ I, ‖a n‖^2)

variable {K N : ℝ} {q : ℕ} {σ : SL2R}

theorem frequencies (hN : 1/2 ≤ N) :
    ((Finset.range (⌊2*N⌋₊ + 1)).filter fun (n : ℕ) => N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) = dyadic N := by
  ext n
  rw [Finset.mem_filter, Finset.mem_range, dyadic_ends n hN]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2), h⟩⟩

theorem charts (q : ℕ) (σ : SL2R) :
    (∃ w, P39.Chart q w σ) ↔ σ = 1 ∨ σ = sigmaCusp q 1 := by
  constructor
  · rintro ⟨w,⟨_,rfl⟩|⟨_,rfl⟩⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨q,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨1,.inr ⟨rfl,rfl⟩⟩

theorem price (q : ℕ) (K N ε : ℝ) (a : ℕ → ℂ) :
    (K^2 + 1/(q:ℝ) * N^(1+ε)) * bandNorm N a ^ 2 =
      (K^2 + N^(1+ε)/(q:ℝ)) * ∑ n ∈ dyadic N, ‖a n‖^2 := by
  rw [bandNorm, Real.sq_sqrt (by positivity), one_div, div_eq_mul_inv, mul_comm ((q:ℝ)⁻¹)]

theorem hol_eq (hK : 1 ≤ K) (H : HolData) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) :
    holSum H (P39.slashCoeff H σ) K N a =
    ∑ k ∈ (Finset.Icc 2 ⌊K⌋₊).filter Even,
      ((k-1).factorial : ℝ) / (4*Real.pi)^(k-1) *
      ∑ j : Fin (H.dim k),
        ‖∑ n ∈ dyadic N, a n * (((n:ℝ)^(-(((k:ℝ)-1)/2)) : ℝ) : ℂ) *
          PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH σ k (H.form k j)))‖^2 := by
  unfold holSum
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    rw [evenWeights, Set.Finite.mem_toFinset] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨k.property.2.1, Nat.le_floor hk⟩,
      k.property.1⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨⟨k,hk.2,hk.1.1,rfl⟩,?_,rfl⟩
    rw [evenWeights, Set.Finite.mem_toFinset]
    exact (Nat.le_floor_iff (by linarith : 0 ≤ K)).mp hk.1.2

theorem maass_eq (D : Bases) (q : ℕ) [NeZero q] (σ : SL2R) (S : Finset ℕ)
    (N : ℝ) (a : ℕ → ℂ) :
    (∑ i ∈ S, ((Complex.cosh (Real.pi * spec ((D q).rows.ev i)))⁻¹).re *
      ‖∑ n ∈ dyadic N, a n * (D q).rows.coeff σ i n‖^2) =
    ∑ i ∈ S, ‖∑ n ∈ dyadic N, a n *
        ((D.atQ q).S.F.rhoW i σ n * (2 * (Real.sqrt (n:ℝ) : ℂ)))‖^2 /
      (Complex.cosh (Real.pi * spec ((D q).ev i))).re := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← spectral_weight, Complex.ofReal_re, (B4.cosh_weight ((D q).positive i)).1,
    div_eq_mul_inv, inv_inv, mul_comm]
  simp only [Spatial.Roster.coeff, Spatial.priceCoeff, Int.natAbs_natCast, Bases.atQ, Spatial.CuspBasis.rows]

/-- Specialize both estimates at the same height. No support or unit-norm
    argument is used in this direction, and the maximum costs no factor. -/
theorem diBound (D : Bases) (h : Hol128 D) (r : Maass129 D) : R9.Original.diBound D := by
  intro ε he
  obtain ⟨Ch,H⟩ := h ε he
  obtain ⟨Cm,M⟩ := r ε he
  refine ⟨max 0 (max Ch Cm),le_max_left _ _,?_⟩
  intro q _ w σ ch m hm N hN a _
  have hs := (charts q σ).mp ⟨w,ch⟩
  have hk : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 ≤ N := by linarith
  have nn : 0 ≤ ((m:ℝ)^2 + N^(1+ε)/(q:ℝ)) * ∑ n ∈ dyadic N, ‖a n‖^2 := by positivity
  rw [price, Spatial.Roster.numeric]
  constructor
  · have b := H q σ hs m hk N hN a
    dsimp only at b
    rw [frequencies hN] at b
    rw [hol_eq hk]
    exact b.trans (mul_le_mul_of_nonneg_right
      ((le_max_left Ch Cm).trans (le_max_right _ _)) nn)
  · have b := M q σ hs m hk N hN a ((D q).rows.cut m)
      (fun i => Set.Finite.mem_toFinset _)
    dsimp only at b
    rw [frequencies hN] at b
    rw [maass_eq D q σ]
    exact b.trans (mul_le_mul_of_nonneg_right
      ((le_max_right Ch Cm).trans (le_max_right _ _)) nn)

/-- Discard entries outside the band without rescaling, including the case
    of zero local energy. Both inner products are unchanged. -/
theorem arbitrary_tests (D : Bases) (s : R9.Original.diBound D) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (σ : SL2R),
      σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ m : ℕ, 1 ≤ m → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
      (D q).rows.numeric σ m N a
        (C * (((m:ℝ)^2 + N^(1+ε)/(q:ℝ)) * ∑ n ∈ dyadic N, ‖a n‖^2)) := by
  obtain ⟨C,hC,t⟩ := s ε he
  refine ⟨C,hC,?_⟩
  intro q _ σ hs m hm N hN a
  obtain ⟨w,ch⟩ := (charts q σ).mpr hs
  let u := fun n => if n ∈ dyadic N then a n else 0
  have onBand (n : ℕ) (hn : n ∈ dyadic N) : u n = a n := ite_eq_left hn
  have h := t q w σ ch m hm N hN u (by
    intro n hn
    apply (dyadic_ends n hN).mp
    by_contra ho
    exact hn (ite_eq_right ho))
  have energy : (∑ n ∈ dyadic N, ‖u n‖^2) = ∑ n ∈ dyadic N, ‖a n‖^2 :=
    Finset.sum_congr rfl fun n hn => by rw [onBand n hn]
  rw [price, energy] at h
  obtain ⟨b,c⟩ := h
  constructor
  · refine le_trans (le_of_eq ?_) b
    unfold holSum
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => congrArg (fun v : ℂ => ‖v‖^2) ?_
    exact Finset.sum_congr rfl fun n hn => by rw [onBand n hn]
  · refine le_trans (le_of_eq ?_) c
    refine Finset.sum_congr rfl fun i _ => congrArg (fun v : ℂ => _ * ‖v‖^2) ?_
    exact Finset.sum_congr rfl fun n hn => by rw [onBand n hn]

/-- Integer weights allow rounding down with no loss. -/
theorem hol_of_diBound (D : Bases) (s : R9.Original.diBound D) : Hol128 D := by
  intro ε he
  obtain ⟨C,hC,t⟩ := arbitrary_tests D s ε he
  refine ⟨C,?_⟩
  intro q _ σ hs K hk N hN a
  have hm : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by simpa using hk)
  have hmr : 1 ≤ (⌊K⌋₊:ℝ) := by exact_mod_cast hm
  have b := (t q σ hs ⌊K⌋₊ hm N hN a).1
  rw [hol_eq hmr, Nat.floor_natCast] at b
  dsimp only
  rw [frequencies hN]
  refine b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith : 0 ≤ K)) 2)
      le_rfl) (by positivity)) hC)

/-- Round up only for the Maass bound. Positivity holds also on the
    imaginary axis. The price increases by at most four for K ≥ 1. -/
theorem maass_of_diBound (D : Bases) (s : R9.Original.diBound D) : Maass129 D := by
  intro ε he
  obtain ⟨C,hC,t⟩ := arbitrary_tests D s ε he
  refine ⟨4*C,?_⟩
  intro q _ σ hs K hk N hN a S hS
  have hm : 1 ≤ ⌈K⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have b := (t q σ hs ⌈K⌉₊ hm N hN a).2
  have sub : S ⊆ (D q).rows.cut ⌈K⌉₊ := by
    intro i hi
    rw [Spatial.Roster.cut, Set.Finite.mem_toFinset]
    exact ((hS i).mp hi).trans (Nat.le_ceil K)
  dsimp only
  rw [frequencies hN, ← maass_eq D q σ]
  refine le_trans ?_ (b.trans ?_)
  · apply Finset.sum_le_sum_of_subset_of_nonneg sub
    intro i _ _
    rw [← spectral_weight, Complex.ofReal_re]
    exact mul_nonneg (weight_pos_of_pos ((D q).rows.positive i)).le (sq_nonneg _)
  · have hi : (⌈K⌉₊:ℝ) ≤ 2*K := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    have hn : 0 ≤ N := by linarith
    have w : 0 ≤ N^(1+ε)/(q:ℝ) := by positivity
    rw [mul_comm 4 C, mul_assoc C 4, ← mul_assoc 4]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [sq,w]) (by positivity)) hC

theorem diBound_iff (D : Bases) :
    R9.Original.diBound D ↔ Hol128 D ∧ Maass129 D :=
  ⟨fun s => ⟨hol_of_diBound D s, maass_of_diBound D s⟩, fun ⟨h,r⟩ => diBound D h r⟩

theorem sieve (D : Bases) (h : Hol128 D) (r : Maass129 D) : Spatial.LargeSieve :=
  R9.Original.sieve D (diBound D h r)

#print axioms Hol128
#print axioms Maass129
#print axioms diBound
#print axioms diBound_iff
#print axioms sieve
#check @diBound
#check @diBound_iff
end G17
end R10
end GoldbachBelowTwo.Hydra051.Independent
