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
namespace B5
open WitnessMove Paper39
variable {q k m T : ℕ} {H G : HolData}

/-- Ordinary width-one coefficient at infinity. -/
def a (f : ℍ → ℂ) (n : ℕ) : ℂ :=
  PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 f)

/-- The bona fide positive power series, with no expansion hypothesis. -/
theorem positive {f : ℍ → ℂ} (hq : 0 < q) (hf : IsHoloCuspForm q k f) (w : ℍ) :
    HasSum (fun j : ℕ => a f (j+1) *
      (Function.Periodic.qParam 1 (w : ℂ)) ^ (j+1)) (f w) := by
  have hs : slashH 1 k f = f := by funext u; simp [slashH, ent]
  have h := q_series hf (charts hq).1
  rw [hs] at h
  refine (h w).congr_fun ?_
  intro j
  have hn : holoScale k (j+1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [psiQ, hs, Int.toNat_natCast, div_mul_cancel₀ _ hn, a,
    Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
    Nat.cast_add, Nat.cast_one]
  congr 2
  ring

/-- Use exactly the frame selected for the page 151 formula. -/
def basis (s : P39.Selected39) (q : ℕ) (hq : 0 < q) : HolData :=
  letI : NeZero q := ⟨hq.ne'⟩
  (Article4.pick s q).K

theorem basis_ok (s : P39.Selected39) (hq : 0 < q) :
    Petersson (areaAt q) q (basis s q hq) := by
  let : NeZero q := ⟨hq.ne'⟩
  exact (Article4.pick s q).hol

theorem series704 (hq : 0 < q) (p : Petersson (areaAt q) q H)
    (hk : 2 ≤ k) (ek : Even k) (i : Fin (H.dim k)) :
    BHM14.Expansion704 k (H.form k i) (fun n => bhmRho72 k n (H.form k i)) := by
  have hf := (p ⟨k,ek,hk,rfl⟩).cusp i
  intro w
  refine (positive hq hf w).congr_fun ?_
  intro j
  have hj : ((j+1 : ℕ) : ℂ) ^ (k / 2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  dsimp only
  rw [bhmRho72, div_mul_cancel₀ _ hj, a, Function.Periodic.qParam, Complex.ofReal_one,
    div_one, ← Complex.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

theorem norm704 (hk : 2 ≤ k) (ek : Even k) (hm : 0 < m) (f : ℍ → ℂ) :
    (m : ℝ) * ‖bhmRho72 k m f‖ ^ 2 = ‖a f m‖ ^ 2 / (m : ℝ) ^ (k-1) := by
  obtain ⟨j,hj⟩ := ek
  have he : k / 2 * 2 = k - 1 + 1 := by omega
  rw [bhmRho72, norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul,
    he, pow_succ, a]
  field_simp
  rw [pow_succ]
  ring

/-- The ordinary q-coefficient diagonal. No normalized Fourier data. -/
def qMoment (H : HolData) (T m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 T).filter Even,
    ((k-1).factorial : ℝ) / (4 * Real.pi * m) ^ (k-1) *
      ∑ i : Fin (H.dim k), ‖a (H.form k i) m‖ ^ 2

theorem exact215 (H : HolData) (T : ℕ) (hm : 0 < m) :
    BHM14.moment H (fun k i n => bhmRho72 k n (H.form k i)) T m = qMoment H T m := by
  unfold BHM14.moment qMoment
  refine Finset.sum_congr rfl fun k h => ?_
  obtain ⟨hr,ek⟩ := Finset.mem_filter.mp h
  have hk := (Finset.mem_Icc.mp hr).1
  simp_rw [norm704 hk ek hm]
  rw [← Finset.sum_div, mul_pow]
  ring

theorem sum_eq (hq : 0 < q) (p : Petersson (areaAt q) q H) (T : ℕ) (hm : 0 < m) :
    bhmSum72 (fun k => H.dim k.val) (fun k => H.form k.val) T m = qMoment H T m := by
  rw [BHM14.identify hq hm _ p (ρ := fun k i n => bhmRho72 k n (H.form k i))
    (fun _ => series704 hq p), Nat.floor_natCast, exact215 H T hm]

theorem invariant (hq : 0 < q) (p : Petersson (areaAt q) q H)
    (r : Petersson (areaAt q) q G) (T : ℕ) (hm : 0 < m) :
    qMoment H T m = qMoment G T m := by
  rw [← sum_eq hq p T hm, ← sum_eq hq r T hm, BHM14.rotate hq p r _ hm]

/-- A single numerical inequality. The same basis as in Article4.pick,
    no existence, expansion, Hecke or trace assumption. -/
def Bare215 (s : P39.Selected39) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ q : ℕ, ∀ hq : 0 < q, ∀ T : ℕ, 2 ≤ T →
    ∀ m : ℕ, 0 < m → qMoment (basis s q hq) T m ≤ C * ((q : ℝ) * T * m) ^ d * (T : ℝ)^2

theorem upper_of_bare (s : P39.Selected39) (h : Bare215 s) : Upper215 := by
  intro d hd
  obtain ⟨C,w⟩ := h d hd
  refine ⟨C,fun q hq => ?_⟩
  let K := basis s q hq
  refine ⟨K,fun k i n => bhmRho72 k n (K.form k i),basis_ok s hq,
    fun _ => series704 hq (basis_ok s hq),fun T ht m hm => ?_⟩
  rw [exact215 K T hm]
  exact w q hq T ht m hm

theorem bare_of_upper (s : P39.Selected39) (h : Upper215) : Bare215 s := by
  intro d hd
  obtain ⟨C,w⟩ := h d hd
  refine ⟨C,fun q hq T ht m hm => ?_⟩
  obtain ⟨H,ρ,p,e,b⟩ := w q hq
  have r := BHM14.identify hq hm (T:ℝ) p e
  rw [Nat.floor_natCast, sum_eq hq p T hm] at r
  rw [invariant hq (basis_ok s hq) p T hm, r]
  exact b T ht m hm

end B5
end GoldbachBelowTwo.Hydra051.Independent
