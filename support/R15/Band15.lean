import L05
import L06
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Rotate
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open P39
def twist (q : ℕ) (u : ℕ → ℂ) (n : ℕ) := u n * L05.phase q n

theorem exact_norm (q : ℕ) (u : ℕ → ℂ) (n : ℕ) :
    ‖twist q u n‖ = ‖u n‖ := by rw [twist,norm_mul,L05.phase_norm,mul_one]

theorem band (q : ℕ) (N : ℝ) (u : ℕ → ℂ) :
    bandNorm N (twist q u) = bandNorm N u := by simp only [bandNorm,exact_norm]

theorem freq {N : ℝ} (hN : 1/2 ≤ N) {n : ℕ} (mem : n ∈ dyadic N) : 0 < n := by
  have hm := ((dyadic_ends n hN).mp mem).1
  exact_mod_cast (show 0 < (n : ℝ) by linarith)

def Infinity (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q],
  ∀ m : ℕ, 1 ≤ m → ∀ N : ℝ, 1/2 ≤ N →
  ∀ u : ℕ → ℂ, (∀ n, u n ≠ 0 → N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) →
    (D q).rows.numeric 1 m N u (C * (((m:ℝ)^2 + (1/(q:ℝ)) * N^(1+ε)) * bandNorm N u ^ 2))

theorem restrict (D : Original.Bases) (s : Original.diBound D) : Infinity D := by
  intro ε hε
  obtain ⟨C,hC,r⟩ := s ε hε
  exact ⟨C,hC,fun q _ => r q q 1 (.inl ⟨rfl,rfl⟩)⟩

theorem extend (D : Original.Bases) (s : Infinity D)
    (iso : ∀ (q : ℕ) [NeZero q] (m : ℕ), 1 ≤ m → ∀ (N : ℝ), 1/2 ≤ N →
      ∀ (u : ℕ → ℂ) (B : ℝ), (D q).rows.numeric 1 m N (twist q u) B →
       (D q).rows.numeric (sigmaCusp q 1) m N u B) : Original.diBound D := by
  intro ε hε
  obtain ⟨C,hC,r⟩ := s ε hε
  refine ⟨C,hC,?_⟩
  intro q _ w σ ch m hm N hN u hu
  rcases ch with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact r q m hm N hN u hu
  · have e := r q m hm N hN (twist q u) (fun n hn => hu n (left_ne_zero_of_mul hn))
    rw [band] at e
    exact iso q m hm N hN u _ e

variable {q : ℕ} [NeZero q]

theorem phase_h {H : HolData} (a : B2.AreaHol q H) (k : Weights false)
    (i : Fin (H.dim k.val)) (n : ℕ) (hn : 0 < n) :
    P39.slashCoeff H (sigmaCusp q 1) k i n =
      L05.phase q n * P39.slashCoeff H (fricke q (NeZero.pos q)) k i n := by
  unfold P39.slashCoeff
  rw [← L06.hol_phase a k i n hn, ← mul_assoc, mul_comm (L05.phase q n),
      L05.untwist_mul_phase,one_mul]

theorem phase_m (C : Spatial.CuspBasis q) (i n : ℕ) (hn : 0 < n) :
    C.rows.coeff (sigmaCusp q 1) i n =
      L05.phase q n * C.rows.coeff (fricke q (NeZero.pos q)) i n := by
  rw [Spatial.Roster.coeff, Spatial.priceCoeff, L05.rhoW_phase C.rows.level i n hn,
      mul_assoc]
  rfl

#print axioms band
#print axioms restrict
#print axioms extend
#print axioms phase_h
#print axioms phase_m
end Rotate
end R15
end GoldbachBelowTwo.Hydra051.Independent
