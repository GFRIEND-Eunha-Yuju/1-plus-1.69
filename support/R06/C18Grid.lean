import C18Chart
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
namespace R6

namespace C18
open WitnessMove Paper39 Finset P39 B2

/-- Pascadi (3.9), for infinity and 1/1. At level one it is enough
to use the single orbit with the identity chart. -/
def Canonical (q : ℕ) (hq : 0 < q) (σ : SL2R) : Prop :=
  σ = 1 ∨ (1 < q ∧ σ = Review205.shift 1 * fricke q hq)

variable {q : ℕ} {σ : SL2R} {K N A B : ℝ} {u : ℕ → ℂ}

theorem to_DI (hq : 0 < q) (hs : σ = 1 ∨ σ = sigmaCusp q 1)
    (h : ∀ τ, Canonical q hq τ → ∀ v, UnitTest N v → Test q τ K N v A B)
    (hu : UnitTest N u) : Test q σ K N u A B := by
  rcases hs with rfl|rfl
  · exact h 1 (.inl rfl) u hu
  by_cases hp : 1 < q
  · rw [FrickePoint43.sigma_decomp hq]
    exact translate_test _ (h _ (.inr ⟨hp,rfl⟩) _ (unit_twist hu _))
  have eq : q = 1 := by omega
  subst q
  exact level_one (h 1 (.inl rfl) u hu)

theorem to_P26 (hq : 0 < q) (hs : Canonical q hq σ)
    (h : ∀ τ : SL2R, τ = 1 ∨ τ = sigmaCusp q 1 →
      ∀ v, UnitTest N v → Test q τ K N v A B)
    (hu : UnitTest N u) : Test q σ K N u A B := by
  rcases hs with rfl|⟨_,rfl⟩
  · exact h 1 (.inl rfl) u hu
  rw [← fricke_shift hq]
  exact translate_test _ (h _ (.inr rfl) _ (unit_twist hu _))

/-- The lower half-integer grid point has *exactly* the original window.
No padding nor split at either boundary is necessary. -/
theorem window (hN : 1/2 ≤ N) :
    ∃ L : ℕ, 1 ≤ L ∧ (L:ℝ)/2 ≤ N ∧ dyadic ((L:ℝ)/2) = dyadic N := by
  let L := ⌊2*N⌋₊
  have hL : 1 ≤ L := Nat.le_floor (by push_cast; linarith)
  have h : (L:ℝ)/2 ≤ N := by
    have h' : (L:ℝ) ≤ 2*N := Nat.floor_le (by linarith)
    linarith
  have a : ⌊(L:ℝ)/2⌋₊ = ⌊N⌋₊ := by
    refine le_antisymm (Nat.floor_mono h) (Nat.le_floor ?_)
    have b : 2*⌊N⌋₊ ≤ L := Nat.le_floor (by
      push_cast
      linarith [Nat.floor_le (show 0 ≤ N by linarith)])
    have c : 2*(⌊N⌋₊:ℝ) ≤ L := by exact_mod_cast b
    linarith
  refine ⟨L,hL,h,?_⟩
  rw [dyadic,dyadic,a,show 2*((L:ℝ)/2) = (L:ℝ) by ring,Nat.floor_natCast]

theorem unit_grid (_hN : 1/2 ≤ N) {M : ℝ} (hM : 1/2 ≤ M)
    (e : dyadic M = dyadic N) (hu : UnitTest N u) : UnitTest M u := by
  refine ⟨?_,by rw [e]; exact hu.2⟩
  intro n hn
  obtain ⟨a,b⟩ := hu.1 n hn
  have h : n ∈ dyadic M := by
    rw [e,dyadic,Finset.mem_Ioc]
    exact ⟨(Nat.floor_lt (by linarith : 0 ≤ N)).mpr a,Nat.le_floor b⟩
  rw [dyadic,Finset.mem_Ioc] at h
  exact ⟨(Nat.floor_lt (by linarith : 0 ≤ M)).mp h.1,
    (Nat.le_floor_iff (by linarith : 0 ≤ 2*M)).mp h.2⟩

theorem enlarge {M C D : ℝ} (e : dyadic M = dyadic N)
    (ha : A ≤ C) (hb : B ≤ D) (h : Test q σ K M u A B) : Test q σ K N u C D := by
  obtain ⟨⟨H,a,ψ,g,r⟩,⟨P,d,ρ,b,f,s⟩⟩ := h
  refine ⟨⟨H,a,ψ,g,?_⟩,P,d,ρ,b,f,?_⟩
  · simpa only [holSum,e] using r.trans ha
  · simpa only [rows,e] using s.trans hb

def price (ε : ℝ) (q m : ℕ) (N : ℝ) := (m:ℝ)^2 + N^(1+ε)/(q:ℝ)

/-- One common nonnegative price constant, integer height, integer upper
frequency, no reference to any enumeration of the other cusps. -/
def Grid : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (hq : 0 < q),
  ∀ σ, Canonical q hq σ → ∀ m L : ℕ, 1 ≤ m → 1 ≤ L →
  ∀ u, UnitTest ((L:ℝ)/2) u →
    let D := C * price ε q m ((L:ℝ)/2)
    Test q σ m ((L:ℝ)/2) u D D

theorem printed_of_grid (s : Grid) : B2.Printed39 := by
  intro ε he
  obtain ⟨C,hC,F⟩ := s ε he
  refine ⟨C,C,?_⟩
  intro q hq σ hs m hm N hN u hu
  obtain ⟨L,hL,hM,e⟩ := window hN
  have h0 : 1/2 ≤ (L:ℝ)/2 := by
    have h : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have h : C * price ε q m ((L:ℝ)/2) ≤ C * price ε q m N := by
    unfold price
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hM (by positivity))
        (by positivity))) hC
  exact enlarge e h h (to_DI hq hs
    (fun τ ht ↦ F q hq τ ht m L hm hL) (unit_grid hN h0 e hu))

theorem grid_of_printed (s : B2.Printed39) : Grid := by
  intro ε he
  obtain ⟨Ch,Cm,F⟩ := s ε he
  refine ⟨max |Ch| |Cm|, (abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro q hq σ hs m L hm hL u hu
  have h0 : 1/2 ≤ (L:ℝ)/2 := by
    have h : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hp : 0 ≤ price ε q m ((L:ℝ)/2) := by unfold price; positivity
  refine to_P26 hq hs ?_ hu
  intro τ ht v hv
  exact enlarge rfl
    (mul_le_mul_of_nonneg_right ((le_abs_self Ch).trans (le_max_left _ _)) hp)
    (mul_le_mul_of_nonneg_right ((le_abs_self Cm).trans (le_max_right _ _)) hp)
    (F q hq τ ht m hm _ h0 v hv)

theorem grid_iff : Grid ↔ B2.Printed39 := ⟨printed_of_grid,grid_of_printed⟩

#print axioms grid_iff
#print axioms printed_of_grid
#print spec
#print besselK
end C18
end R6
end GoldbachBelowTwo.Hydra051.Independent
