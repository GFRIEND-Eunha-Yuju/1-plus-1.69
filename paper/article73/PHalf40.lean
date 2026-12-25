import P26OneBook255
import P26Boundary216x212
import T17Short216x212

/-! Lossless width reduction for the local witnesses in `EndForum39` (P12).
No fixed spectral page or comparison between different bases is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
open Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal (Family PeterssonONB)
open Review207.Scalar216 (endpoint rate14)
open Geo208.BookSieve.Grid212
open Audit255.Paper12 (lhs)
open Audit216x212.Sieve.T17 (small_dyadic half_grid)

namespace GoldbachBelowTwo.Hydra051.Bridge40

/-- The local P12 test, with witnesses chosen *after* the vector. -/
abbrev P12At (C R ε : ℝ) (q : ℕ) (N : ℝ) : Prop :=
  ∀ a : Vector12 N, ∃ (X : ℝ) (D : Family) (r : ℕ → ℤ → ℂ),
    endpoint q N ≤ R * X ∧ PeterssonONB q D ∧ SeriesDI q D r ∧
      lhs D r X a ≤ C * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2

variable {M N C R ε : ℝ} {q : ℕ}

/-- Zero-extend and restrict, preserving both the norm and every raw quadratic test. -/
theorem vector_transport (hm : 1/2 ≤ M) (hn : 1/2 ≤ N) (hb : dyadic M = dyadic N)
    (a : Vector12 N) :
    ‖restrict12 M (extend12 a)‖^2 = ‖a‖^2 ∧
    ∀ (D : Family) (r : ℕ → ℤ → ℂ) (X : ℝ),
      lhs D r X (restrict12 M (extend12 a)) = lhs D r X a := by
  constructor
  · calc
      ‖restrict12 M (extend12 a)‖^2 = l2sq M (extend12 a) := restrict12_norm hm _
      _ = l2sq N (extend12 a) := by unfold l2sq; rw [hb]
      _ = ‖a‖^2 := by rw [← restrict12_norm hn, restrict12_extend]
  · intro D r X
    conv_rhs => rw [← restrict12_extend a]
    simp only [lhs, restrict12_sum hm, restrict12_sum hn, hb]

/-- On an unchanged band, the smaller width has the harder endpoint and smaller RHS.
We reuse the actual triple `X,D,r`; in particular there is no enlargement of `R`. -/
theorem p12_transport (hc : 0 ≤ C) (he : 0 ≤ ε) (hm : 1/2 ≤ M) (hle : M ≤ N)
    (hb : dyadic M = dyadic N) (h : P12At C R ε q M) : P12At C R ε q N := by
  intro a
  obtain ⟨hnorm, hmass⟩ := vector_transport hm (hm.trans hle) hb a
  obtain ⟨X,D,r,hx,ho,hs,hw⟩ := h (restrict12 M (extend12 a))
  rw [hmass D r X, hnorm] at hw
  have hp : 0 < M := by linarith
  refine ⟨X,D,r,(endpoint_anti q hp hle).trans hx,ho,hs,hw.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (rate14_grow q he hc le_rfl hp.le hle) (sq_nonneg _)

/-- It suffices to test exactly `N = 1/2` on the whole first band. -/
theorem p12_half_iff (hc : 0 ≤ C) (he : 0 ≤ ε) :
    (∀ N : ℝ, 1/2 ≤ N → N < 1 → P12At C R ε q N) ↔ P12At C R ε q (1/2) := by
  refine ⟨fun h ↦ h _ le_rfl (by norm_num), ?_⟩
  intro h N hn hu
  exact p12_transport hc he le_rfl hn (half_support.trans (small_dyadic hn hu).symm) h

/-- The one-coordinate identity is valid also for the zero vector. -/
theorem lhs_singleton (hn : 1/2 ≤ N) (hu : N < 1) (D : Family) (r : ℕ → ℤ → ℂ)
    (X : ℝ) (a : Vector12 N) :
    lhs D r X a = (∑ i ∈ D.E, X^(2 * Real.sqrt (1/4 - D.ev i)) * ‖r i 1‖^2) * ‖a‖^2 := by
  have ha := restrict12_norm hn (extend12 a)
  rw [restrict12_extend] at ha
  conv_lhs => rw [← restrict12_extend a]
  rw [ha]
  simp only [lhs, restrict12_sum hn, l2sq, small_dyadic hn hu, sum_singleton, Nat.cast_one,
    sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, mul_pow]
  ring

/-- For each positive level the entire first band is equivalent to one scalar test.
The same witnesses from this scalar test work for every width and vector in the band. -/
theorem p12_first_iff (hq : 1 ≤ q) (hc : 0 ≤ C) (he : 0 ≤ ε) :
    (∀ N : ℝ, 1/2 ≤ N → N < 1 → P12At C R ε q N) ↔
    ∃ (X : ℝ) (D : Family) (r : ℕ → ℤ → ℂ),
      8 * (q:ℝ)^2 ≤ R * X ∧ PeterssonONB q D ∧ SeriesDI q D r ∧
      (∑ i ∈ D.E, X^(2 * Real.sqrt (1/4 - D.ev i)) * ‖r i 1‖^2) ≤
        C * ((q:ℝ)*(1/2))^ε * (1+(1/2)/(q:ℝ)) := by
  rw [p12_half_iff hc he]
  constructor
  · intro h
    obtain ⟨X,D,r,hx,ho,hs,hw⟩ := h (restrict12 (1/2) (fun _ ↦ 1))
    rw [half_endpoint hq] at hx
    refine ⟨X,D,r,hx,ho,hs,?_⟩
    rw [lhs_singleton le_rfl (by norm_num), restrict12_norm le_rfl, l2sq, half_support,
      sum_singleton] at hw
    simpa using hw
  · rintro ⟨X,D,r,hx,ho,hs,hw⟩ a
    rw [← half_endpoint hq] at hx
    refine ⟨X,D,r,hx,ho,hs,?_⟩
    rw [lhs_singleton le_rfl (by norm_num)]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

/-- The same argument reduces *all* real widths to the positive half-integer grid,
without changing the constants or the order of the local witness quantifiers. -/
theorem p12_grid_iff (hc : 0 ≤ C) (he : 0 ≤ ε) :
    (∀ N : ℝ, 1/2 ≤ N → P12At C R ε q N) ↔
    (∀ m : ℕ, 0 < m → P12At C R ε q ((m:ℝ)/2)) := by
  have lower (m : ℕ) (hm : 0 < m) : (1:ℝ)/2 ≤ (m:ℝ)/2 := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    linarith
  refine ⟨fun h m hm ↦ h _ (lower m hm), ?_⟩
  intro h N hn
  obtain ⟨m,hm,hle,hb⟩ := half_grid hn
  exact p12_transport hc he (lower m hm) hle hb (h m hm)

#print axioms vector_transport
#print axioms p12_transport
#print axioms p12_half_iff
#print axioms lhs_singleton
#print axioms p12_first_iff
#print axioms p12_grid_iff
end GoldbachBelowTwo.Hydra051.Bridge40
