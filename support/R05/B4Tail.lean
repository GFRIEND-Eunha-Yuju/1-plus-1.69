import Page151
import B4Lower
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

namespace B4
open GoldbachBelowTwo.Hydra051 Article4
variable {q m : ℕ} {T ε : ℝ}

/-- Only the Maaß component of the selected inequality, tested at the closed
right endpoint m of (m/2,m]. -/
theorem spike_bound (s : P39.Selected39) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) [NeZero q], ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 1 ≤ m →
      moment (refBook s q).ev (refBook s q).form (mc17 (refAt s q).basis.discrete T) m ≤
        M * (T^2 + ((m:ℝ)/2)^(1+ε)/q) := by
  have bands := P39.bands_of_pascadi39 (P39.frames_of_selected s) (P39.all_bases s)
  obtain ⟨M, _, hM, _, levels⟩ := bands ε hε
  refine ⟨M, hM, ?_⟩
  intro q hq T hT m hm
  have hq' := NeZero.pos q
  have b := refAt s q
  have band : Band26 (mc17 b.basis.discrete) (mW (refBook s q))
      (rm17 (refBook s q) 1 false) q q M ε := by
    intro Y hy N hn a
    obtain ⟨G, L, gb, eg, _, em, _⟩ := levels q hq' 1 (Or.inl rfl) Y hy N hn a
    have g : AtM (table G L) q 1 := ⟨gb, fun i ↦ eg.read (gb.pos i) L⟩
    rw [rate_eq hq' (Or.inl rfl)]
    exact (b.cap g Y N a).trans_le em
  have h := band.spike (fun i ↦ (weight_pos_of_pos (b.basis.pos i)).le) hT hm
  rw [rate_eq hq' (Or.inl rfl)] at h
  exact (to_point b T hm).trans_le h

theorem absorb (hq : 0 < q) (hT : 1 ≤ T) (hm : 1 ≤ m) (hε : 0 < ε)
    (small : (m:ℝ)^(25/32:ℝ) ≤ (q:ℝ)*T^2) :
    T^2 + ((m:ℝ)/2)^(1+ε)/q ≤ 2 * (((q:ℝ)*T*m)^ε * T^2 * (m:ℝ)^(2*(7/64):ℝ)) := by
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from hq)
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := zero_lt_one.trans_le hm1
  have qp : 0 < (q:ℝ) := zero_lt_one.trans_le hq1
  have hmul : (m:ℝ) ≤ (q:ℝ)*T*m := le_mul_of_one_le_left mp.le (one_le_mul_of_one_le_of_one_le hq1 hT)
  have hpow := Real.one_le_rpow (hm1.trans hmul) hε.le
  have hr := Real.one_le_rpow hm1 (by norm_num : (0:ℝ) ≤ 2*(7/64))
  rw [two_mul]
  apply add_le_add
  · exact (le_mul_of_one_le_left (sq_nonneg T) hpow).trans
      (le_mul_of_one_le_right (by positivity) hr)
  · apply (div_le_iff₀ qp).mpr
    calc
      _ ≤ (m:ℝ)^(1+ε) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [mp]) (by positivity)
      _ = (m:ℝ)^(25/32:ℝ) * (m:ℝ)^(2*(7/64):ℝ) * (m:ℝ)^ε := by
        rw [← Real.rpow_add mp, ← Real.rpow_add mp]
        ring_nf
      _ ≤ (q:ℝ)*T^2 * (m:ℝ)^(2*(7/64):ℝ) * ((q:ℝ)*T*m)^ε :=
        mul_le_mul (mul_le_mul_of_nonneg_right small (by positivity))
          (Real.rpow_le_rpow mp.le hmul hε.le) (by positivity) (by positivity)
      _ = _ := by ring

/-- The only remaining BHM range. Equality at the boundary belongs to the sieve. -/
def Tail215 (s : P39.Selected39) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q], ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m → (q:ℝ) * T^2 < (m:ℝ)^(25/32:ℝ) →
      moment (refBook s q).ev (refBook s q).form (mc17 (refAt s q).basis.discrete T) m ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

theorem finite_of_tail (s : P39.Selected39) (src : Tail215 s) : Finite215 s := by
  intro ε hε
  obtain ⟨M,hM,sp⟩ := spike_bound s hε
  obtain ⟨C,hC⟩ := src ε hε
  refine ⟨max C (2*M), ?_⟩
  intro q hq T hT m hm
  have ht : 0 < T := zero_lt_one.trans_le hT
  rcases lt_or_ge ((q:ℝ)*T^2) ((m:ℝ)^(25/32:ℝ)) with hi|lo
  · exact (hC q T hT m hm hi).trans (by gcongr; exact le_max_left _ _)
  · refine (sp q T hT m hm).trans ((mul_le_mul_of_nonneg_left
      (absorb (NeZero.pos q) hT hm hε lo) hM.le).trans ?_)
    calc
      _ = (2*M) * ((q:ℝ)*T*m)^ε * T^2 * (m:ℝ)^(2*(7/64):ℝ) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem ens215_of_tail (s : P39.Selected39) (src : Tail215 s) : MichelA13.ENS215 :=
  ens215_of_finite s (finite_of_tail s src)

#print axioms spike_bound
#print axioms absorb
#print axioms ens215_of_tail
end B4
end GoldbachBelowTwo.Hydra051.Independent
