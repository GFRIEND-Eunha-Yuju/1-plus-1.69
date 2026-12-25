import ScalarRoot63

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve

namespace GoldbachBelowTwo.Hydra051.Cut59

/-- Transfer each finite cap at infinity to the prescribed table before spiking
at the closed right endpoint. Both constants are those of the original sieve. -/
theorem spikes64 (s : TwoBand62) (d : ℝ) (hd : 0 < d) :
    ∃ M P : ℝ, 0 < M ∧ 0 < P ∧ ∀ q : ℕ, 0 < q →
      ∀ (F : Maa) (K : HolData) (base : (table F K).BasisAt q),
      Expansion F 1 → Petersson (areaAt q) q K → ∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
      Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h ≤
        M * B d Y q h ∧
      Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h ≤
        P * B d Y q h := by
  obtain ⟨M, P, hM, hP, levels⟩ := s d hd
  refine ⟨M, P, hM, hP, ?_⟩
  intro q hq F K base ei pe h hh Y hy
  have both (T : ℝ) (ht : 1 ≤ T) (N : ℝ) (hn : 1/2 ≤ N) (a : ℕ → ℂ) :
      Audit236.energy (mc17 base.discrete T) (mW (table F K)) (rm17 (table F K) 1 false) N a ≤
        M * (T^2 + N^(1+d)/q) * l2sq N a ∧
      Audit236.energy (hc17 (table F K) T) (wh17 (table F K)) (rh17 (table F K) 1) N a ≤
        P * (T^2 + N^(1+d)/q) * l2sq N a := by
    obtain ⟨G, L, gb, gi, pl, em, eh⟩ := levels q hq 1 (.inl rfl) T ht N hn a
    obtain ⟨eqM, eqH⟩ := Estimate62.energy_eq hq base ei pe gb gi pl T N a
    exact ⟨eqM.trans_le em, eqH.trans_le eh⟩
  have bm : Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) q q M d := by
    intro T ht N hn a
    rw [rate_eq hq (Or.inl rfl)]
    exact (both T ht N hn a).1
  have bh : Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) q q P d := by
    intro T ht N hn a
    rw [rate_eq hq (Or.inl rfl)]
    exact (both T ht N hn a).2
  constructor
  · simpa only [B, rhs26, one_mul, Audit236.point] using
      bm.spike (fun i ↦ (weight_pos_of_pos (base.pos i)).le) hy hh
  · simpa only [B, rhs26, one_mul, Audit236.point] using
      bh.spike (fun _ ↦ Nat.cast_nonneg _) hy hh

#check @spikes64
#print axioms spikes64
end GoldbachBelowTwo.Hydra051.Cut59
