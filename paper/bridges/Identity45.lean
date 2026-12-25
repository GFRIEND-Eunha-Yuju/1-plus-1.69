import Article169.Sector
import Article169.AllEven
import GoldbachBelowTwo.Core.SingularSeries
set_option autoImplicit false
namespace Article169.Nero
open scoped Classical
theorem d (b : ℝ) (N : ℕ) : D b N = GoldbachBelowTwo.D b N := by
  unfold D GoldbachBelowTwo.D
  apply congrArg Finset.card
  ext p
  constructor
  · intro hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h₁
    exact Finset.mem_filter.mpr ⟨ha,hb,h₂⟩
  · intro hx
    obtain ⟨ha,hb,hf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,hb⟩,hf⟩
theorem h (N : ℕ) : H N = GoldbachBelowTwo.H N := rfl
theorem e (j t : ℕ) : E j t = GoldbachBelowTwo.E j t := by
  induction j with
  | zero => rfl
  | succ j ih => rw [E,GoldbachBelowTwo.E,ih]
theorem positive (b : ℝ) (N : ℕ) :
    0 < D b N ↔ GoldbachBelowTwo.LiLiu b N := by
  rw [d]
  simp only [GoldbachBelowTwo.D,GoldbachBelowTwo.LiLiu,Finset.card_pos,Finset.Nonempty,
    Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨p,hl,hp,hf⟩
    exact ⟨p,hp,hl,hf⟩
  · rintro ⟨p,hp,hl,hf⟩
    exact ⟨p,hl,hp,hf⟩

theorem explicit (a : Tables.AnalyticInput) (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N < (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← e] at hn
  rw [← h, ← d]
  have hh := Tables.article312 a N he hn
  exact ⟨hh, (positive b170 N).mp (positive_count (above hn) (by norm_num) hh)⟩

theorem all (hf : PublishedFinite) (hc : CellEstimates) (hb : BridgeEstimates)
    (ht : TailEstimates) (N : ℕ) (he : Even N) (hn : 4 ≤ N) :
    GoldbachBelowTwo.LiLiu (2499/2500) N :=
  (positive bAll N).mp (all_even hf hc hb ht N he hn)
#print axioms explicit
#print axioms all
end Article169.Nero
