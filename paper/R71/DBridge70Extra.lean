import DBridge70

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
open GoldbachBelowTwo
namespace Article169.DBridge70

/-- Pointwise alignment of Prefix54, the current pooled certificate, and the
Li-Liu target. The only remaining input is Strong66's existing pending bound. -/
theorem strong66_pointwise_bridge {N : ℕ} (hn : Article169.threshold ≤ N)
    (he : Even N) (hb : Article169.Prefix54.Uniform N)
    (hp : Article169.Peak66.pending N ≤ 63.549613211252 * Article169.H N) :
    Article169.Joint.Pooled N 1.710929119554 ∧
      GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  have hD := Article169.Strong66.count hn he hb hp
  exact ⟨Article169.Strong66.pooled hn he hb,
    D_lower_to_liliu (Article169.above hn) hD⟩

/-- Eventual alignment of Prefix54, Pooled, and LiLiu under the same pending
bound used by Strong66.eventual_count. -/
theorem strong66_eventual_bridge
    (h : ∀ᶠ N : ℕ in Filter.atTop, Even N →
      Article169.Peak66.pending N ≤ 63.549613211252 * Article169.H N) :
    ∀ᶠ N : ℕ in Filter.atTop, Even N →
      Article169.Prefix54.Uniform N ∧
      Article169.Joint.Pooled N 1.710929119554 ∧
      GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  filter_upwards [Article169.Prefix54.eventual,
    Article169.Strong66.eventual_count h,
    Filter.eventually_ge_atTop Article169.threshold] with N hb hd hn
  intro he
  exact ⟨hb, Article169.Strong66.pooled hn he hb,
    D_lower_to_liliu (Article169.above hn) (hd he)⟩

#print axioms strong66_pointwise_bridge
#print axioms strong66_eventual_bridge
end Article169.DBridge70
