import Article169.Truncation
import Article169.AllEven

/-! Results at the printed exponents. Each unproved analytic estimate is a
visible hypothesis. No GRH, spectral data or legacy imports occur in this library. -/
noncomputable section
set_option autoImplicit false
namespace Article169
open Tables

/-- After the low-product estimate only the high sector has an angular cost.
All errors are in the normalization after division of the signed weight by 18. -/
def HighEstimates : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ er ep eb : ℝ,
    RowEstimates N er ∧ Angular N ep ∧
    (Sector.highB N : ℝ) ≤ (badCost + eb) * H N ∧
    er + ep + eb + 1/10^150 ≤ fee

theorem include_low (a : HighEstimates) : Tables.AnalyticInput := by
  intro N he hn
  obtain ⟨er,ep,eb,hr,hp,hb,hf⟩ := a N he hn
  refine ⟨er,ep,eb + 1/10^150,hr,hp,?_,by linarith only [hf]⟩
  unfold Tables.Excluded
  linarith only [hb, Sector.reduction hn]

theorem explicit_count (a : HighEstimates) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (3439258:ℝ)/10^12 * H N < (D (349999/500000) N:ℝ) :=
  article312 (include_low a)

theorem explicit_exponent (a : HighEstimates) (N : ℕ) (he : Even N)
    (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (explicit_count a) N he hn

theorem all_even_exponent (hf : PublishedFinite) (hc : CellEstimates)
    (hb : BridgeEstimates) (ht : TailEstimates) (N : ℕ) (he : Even N) (hn : 4 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^2500 ≤ q^2499 := by
  obtain ⟨p,r,q,hp,hr,hq,hs,hb'⟩ := exponent_all (all_even hf hc hb ht) N he hn
  exact ⟨p,r,q,hp,hr,hq,hs,P17.pinAll.mp hb'⟩

#print axioms explicit_count
#print axioms explicit_exponent
#print axioms at_threshold
#print axioms all_even
#print axioms all_even_exponent
#print axioms Tables.sharp
#print axioms quantitative
#print axioms Sector.reduction
#print axioms P13.product_converges
#print axioms Tables.cap
#print axioms Finite.valid
end Article169
