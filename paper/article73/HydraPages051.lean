import HydraEndpoint051
import CoreBMLeaf209
import P26Theorem216x212
import T17Literal216
import T17Gap216
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 180000
set_option maxHeartbeats 12000000
namespace GoldbachBelowTwo.Hydra051
open Audit217 Audit209.Budget Z216.Fold.Modes.Edge051 Z216.Fold.Print.T17
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper

theorem clean_of_page_lemma (hs : PageSystems) (h : Audit234.Lemma1Above 1) : CleanAxis := by
  intro j
  obtain ⟨D,hD⟩ := h _ (Review200.PrintedRaw.small_pos j)
  refine ⟨D,fun z k hz hk => ?_⟩
  have hp : 0 < z := by omega
  obtain ⟨κ,fi,⟨Q⟩⟩ := page_cusps hs hp
  exact (Audit234.lemma1_at_iff Q hp hk).mp (hD z k hz hk)

theorem integer_pages (hz : StandardGRH) (hp : Page152) (hb : Audit234.Lemma1Above 1)
    (pages : PageSystems) (he : P26Theorem12) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ N = p + r*q ∧
          r^100000000000000 ≤ q^69719243072854) := by
  have hf : FolioSystems := folio_iff_theorem12.mpr ⟨pages, he⟩
  have hw := weighted_one (folio_weight hf)
  have ho := Audit235.window_of_page152 hp
  have hraw := clean_axis_leaf_plus (by norm_num : (1:ℝ)/4 ≤ 877/2)
    hw ho.four.six (clean_of_page_lemma pages hb) pages
  exact integer_next hz (Review200.Curve.core_of_plus hraw)
#check @integer_pages
#print axioms integer_pages
end GoldbachBelowTwo.Hydra051
