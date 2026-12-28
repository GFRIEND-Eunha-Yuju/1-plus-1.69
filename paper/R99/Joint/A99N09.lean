import A98N14
import B95N08

/-! On the actual switched box, each singleton stop of the lower sieve
can be extended by every other available prime to a short upper ticket.
Only the two orientations can collide. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A99N09
open Finset Real
open A93N08 (factors)
open A94N08 (tickets short)
open B95N08 (returns)
open B90N09 (box)
open A90N09.Joint (payment weight radius)
open A90N09.Coupled (band)
open B90N03.Lower (lw)
open B90N03 (test)
variable {N : ℕ} {x : ℕ × ℕ}
attribute [local irreducible] Mertens52.start Mertens52.eps

def singles (N : ℕ) (x : ℕ × ℕ) :=
  (factors N x).filter fun q ↦ ({q} : Finset ℕ) ∈ returns N x

private theorem double_count (S A : Finset ℕ) (W : Finset (Finset ℕ)) (sub : S ⊆ A)
    (hext : ∀ a ∈ S, ∀ b ∈ A, b ≠ a → ({a,b} : Finset ℕ) ∈ W) :
    S.card * (A.card - 1) ≤ 2 * W.card := by
  let E := S.sigma fun q ↦ A.erase q
  have ce : E.card = S.card * (A.card - 1) := by
    unfold E
    rw [card_sigma]
    calc
      _ = ∑ _q ∈ S, (A.card - 1) := by
        refine sum_congr rfl fun q hq ↦ ?_
        rw [card_erase_of_mem (sub hq)]
      _ = _ := by simp
  let f : (Σ _ : ℕ, ℕ) → Finset ℕ × Bool := fun z ↦ ({z.1,z.2},decide (z.1 < z.2))
  have hi : Set.InjOn f ↑E := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    have hp : ({a,b} : Finset ℕ) = {c,d} := congrArg Prod.fst he
    have ho : decide (a<b) = decide (c<d) := congrArg Prod.snd he
    have hor : a<b ↔ c<d := by simpa using ho
    have ha : a = c ∨ a = d := by
      simpa using (show a ∈ ({c,d} : Finset ℕ) by rw [← hp]; simp)
    have hb : b = c ∨ b = d := by
      simpa using (show b ∈ ({c,d} : Finset ℕ) by rw [← hp]; simp)
    have hne : b ≠ a := (mem_erase.mp (mem_sigma.mp hx).2).1
    have e₁ : a = c := by omega
    have e₂ : b = d := by omega
    rw [e₁,e₂]
  have hsub : E.image f ⊆ W ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_sigma.mp he
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    exact mem_product.mpr ⟨hext a ha b hb hne,mem_univ _⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi,ce,card_product,show (univ : Finset Bool).card = 2 by decide,
    Nat.mul_comm _ 2] at hc
  exact hc

theorem incidence (N : ℕ) (x : ℕ × ℕ) :
    (singles N x).card * ((factors N x).card - 2) ≤ 2 * (short N x).card := by
  by_cases h : (factors N x).Nonempty
  · let p := (factors N x).min' h
    let A := (factors N x).erase p
    simp only [singles,returns,short,dite_eq_left h]
    by_cases hw : Mertens52.start ≤ (factors N x).min' h
    case neg => simp [hw]
    simp only [ite_eq_left hw]
    let S := (factors N x).filter fun q ↦ ({q} : Finset ℕ) ∈ B95N08.stops (radius N) (factors N x) p
    have sub (q : ℕ) (hq : q ∈ S) :
        q ∈ A ∧ radius N ≤ (q:ℝ)*p^3 := by
      obtain ⟨hs,_,_,he⟩ := mem_filter.mp (mem_filter.mp hq).2
      exact ⟨singleton_subset_iff.mp (mem_powerset.mp hs),by simpa using he⟩
    have ha : A.card - 1 = (factors N x).card - 2 := by
      unfold A p
      rw [card_erase_of_mem (min'_mem _ h),Nat.sub_sub]
    rw [← ha]
    apply double_count S A _ (fun q hq ↦ (sub q hq).1)
    intro a ha b hb hne
    obtain ⟨ha,hr⟩ := sub a ha
    have hb1 : 1 ≤ (b:ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_erase.mp hb).2).one_lt.le
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · exact insert_subset ha (singleton_subset_iff.mpr hb)
    · simp [hne.symm]
    · rw [prod_insert (by simp [hne.symm]),prod_singleton]
      exact hr.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (Nat.cast_nonneg a) hb1) (by positivity))
  · simp [singles,not_nonempty_iff_eq_empty.mp h]


open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.B95N08.lower_expand from B95N08

theorem low_exact (hn : threshold ≤ N) (hx : x ∈ box N) :
    payment N (lw N) x + ((returns N x).card : ℝ) = test N x := by
  rw [A94N08.sift_value]
  by_cases h : (factors N x).Nonempty
  · rw [ite_eq_left h,B95N08.returns_exact hn hx,A94N19.back]
    have hl : payment N (lw N) x ≤ test N x := (Annulus94.test_bounds hn hx).1
    rw [A94N08.sift_value,ite_eq_left h] at hl
    rw [max_eq_right (neg_nonneg.mpr hl),add_neg_cancel]
  · rw [ite_eq_right h,Article169.B95N08.lower_expand hn hx,returns,dite_eq_right h,
      not_nonempty_iff_eq_empty.mp h]
    simp [sum_filter,DMinus,descPrimes,riCond]

/-- After paying the singleton lower stops, every additional cut factor
above four earns half a unit per singleton. Keep both longer tails. -/
def balance (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (((factors N x).card : ℝ) - 4) * (singles N x).card / 2 +
    ((tickets N x).card : ℝ) - (short N x).card -
      (((returns N x).card : ℝ) - (singles N x).card)

theorem row_bound (hn : threshold ≤ N) (hx : x ∈ box N) :
    2 * test N x + balance N x ≤ payment N (weight N) x + payment N (lw N) x := by
  have h : ((singles N x).card:ℝ) * (((factors N x).card - 2 : ℕ):ℝ) ≤
      2 * (short N x).card := by exact_mod_cast incidence N x
  have hle : ((factors N x).card:ℝ) ≤ (((factors N x).card - 2 : ℕ):ℝ) + 2 := by
    exact_mod_cast (show (factors N x).card ≤ (factors N x).card - 2 + 2 by omega)
  unfold balance
  linarith only [h,mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α:=ℝ) (singles N x).card),
    low_exact hn hx,A94N08.pointwise hn hx]

def lowModel (N : ℕ) : ℝ :=
  (B90N03.Lower.mass N + 1/10^12 * CN N / log N) * (box N).card

theorem mixed_mass (hn : threshold ≤ N) (he : Even N) :
    2 * B90N09.mass N + (∑ x ∈ box N, balance N x) + B95N09.edgeSaving N +
      B95N09.stripBonus N <
      5.706844817370738595393040715321582 * H N + lowModel N + H N / 10^241 := by
  have hs : band N ⊆ Annulus94.support N :=
    Annulus94.support_sub hn (by norm_num [A90N09.edge])
  have hb := A88N05.band_above hn (show 0.166633 ≤ A90N09.edge by norm_num [A90N09.edge])
  have hl := (abs_le.mp (Annulus94.lower_approx hn he hs hs hb)).2
  have hh := sum_le_sum (s:=box N) fun x hx ↦ row_bound hn hx
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hh
  change 2 * B90N09.mass N + _ ≤ A95N08.gross N +
      ∑ x ∈ box N, Annulus94.pay N false x at hh
  change (∑ x ∈ box N, Annulus94.pay N false x) - B90N03.Lower.mass N * (box N).card ≤
      (1/10^12 * CN N / log N) * (box N).card + H N / 10^241 at hl
  unfold lowModel
  linarith only [hh,hl,B95N09.mass_split hn he,A95N08.gross_eq hn]

/-- Prime-free right side. The far rows and the other negative rows
are disjoint and all upper tickets of length at least four survive. -/
theorem bad_bound (hn : threshold ≤ N) (he : Even N) :
    4 * ((B b170 N:ℝ) + (A95N02.far N).card + (A93N10.hits N).card) +
      2 * (((A95N02.other N).card:ℝ) + B90N03.falsePlus N) +
      (∑ x ∈ box N, balance N x) + B95N09.edgeSaving N + B95N09.stripBonus N <
      5.706844817370738595393040715321582 * H N + lowModel N + H N / 10^148 := by
  linarith only [mixed_mass hn he,A95N02.account hn,A93N10.bad_exact hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

#print axioms incidence
#print axioms low_exact
#print axioms row_bound
#print axioms mixed_mass
#print axioms bad_bound
end Article169.A99N09
