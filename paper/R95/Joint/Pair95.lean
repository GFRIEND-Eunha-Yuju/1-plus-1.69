import B95N04
import B95N05
import B95N11
import B95N20
import B95N17
import High95
import A95N10
import A95N18

/-! The three to six prime factor counts are paid unconditionally.
The only remaining composite count here is the squarefree two-factor count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Pair95
open Finset Real
open Square94 (part rest simple)
variable {N m : ℕ}

theorem split (hn : threshold ≤ N) :
    ((rest N).card:ℝ) = ((part N 2).card:ℝ) + ((part N 3).card:ℝ) +
      (part N 4).card + (part N 5).card + (part N 6).card := by
  rw [Square94.pieces hn,show Icc 2 6 = ({2,3,4,5,6}:Finset ℕ) by decide]
  norm_num [sum_insert]
  ring

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) - (part N 2).card + B95N20.credit N <
      6.07496212075695534655734 * H N := by
  linarith only [split hn,B95N20.three hn he,B95N04.four hn he,B95N05.five hn he,
    High95.six hn he,P13.hpos (above hn)]

def retained (N : ℕ) := Composite94.saved N + A95N11.gain N + B95N11.bonus N / 2 +
  B95N20.credit N + (A93N10.hits N).card + (A95N18.supplement N).card

def limit (N : ℕ) := 0.8718115527776867234298806 * H N + retained N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (limit N - (part N 2).card) < (D b170 N:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h
  unfold limit retained
  linarith only [h,high hn he,B95N11.count hn he]

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  unfold retained
  have h1 := Composite94.saved_nn N
  have h2 := A95N11.gain_nn N
  have h3 := B95N11.bonus_nn N
  have := B95N20.credit_nn hn he
  positivity

theorem floor (hn : threshold ≤ N) (he : Even N) :
    0.8718115527776867234298806 * H N ≤ limit N :=
  le_add_of_nonneg_right (retained_nn hn he)

def quadLimit (N : ℕ) := limit N - H N / 10^150
theorem quadMargin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (quadLimit N - (B95N17.actual N).card) < (D b170 N:ℝ) := by
  have h := margin hn he
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  unfold quadLimit
  linarith only [h,B95N17.bad_tiny hn]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((B95N17.actual N).card:ℝ) ≤ quadLimit N) : Statement312 := by
  intro N he hn
  linarith only [quadMargin hn he,h N he hn]

def keep (m : ℕ) := m.Prime ∨ m.primeFactorsList.length = 2
def good (N : ℕ) := (simple N).filter keep

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.8718149920356867234298806 * H N + Composite94.saved N + A95N11.gain N + B95N11.bonus N / 2 +
      B95N20.credit N < ((good N).card:ℝ) := by
  have h : (good N).card + ((simple N).filter fun m => ¬ keep m).card = (simple N).card :=
    card_filter_add_card_filter_not keep
  have hi : ((simple N).filter fun m => ¬ keep m) ⊆ rest N \ part N 2 := by
    intro m hm
    obtain ⟨hm,hnk⟩ := mem_filter.mp hm
    obtain ⟨ha,hs⟩ := mem_filter.mp hm
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,fun hp => hnk (.inl hp)⟩,hs⟩,
      fun hp => hnk (.inr (mem_filter.mp hp).2)⟩
  have h' : (simple N).card + (part N 2).card ≤ (good N).card + (rest N).card := by
    have ha := card_sdiff_add_card_eq_card (show part N 2 ⊆ rest N from filter_subset _ _)
    have hb := card_le_card hi
    omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h'
  rw [Nat.cast_add,Nat.cast_add] at hc
  linarith only [hc,B95N11.count hn he,high hn he]

theorem count_plain (hn : threshold ≤ N) (he : Even N) :
    0.8718149920356867234298806 * H N < ((good N).card:ℝ) := by
  linarith only [count hn he,Composite94.saved_nn N,A95N11.gain_nn N,
    B95N11.bonus_nn N,B95N20.credit_nn hn he]

theorem factors (hn : threshold ≤ N) (hm : m ∈ part N 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ m = a*b ∧
      (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ) := by
  obtain ⟨hr,hk⟩ := mem_filter.mp hm
  obtain ⟨hc,hs⟩ := mem_filter.mp hr
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  obtain ⟨ht,_,hw⟩ := (Distinct94.shape hn ha).2.2.resolve_left hp
  obtain ⟨a,b,hab,hab'⟩ := card_eq_two.mp ((A95N05.factor_card (zero_lt_one.trans ht) hs).trans hk)
  have hi : a ∈ m.primeFactors := by rw [hab']; simp
  have hj : b ∈ m.primeFactors := by rw [hab']; simp
  have hx := Nat.prod_primeFactors_of_squarefree hs
  rw [hab',prod_insert (by simpa using hab : a ∉ ({b}:Finset ℕ)),prod_singleton] at hx
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨a,b,(Nat.mem_primeFactors.mp hi).1,(Nat.mem_primeFactors.mp hj).1,h,hx.symm,
      hw a (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hi)⟩
  exact ⟨b,a,(Nat.mem_primeFactors.mp hj).1,(Nat.mem_primeFactors.mp hi).1,h,
    hx.symm.trans (mul_comm _ _),hw b (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hj)⟩

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ S : Finset ℕ, 0.8718149920356867234298806 * GoldbachBelowTwo.H N < (S.card:ℝ) ∧
      ∀ m ∈ S, m < N ∧ Squarefree m ∧
        (∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-m = r*q ∧
          (r:ℝ) ≤ (q:ℝ)^GoldbachBelowTwo.b170) ∧
        (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ m = a*b ∧
          (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨good N,by linarith only [count hn he,Composite94.saved_nn N,A95N11.gain_nn N,B95N11.bonus_nn N,
    B95N20.credit_nn hn he],?_⟩
  intro m hm
  obtain ⟨hm,hk⟩ := mem_filter.mp hm
  obtain ⟨ha,hs⟩ := mem_filter.mp hm
  obtain ⟨hl,hb,_⟩ := Distinct94.shape hn ha
  refine ⟨hl,hs,hb,?_⟩
  by_cases hp : m.Prime
  · exact .inl hp
  exact .inr (factors hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,hs⟩,
    Or.resolve_left hk hp⟩))

#print axioms high
#print axioms article
#print axioms explicit
end Article169.Pair95
