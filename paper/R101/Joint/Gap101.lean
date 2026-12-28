import Rank101
import A101N15
import A101N16
import A101N20

/-! Necessary consequences of a shortfall at the original exponent.
All estimates preceding the last two invocations are pointwise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.Gap101
open Finset Real Rank101
open V04 (size)
open A99N02 (triples label weight)
open A100N15 (window wings)
variable {N : ℕ}

def low (N : ℕ) := (triples N).filter fun t => size N t.1 < 0.28

theorem region_eq (hn : threshold ≤ N) :
    (triples N \ A100N02.actual N) \ A101N01.layer N = low N := by
  ext ⟨a,b,c⟩
  constructor
  · intro h
    obtain ⟨h,hnot⟩ := mem_sdiff.mp h
    obtain ⟨ht,ha⟩ := mem_sdiff.mp h
    refine mem_filter.mpr ⟨ht,?_⟩
    change size N a < 0.28
    by_contra! h₀
    have h₁ : 0.2945 ≤ size N a := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨ht,h₀,h⟩)
    obtain ⟨hab,hbc,_⟩ := A101N01.sizes hn ht
    apply ha
    refine mem_filter.mpr ⟨ht,mem_filter.mpr ⟨(A99N02.recover ht).1,?_⟩⟩
    rw [(A99N02.recover ht).2.2]
    refine ⟨(mem_filter.mp ht).2.2.2.2.2.1,?_⟩
    intro p hp
    have hf := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp
    rw [(A99N02.recover ht).2.1] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact h₁
    · exact h₁.trans hab
    exact (h₁.trans hab).trans hbc
  intro h
  obtain ⟨ht,hl⟩ := mem_filter.mp h
  change size N a < 0.28 at hl
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht,?_⟩,fun h => hl.not_ge (mem_filter.mp h).2.1⟩
  intro h
  have hcut := (mem_filter.mp (mem_filter.mp h).2).2
  rw [(A99N02.recover ht).2.2] at hcut
  exact (hl.trans (by norm_num : (0.28:ℝ) < 0.2945)).not_ge
    (hcut.2 a (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [(A99N02.recover ht).2.1])))

def paying (N : ℕ) := (low N).filter fun t => weight (label N t) ≠ 0
def pairs (N : ℕ) := (paying N).filter fun t => (A101N17.word (label N t)).length = 2
def bill (N : ℕ) := 14.8301887 * ((paying N).card:ℝ) - 3.1698113 * (pairs N).card

theorem low_price (hn : threshold ≤ N) : Rank101.lower N ≤ bill N := by
  unfold Rank101.lower A101N01.rest
  rw [region_eq hn]
  have h : (∑ t ∈ low N, weight (label N t)) = ∑ t ∈ paying N, weight (label N t) := by
    symm
    refine sum_subset (filter_subset _ _) fun t ht hh => ?_
    by_contra h
    exact hh (mem_filter.mpr ⟨ht,h⟩)
  have hb : ∀ t ∈ paying N, weight (label N t) +
      (if (A101N17.word (label N t)).length = 2 then (3.1698113:ℝ) else 0) ≤ 14.8301887 := by
    intro t ht
    have hl := (mem_filter.mp ht).1
    rw [← region_eq hn] at hl
    have hc := A101N17.cap hn (mem_sdiff.mp hl).1
    split
    · linarith only [hc.2.1 (by assumption)]
    exact (add_zero _).trans_le hc.1
  have hs := sum_le_sum hb
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  rw [h,bill,pairs]
  linarith only [hs]

def expanded (N : ℕ) :=
  Joint100.net N + A101N16.increment N + (A101N16.border N).card

theorem extension (hn : threshold ≤ N) (he : Even N) :
    Joint100.net N ≤ expanded N ∧ expanded N ≤ (D b170 N:ℝ) + 2e-300 * H N := by
  unfold expanded
  constructor
  · linarith only [A101N16.gain_nn N,A101N16.increment_ge hn,Nat.cast_nonneg (α:=ℝ) (A101N16.border N).card]
  linarith only [A101N16.full_expanded hn he]

theorem middle (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.01312330274485888989268 * H N + Gap100.reward N <
      (D b170 N:ℝ) + (window N 0.423 0.488).card := by
  have h := A101N20.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold Gap100.reward
  linarith only [h,A101N15.two_wings hn he]

def deficit (N : ℕ) :=
  min (Gap100.deficit N) (min ((Rank101.lower N + last N - available N) / 18)
    (min (((window N 0.423 0.488).card:ℝ) - (0.01312330274485888989268 * H N + Gap100.reward N))
      ((3439258/10^12 + 3e-300) * H N - expanded N)))

theorem combined (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - deficit N < (D b170 N:ℝ) := by
  rw [sub_lt_comm,deficit,lt_min_iff,lt_min_iff,lt_min_iff]
  refine ⟨sub_lt_comm.mp (Gap100.combined hn he),?_,?_,?_⟩
  · linarith only [Rank101.margin hn he]
  · linarith only [middle hn he]
  linarith only [(extension hn he).2,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    available N < Rank101.lower N + last N ∧
    available N < bill N + last N ∧
    0.01312330274485888989268 * H N + Gap100.reward N < ((window N 0.423 0.488).card:ℝ) ∧
    expanded N ≤ (3439258/10^12 + 2e-300) * H N := by
  have hl : available N < Rank101.lower N + last N := by linarith only [Rank101.margin hn he,h]
  refine ⟨hl,hl.trans_le (add_le_add (low_price hn) le_rfl),?_,?_⟩
  · linarith only [middle hn he,h]
  linarith only [(extension hn he).2,h]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N → deficit N ≤ 0) : Statement312 := by
  intro N he hn
  linarith only [combined hn he,h N he hn]

theorem article_of_low (h : ∀ N : ℕ, Even N → threshold ≤ N →
    bill N + last N ≤ available N) : Statement312 := by
  apply Rank101.article
  intro N he hn
  exact (add_le_add (low_price hn) le_rfl).trans (h N he hn)

#print axioms region_eq
#print axioms low_price
#print axioms combined
#print axioms forced
#print axioms article
end Article169.Gap101
