import Dual101
import A101N17

/-! Apply the adaptive triangular bound to the actual rank-three remainder.
The switch tests only the three-factor product when computing the row price.
Rows not covered by the distribution theorem keep their full cost. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.Projected101
open Finset Real Density101
open A99N02 (Triple triples prod3 shift weight label)
open A100N02 (actual remainder)
open Dual101 (ceiling refund)
variable {N : ℕ} {t : Triple}

def lower (N : ℕ) := triples N \ actual N
def inside (N : ℕ) := (lower N).filter (fun t => prod3 t ∈ B95N20.triples N)
def values (N : ℕ) := (inside N).image prod3
def charge (N m : ℕ) : ℝ :=
  if Sift.cut 0.2945 N m then 0 else min 14.8301887 (U20.residual N m)
def other (N : ℕ) := ∑ t ∈ lower N \ inside N, weight (label N t)
def bill (N : ℕ) := priceFactor * H N * volume N (ceiling N (charge N)) + 14.8301887 * (H N / 10^241)
def balance (N : ℕ) := bill N + other N - refund N (values N) (charge N)

theorem bounds (N m : ℕ) : charge N m ∈ Set.Icc (0:ℝ) 14.8301887 := by
  unfold charge
  split
  · exact ⟨le_rfl,by norm_num⟩
  exact ⟨le_min (by norm_num) (le_max_right _ _),min_le_left _ _⟩

theorem exact_row (hn : threshold ≤ N) (h : t ∈ lower N) :
    charge N (prod3 t) = weight (label N t) := by
  have cap := (A101N17.cap hn h).1
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ht,hp⟩ := mem_sdiff.mp h
  have hcut : ¬ Sift.cut 0.2945 N (prod3 (a,b,c)) := by
    intro hc
    refine hp (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨(A99N02.recover ht).1,?_⟩⟩)
    rw [(A99N02.recover ht).2.2]
    exact hc
  rw [charge,ite_eq_right hcut,prod3,A99N02.exact_weight ht]
  exact min_eq_right cap

theorem sub (N : ℕ) : values N ⊆ B95N20.triples N := by
  intro m hm
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  exact (mem_filter.mp ht).2

theorem inj (N : ℕ) : Set.InjOn prod3 (inside N) := by
  have hs : inside N ⊆ triples N := (filter_subset _ _).trans sdiff_subset
  intro x hx y hy e
  exact A99N02.unique (hs hx) (hs hy) (by rw [shift,shift,e])

theorem decomposition (hn : threshold ≤ N) :
    remainder N = other N + (∑ m ∈ values N, charge N m) := by
  rw [values,sum_image (inj N)]
  have hs : inside N ⊆ lower N := filter_subset _ _
  have hh : (∑ t ∈ inside N, (charge N (prod3 t))) =
      ∑ t ∈ inside N, weight (label N t) :=
    sum_congr rfl (fun _ ht => exact_row hn (hs ht))
  rw [hh,other,sum_sdiff hs]
  rfl

theorem positive_refund (hn : threshold ≤ N) (he : Even N) :
    0 ≤ refund N (values N) (charge N) :=
  Dual101.refund_nn hn he (sub N) (by norm_num : (0:ℝ) ≤ 14.8301887) (bounds N)

theorem estimate (hn : threshold ≤ N) (he : Even N) :
    remainder N ≤ balance N := by
  have hw := Dual101.switched hn he (sub N) (by norm_num : (0:ℝ) ≤ 14.8301887) (bounds N)
  rw [decomposition hn,balance,bill]
  linarith only [hw]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (8.53526470425464620765080 * H N + Rank100.credits N -
      A99N13.tailDebt N - balance N) / 18 < (D b170 N:ℝ) := by
  linarith only [High100.margin hn he,estimate hn he]

#print axioms exact_row
#print axioms decomposition
#print axioms positive_refund
#print axioms estimate
#print axioms margin
end Article169.Projected101
