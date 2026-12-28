import Overlap93

/-! R94 task 15. Retain the second and third elementary symmetric terms
in the short quartic simplex. Apply A93N17.moment to the exact size
weight. For the diagonal payment, mark a single coordinate and integrate
the remaining triple with its reduced allotment of logarithmic size.

The central image is the full unsieved region in A93N12.region_count.
All short moduli have four distinct prime divisors, so the two charges
have disjoint supports. The signed estimates use Best93.credit unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A94N15
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open V04 (size)
open R74Quartic (wt band)
open A92N08 (bill short)
open A93N15 (cutCount cum moments gap F)
open private Article169.A93N15.prime
  Article169.A93N15.fit_nn Article169.A93N15.truncated
  Article169.A93N15.cum_mass from A93N15
variable {N : ℕ} {t : Finset ℕ}
local notation "δ" => (0.00000002:ℝ)
local notation "μ" => (0.000000229800000000000000002:ℝ)
local notation "L" => (898390:ℕ)
local notation "J" => (1093560:ℕ)
local notation "z₄" => (0.079899:ℝ)
local notation "T₀" => (0.0218712:ℝ)
local notation "a₀" => (11.49:ℝ)
local notation "c₀" => (66.01005:ℝ)
local notation "d₀" => (252.8184915:ℝ)
local notation "h₀" => (0.007104:ℝ)

open private Article169.A93N17.moment from A93N17
open private Article169.A93N15.missing from A93N15

def piece (N i q : ℕ) : ℝ :=
  if i*δ ≤ size N q - ordinary ∧ size N q - ordinary < (i+1:ℕ)*δ
    then a₀ * size N q else 0

private theorem piece_nn (N i q : ℕ) : 0 ≤ piece N i q := by
  unfold piece
  split
  · rename_i h
    have hp : 0 ≤ size N q := by
      have := h.1
      unfold ordinary at this
      linarith only [this,Nat.cast_nonneg (α:=ℝ) i]
    positivity
  · exact le_rfl

/-- Match the interval weight exactly to the first moment of the primes. -/
theorem exact_interval (hn : threshold ≤ N) (i : ℕ) :
    (∑ q ∈ band N, piece N i q * Z13.a q) ≤ μ := by
  let a := ordinary + i*δ
  let b := ordinary + (i+1:ℕ)*δ
  have ha : 0.01 ≤ a := by unfold a ordinary; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have e : b-a = δ := by unfold b a; push_cast; ring
  have hab : a ≤ b := by linarith only [e]
  have hs : (band N).filter (fun q ↦ i*δ ≤ size N q - ordinary ∧
      size N q - ordinary < (i+1:ℕ)*δ) ⊆ V04.band N a b := by
    intro q hq
    obtain ⟨hq,hl,hu⟩ := mem_filter.mp hq
    rw [band,BD11.band_eq hn (by decide : 0 < 16),
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at hq
    obtain ⟨hs,hd⟩ := mem_filter.mp hq
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hcut : Cut.z N 0.105 ≤ N :=
      Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le hN (by norm_num))
    refine V04.mem_band.mpr ⟨Nat.primesBelow_mono hcut (mem_sdiff.mp hs).1,hd,?_,?_⟩
    · unfold a; linarith only [hl]
    · unfold b; linarith only [hu]
  have hp := Article169.A93N17.moment hn ha hab hs
  rw [e] at hp
  simp only [piece,ite_mul,zero_mul,← sum_filter]
  simp_rw [Z13.a,mul_assoc,mul_one_div]
  rw [← mul_sum]
  linarith only [hp]

def squares (N : ℕ) (t : Finset ℕ) : ℝ :=
  ∑ p ∈ t, (size N p - ordinary)^2

def second (N : ℕ) (t : Finset ℕ) : ℝ :=
  max 0 (Quartic70.excess N t ^ 2 - squares N t)

def cubes (N : ℕ) (t : Finset ℕ) : ℝ :=
  ∑ p ∈ t, (size N p - ordinary)^3

/-- Six times the third elementary symmetric function of the excesses. -/
def third (N : ℕ) (t : Finset ℕ) : ℝ :=
  max 0 (Quartic70.excess N t ^ 3 -
    3 * Quartic70.excess N t * squares N t + 2 * cubes N t)

def strong (N j : ℕ) (t : Finset ℕ) :=
  if Quartic70.excess N t < j*δ then A93N15.slope N t + c₀ * second N t + d₀ * third N t else 0

def mass (N k j : ℕ) :=
  ∑ t ∈ (band N).powersetCard k, strong N j t * wt t

private theorem strong_nn (N j : ℕ) (t : Finset ℕ) : 0 ≤ strong N j t := by
  unfold strong A93N15.slope second third
  split <;> positivity

private theorem carry {q : ℕ} (hq : q ∈ t) (hx : 0 ≤ size N q - ordinary)
    (hy : 0 ≤ Quartic70.excess N (t.erase q)) :
    A93N15.slope N t + c₀ * second N t + d₀ * third N t ≤
      (1 + a₀ * (size N q - ordinary)) *
        (A93N15.slope N (t.erase q) + c₀ * second N (t.erase q) + d₀ * third N (t.erase q)) := by
  have e : Quartic70.excess N t =
      Quartic70.excess N (t.erase q) + (size N q - ordinary) :=
    (sum_erase_add _ _ hq).symm
  have d : squares N t = squares N (t.erase q) + (size N q - ordinary)^2 :=
    (sum_erase_add _ _ hq).symm
  have hs : 0 ≤ second N (t.erase q) := le_max_left _ _
  have h : second N t ≤ second N (t.erase q) +
      2 * (size N q - ordinary) * Quartic70.excess N (t.erase q) := by
    apply max_le (add_nonneg hs (by positivity))
    rw [e,d]
    linarith only [show Quartic70.excess N (t.erase q)^2 - squares N (t.erase q) ≤
      second N (t.erase q) from le_max_right _ _]
  have hc : cubes N t = cubes N (t.erase q) + (size N q - ordinary)^3 :=
    (sum_erase_add _ _ hq).symm
  have ht : 0 ≤ third N (t.erase q) := le_max_left _ _
  have h3 : third N t ≤ third N (t.erase q) +
      3 * (size N q - ordinary) * second N (t.erase q) := by
    apply max_le (add_nonneg ht (by positivity))
    rw [e,d,hc]
    have h2 : Quartic70.excess N (t.erase q)^2 - squares N (t.erase q) ≤
        second N (t.erase q) := le_max_right _ _
    have hu : Quartic70.excess N (t.erase q)^3 -
        3 * Quartic70.excess N (t.erase q) * squares N (t.erase q) +
        2 * cubes N (t.erase q) ≤ third N (t.erase q) := le_max_right _ _
    linarith only [hu,mul_le_mul_of_nonneg_left h2 hx]
  unfold A93N15.slope
  rw [e,max_eq_right (add_nonneg hy hx),max_eq_right hy]
  linarith only [h,h3,mul_nonneg hx ht]

/-- The same index works for the cubic lift and the marked triple. -/
private theorem index {j q : ℕ} (ht : t ⊆ band N) (hq : q ∈ t)
    (hf : Quartic70.excess N t < j*δ) :
    ∃ i ∈ range (min j L),
      1 + a₀ * (size N q - ordinary) ≤ piece N i q ∧
      size N q - ordinary < (i+1:ℕ)*δ ∧
      Quartic70.excess N (t.erase q) < (j-i:ℕ)*δ ∧
      0 ≤ size N q - ordinary ∧ 0 ≤ Quartic70.excess N (t.erase q) := by
  have hg (p : ℕ) (hp : p ∈ t) : 0 ≤ size N p - ordinary :=
    sub_nonneg.mpr (BM19.band_size (ht hp)).1
  let i := ⌊(size N q - ordinary) / δ⌋₊
  have hl : i*δ ≤ size N q - ordinary :=
    (le_div_iff₀ (by norm_num : 0 < δ)).mp (Nat.floor_le (div_nonneg (hg q hq) (by norm_num)))
  have hu : size N q - ordinary < (i+1:ℕ)*δ := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀ (by norm_num : 0 < δ)).mp (Nat.lt_floor_add_one _)
  have he : Quartic70.excess N (t.erase q) + (size N q - ordinary) = Quartic70.excess N t :=
    sum_erase_add _ _ hq
  have hn : 0 ≤ Quartic70.excess N (t.erase q) :=
    sum_nonneg fun p hp ↦ hg p (mem_of_mem_erase hp)
  have hij : i < j := by
    exact_mod_cast (show (i:ℝ) < j by linarith only [hl,he,hf,hn])
  have hmax := (BM19.band_size (ht hq)).2
  have hil : i < L := by
    have hlt : (i:ℝ) < (L:ℝ) := by
      unfold ordinary at hl
      norm_num only [Nat.cast_ofNat]
      linarith only [hl,hmax]
    exact_mod_cast hlt
  refine ⟨i,mem_range.mpr (lt_min hij hil),?_,hu,?_,hg _ hq,hn⟩
  · rw [piece,ite_eq_left (And.intro hl hu)]
    unfold ordinary
    linarith only
  · rw [Nat.cast_sub hij.le]
    linarith only [hl,he,hf]

theorem peel {k j : ℕ} (ht : t ∈ (band N).powersetCard (k+1)) :
    ((k+1:ℕ):ℝ) * strong N j t ≤
      ∑ i ∈ range (min j L), ∑ q ∈ t, piece N i q * strong N (j-i) (t.erase q) := by
  rw [sum_comm,← (mem_powersetCard.mp ht).2,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq ↦ ?_
  have nn (i : ℕ) (_ : i ∈ range (min j L)) :=
    mul_nonneg (piece_nn N i q) (strong_nn N (j-i) (t.erase q))
  by_cases hf : Quartic70.excess N t < j*δ
  · obtain ⟨i,hi,hs,_,he,hx,hy⟩ := index (mem_powersetCard.mp ht).1 hq hf
    refine le_trans ?_ (single_le_sum nn hi)
    rw [strong,ite_eq_left hf,strong,ite_eq_left he]
    exact (carry hq hx hy).trans (mul_le_mul_of_nonneg_right hs
      (by unfold A93N15.slope second third; positivity))
  · rw [strong,ite_eq_right hf]
    exact sum_nonneg nn

theorem step (hn : threshold ≤ N) (k j : ℕ) :
    ((k+1:ℕ):ℝ) * mass N (k+1) j ≤ ∑ i ∈ range (min j L), μ * mass N k (j-i) := by
  have h := sum_le_sum (s:=(band N).powersetCard (k+1)) fun t ht ↦
    mul_le_mul_of_nonneg_right (peel (j:=j) ht) (by unfold wt; positivity : 0 ≤ wt t)
  simp only [mul_assoc,← mul_sum,sum_mul] at h
  rw [sum_comm (t:=range (min j L))] at h
  refine h.trans (sum_le_sum fun i _ ↦ ?_)
  have hm := R74Marked.mark (Article169.A93N15.prime hn) (fun q _ ↦ piece_nn N i q) k (strong N (j-i))
    (fun t _ ↦ strong_nn N (j-i) t)
  have hx := hm.trans (mul_le_mul_of_nonneg_right (exact_interval hn i)
    (show 0 ≤ mass N k (j-i) from sum_nonneg fun t _ ↦
      mul_nonneg (strong_nn _ _ _) (by unfold wt; positivity)))
  simpa only [sum_mul,mul_assoc,mass,wt] using hx

theorem cubic (hn : threshold ≤ N) (k j : ℕ) (hj : j ≤ 2*L) :
    mass N k j ≤ cutCount k j * μ^k / (k.factorial:ℝ) := by
  induction k generalizing j with
  | zero =>
    simp only [cutCount,Nat.cast_zero,zero_mul,sub_zero]
    have hx := R74Quartic.layer hn 0
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Nat.choose_zero_right,mul_one] at hx ⊢
    refine le_trans ?_ hx
    refine sum_le_sum fun t ht ↦ mul_le_of_le_one_left (by unfold wt; positivity) ?_
    have e : t = ∅ := card_eq_zero.mp (mem_powersetCard.mp ht).2
    rw [e]
    unfold strong A93N15.slope second third squares cubes
    split <;> simp [Quartic70.excess]
  | succ k ih =>
    have h := (step hn k j).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih (j-i) (by omega))
      (by norm_num : 0 ≤ μ))
    rw [← mul_sum,← sum_div,← sum_mul] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Article169.A93N15.truncated k j hj)
        (by positivity : 0 ≤ μ^k)) (Nat.cast_nonneg _)) (by norm_num : 0 ≤ μ))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (↑(k+1:ℕ):ℝ) by positivity)
    refine h'.trans_eq ?_
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have hpos : (0:ℝ) < (↑(k+1:ℕ):ℝ) := by positivity
    field_simp

#print axioms cubic
#print axioms exact_interval

theorem linear (hn : threshold ≤ N) (k j : ℕ) (hj : j ≤ 2*L) :
    A93N15.volume N k j ≤ cutCount k j * μ^k / (k.factorial:ℝ) := by
  refine le_trans ?_ (cubic hn k j hj)
  refine sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (by unfold wt; positivity)
  unfold A93N15.fit strong A93N15.slope
  split
  · exact le_trans (le_add_of_nonneg_right (by unfold second; positivity))
      (le_add_of_nonneg_right (by unfold third; positivity))
  · exact le_rfl
/-- Both the original linear volume and the cubic volume have the
improved three-coordinate bound at the full short cutoff. -/
theorem triple (hn : threshold ≤ N) :
    A93N15.volume N 3 J ≤ 0.000433318779328247 ∧
    mass N 3 J ≤ 0.000433318779328247 := by
  have h : cutCount 3 J * μ^3 / ((3:ℕ).factorial:ℝ) ≤ 0.000433318779328247 := by
    norm_num [cutCount,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  exact ⟨(linear hn 3 J (by norm_num)).trans h,(cubic hn 3 J (by norm_num)).trans h⟩

#print axioms triple

private theorem cum_bound {g : ℕ → ℝ} {k : ℕ}
    (h : ∀ i : ℕ, i ≤ 2*L →
      g i ≤ (((i+k).choose k:ℝ) - 4*((i-L).choose k:ℝ)) * μ^4 / (4:ℕ).factorial)
    (j : ℕ) (hj : j ≤ 2*L) :
    cum g j ≤ (((j+(k+1)).choose (k+1):ℝ) - 4*((j-L).choose (k+1):ℝ)) *
      μ^4 / (4:ℕ).factorial := by
  refine (sum_le_sum (s:=range (j+1)) fun i hi ↦
    h i (le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hj)).trans ?_
  rw [← sum_div,← sum_mul,sum_sub_distrib,← mul_sum,← Nat.cast_sum,
    Nat.sum_range_add_choose,Nat.add_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (Nat.cast_nonneg _)
  linarith only [Article169.A93N15.missing k j]

def diagonal (N j : ℕ) (t : Finset ℕ) :=
  A93N15.fit N j t * squares N t

def squareFee (i : ℕ) : ℝ := ((i+1:ℕ)*δ)^2

/-- Mark the square term only. Its remaining three coordinates must fit
the residual simplex of size j-i, with the first-order tilt still present. -/
theorem triple_peel {j : ℕ} (ht : t ∈ (band N).powersetCard 4) :
    diagonal N j t ≤ ∑ i ∈ range (min j L), squareFee i *
      ∑ q ∈ t, piece N i q * A93N15.fit N (j-i) (t.erase q) := by
  simp only [diagonal,squares,mul_sum]
  rw [sum_comm (s := range (min j L))]
  refine sum_le_sum fun q hq ↦ ?_
  have nn (i : ℕ) (_ : i ∈ range (min j L)) :=
    mul_nonneg (show 0 ≤ squareFee i from sq_nonneg _)
      (mul_nonneg (piece_nn N i q)
        (Article169.A93N15.fit_nn N (j-i) (t.erase q)))
  by_cases hf : Quartic70.excess N t < j*δ
  · obtain ⟨i,hi,hs,hu,he,hx,hy⟩ := index (mem_powersetCard.mp ht).1 hq hf
    have eq : Quartic70.excess N t =
        Quartic70.excess N (t.erase q) + (size N q - ordinary) :=
      (sum_erase_add _ _ hq).symm
    refine le_trans ?_ (single_le_sum nn hi)
    rw [A93N15.fit,ite_eq_left hf,A93N15.fit,ite_eq_left he,eq,
      max_eq_right (add_nonneg hy hx),max_eq_right hy,mul_comm _ ((size N q - ordinary)^2)]
    refine mul_le_mul (pow_le_pow_left₀ hx hu.le 2) ?_ (by positivity) (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity))
    linarith only [mul_nonneg hx hy]
  · rw [A93N15.fit,ite_eq_right hf,zero_mul]
    exact sum_nonneg nn

theorem triple_price (hn : threshold ≤ N) (j : ℕ) :
    (∑ t ∈ (band N).powersetCard 4, diagonal N j t * wt t) ≤
      ∑ i ∈ range (min j L), squareFee i * (μ * A93N15.volume N 3 (j-i)) := by
  have h := sum_le_sum (s:=(band N).powersetCard 4) fun t ht ↦
    mul_le_mul_of_nonneg_right (triple_peel (j:=j) ht) (by unfold wt; positivity : 0 ≤ wt t)
  simp only [sum_mul,mul_assoc] at h
  rw [sum_comm (t:=range (min j L))] at h
  refine h.trans (sum_le_sum fun i _ ↦ ?_)
  have hm := R74Marked.mark (Article169.A93N15.prime hn)
    (fun q _ ↦ piece_nn N i q) 3 (A93N15.fit N (j-i))
    (fun t _ ↦ Article169.A93N15.fit_nn N (j-i) t)
  have hx := hm.trans (mul_le_mul_of_nonneg_right (exact_interval hn i)
    (show 0 ≤ A93N15.volume N 3 (j-i) from sum_nonneg fun t _ ↦
      mul_nonneg (Article169.A93N15.fit_nn _ _ _) (by unfold wt; positivity)))
  simp only [sum_mul,mul_assoc] at hx
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

#print axioms triple_price

private def tri (j i : ℕ) : ℝ := ((j-i+3).choose 3:ℝ)

private theorem sums (j : ℕ) :
    (∑ i ∈ range (j+1), tri j i) = ((j+4).choose 4:ℝ) ∧
    (∑ i ∈ range (j+1), i * tri j i) = ((j+4).choose 5:ℝ) ∧
    (∑ i ∈ range (j+1), (i:ℝ) * (i-1:ℝ) * tri j i) = 2*((j+4).choose 6:ℝ) := by
  induction j with
  | zero => norm_num [tri, Nat.choose]
  | succ j ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have hs (i : ℕ) : tri (j+1) (i+1) = tri j i := by simp [tri]
    have hz : tri (j+1) 0 = ((j+4).choose 3:ℝ) := by simp [tri]
    have e1 (i : ℕ) : ((i:ℝ)+1) * tri j i = i * tri j i + tri j i := by ring
    have e2 (i : ℕ) : ((i:ℝ)+1) * (i+1-1:ℝ) * tri j i =
        (i:ℝ) * (i-1:ℝ) * tri j i + 2 * (i * tri j i) := by ring
    rw [show j.succ+4 = (j+4).succ by omega,Nat.choose_succ_succ (j+4) 3,
      Nat.choose_succ_succ (j+4) 4,Nat.choose_succ_succ (j+4) 5]
    refine ⟨?_,?_,?_⟩ <;> rw [sum_range_succ'] <;>
      simp only [hs,hz,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero,e1,e2,
        sum_add_distrib,← mul_sum] <;> linarith only [h0,h1,h2]

private theorem sum_squares (j : ℕ) :
    (∑ i ∈ range (j+1), squareFee i * tri j i) =
      δ^2 * (2*((j+4).choose 6:ℝ) + 3*((j+4).choose 5:ℝ) + ((j+4).choose 4:ℝ)) := by
  obtain ⟨h0,h1,h2⟩ := sums j
  rw [← h2,← h1,← h0,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold squareFee
  push_cast
  ring

private theorem shift_squares (j l : ℕ) :
    (∑ i ∈ range (j+1), squareFee (l+i) * tri j i) =
      δ^2 * (2*((j+4).choose 6:ℝ) + (2*l+3:ℝ)*((j+4).choose 5:ℝ) +
        (l+1:ℝ)^2*((j+4).choose 4:ℝ)) := by
  obtain ⟨h0,h1,h2⟩ := sums j
  rw [← h2,← h1,← h0,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold squareFee
  push_cast
  ring

private theorem clipped_squares (j l : ℕ) (hl : l ≤ j) :
    (∑ i ∈ range l, squareFee i * tri j i) =
      δ^2 * (2*((j+4).choose 6:ℝ) + 3*((j+4).choose 5:ℝ) + ((j+4).choose 4:ℝ)) -
      δ^2 * (2*((j-l+4).choose 6:ℝ) + (2*l+3:ℝ)*((j-l+4).choose 5:ℝ) +
        (l+1:ℝ)^2*((j-l+4).choose 4:ℝ)) := by
  have h := sum_range_add (fun i ↦ squareFee i * tri j i) l (j-l+1)
  rw [show l+(j-l+1) = j+1 by omega,sum_squares] at h
  rw [eq_sub_iff_add_eq,h,← shift_squares]
  have e (i : ℕ) : tri j (l+i) = tri (j-l) i := by unfold tri; rw [Nat.sub_sub]
  simp only [e]

theorem diagonal_bound (hn : threshold ≤ N) :
    (∑ t ∈ (band N).powersetCard 4, diagonal N J t * wt t) ≤
      0.000000000873331713075 := by
  have h := triple_price hn J
  rw [min_eq_right (by norm_num : L ≤ J)] at h
  have e (i : ℕ) : squareFee i * (μ * A93N15.volume N 3 (J-i)) ≤
      squareFee i * tri J i * (μ^4 / 6) := by
    have hc := linear hn 3 (J-i) (by omega)
    have ht : cutCount 3 (J-i) ≤ tri J i :=
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hh := hc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ μ))
      (show 0 ≤ squareFee i from sq_nonneg _)).trans_eq ?_
    norm_num only [Nat.factorial,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one]
    ring
  have hs := h.trans (sum_le_sum fun i _ ↦ e i)
  rw [← sum_mul] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_right (clipped_squares J L (by norm_num)).le
    (by norm_num : 0 ≤ μ^4/6)).trans ?_)
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

#print axioms diagonal_bound

/-- These are all the possible remainders in A93N12, before any sieve test. -/
def central (N : ℕ) :=
  (A88N05.region (E90N02.S N) (A88N05.abovePrimes N (371/1149)) N).image (C86N05.rem N)

/-- The entire support of the short bill, including noncrowded rows. -/
def residual (N : ℕ) :=
  (V20.survivors N).filter fun p ↦ ∃ t ∈ short N, modulus t ∣ N-p

theorem disjoint_central (hn : threshold ≤ N) :
    Disjoint (residual N) (central N) := by
  refine disjoint_left.mpr ?_
  intro p hp hc
  obtain ⟨_,t,ht,hd⟩ := mem_filter.mp hp
  obtain ⟨⟨m,u⟩,hm,rfl⟩ := mem_image.mp hc
  obtain ⟨hmu,hsize⟩ := mem_filter.mp hm
  obtain ⟨hm,hu⟩ := mem_product.mp hmu
  obtain ⟨r,s,hr,hs,_,_,_,_,_,he⟩ := E90N02.mem_S.mp hm
  change r*s = m at he
  change m*u ≤ N at hsize
  change modulus t ∣ N-(N-m*u) at hd
  rw [Nat.sub_sub_self hsize,← he] at hd
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
  have hpr (q : ℕ) (hq : q ∈ t) := Article169.A93N15.prime hn q (hsub hq)
  have hdv := (Q10.forall_dvd_iff_prod_dvd _ _ hpr).mpr hd
  have hx : t ⊆ ({r,s,u} : Finset ℕ) := by
    intro q hq
    have hq' := hpr q hq
    have hf := hdv q hq
    rw [hq'.dvd_mul,hq'.dvd_mul,Nat.prime_dvd_prime_iff_eq hq' (mem_filter.mp hr).2,
      Nat.prime_dvd_prime_iff_eq hq' (mem_filter.mp hs).2,
      Nat.prime_dvd_prime_iff_eq hq' (mem_filter.mp hu).2.1] at hf
    simpa only [mem_insert,mem_singleton,or_assoc] using hf
  have hk := card_le_card hx
  have h3 : ({r,s,u} : Finset ℕ).card ≤ 3 := by
    have h1 := card_insert_le r ({s,u} : Finset ℕ)
    have h2 := card_insert_le s ({u} : Finset ℕ)
    rw [card_singleton] at h2
    omega
  omega

theorem core_sub (hn : threshold ≤ N) :
    A90N18.core N A90N18.Y ⊆ central N := by
  intro p hp
  obtain ⟨h,hpr⟩ := mem_filter.mp (A92N05.core_sub hn hp)
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  have hr := hx
  refine mem_image.mpr ⟨x,?_,e⟩
  obtain ⟨hprod,hle⟩ := mem_filter.mp hr
  obtain ⟨hm,hu⟩ := mem_product.mp hprod
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_filter.mp hm).1).1,hu⟩,hle⟩

#print axioms disjoint_central
#print axioms core_sub

theorem bill_support (N : ℕ) :
    bill N = ∑ p ∈ residual N, (((short N).filter fun t ↦ modulus t ∣ N-p).card:ℝ) := by
  simp only [bill,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s:=short N)]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro p hp hn
  rw [sum_boole]
  have h : (short N).filter (fun t ↦ modulus t ∣ N-p) = ∅ := by
    exact eq_empty_of_forall_notMem fun t ht ↦ hn (mem_filter.mpr ⟨hp,t,mem_filter.mp ht⟩)
  rw [h,card_empty,Nat.cast_zero]

theorem disjoint_core (hn : threshold ≤ N) :
    Disjoint (residual N) (A90N18.core N A90N18.Y) :=
  Disjoint.mono_right (core_sub hn) (disjoint_central hn)

#print axioms bill_support
#print axioms disjoint_core

local notation "b₀" => (1.70512633584327:ℝ)
local notation "b₁" => (6.57183042968849:ℝ)
local notation "b₂" => (55.234083907711:ℝ)
local notation "b₃" => (102.7658314099591:ℝ)

/-- Sum u(u-h₀)² ≥ 0 over the individual coordinate excesses. -/
private theorem tangent (ht : t ⊆ band N) :
    2*h₀*squares N t - h₀^2 * Quartic70.excess N t ≤ cubes N t := by
  unfold squares Quartic70.excess cubes
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hx := sub_nonneg.mpr (BM19.band_size (ht hp)).1
  linarith only [mul_nonneg hx (sq_nonneg (size N p - ordinary - h₀))]

private def model (x : ℝ) :=
  b₀ * ((1 + a₀*x) + c₀*x^2 + d₀*(x^3 - 2*h₀^2*x))

private theorem compensate (ht : t ⊆ band N) (hx : 0 ≤ Quartic70.excess N t)
    (hu : Quartic70.excess N t ≤ T₀) :
    model (Quartic70.excess N t) ≤
      b₀ * (A93N15.slope N t + c₀ * second N t + d₀ * third N t) +
      b₃ * (A93N15.slope N t * squares N t) := by
  have h2 : Quartic70.excess N t ^ 2 - squares N t ≤ second N t := le_max_right _ _
  have h3 : Quartic70.excess N t ^ 3 - 3 * Quartic70.excess N t * squares N t +
      2 * cubes N t ≤ third N t := le_max_right _ _
  have hq : 0 ≤ squares N t := sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold model
  rw [A93N15.slope,max_eq_right hx]
  linarith only [tangent ht,h2,h3,hq,mul_le_mul_of_nonneg_right hu hq]

private theorem envelope (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ T₀) :
    cBuchstab * z₄ ≤
      (model (T₀-y) + (b₁*y+b₂*y^2)*(1+a₀*(T₀-y)) - 1/10^25) *
        (0.499899-(4*ordinary+(T₀-y))) := by
  unfold model ordinary
  linarith only [A90N06.c_upper,hy,sq_nonneg y,
    mul_le_mul_of_nonneg_left hu (sq_nonneg y),
    mul_le_mul_of_nonneg_left hu (pow_nonneg hy 3)]

def tariff (N : ℕ) (t : Finset ℕ) :=
  b₀ * strong N J t + b₁ * δ * cum (F N t) J +
    b₂ * (2*δ^2) * cum (cum (F N t)) J + b₃ * diagonal N J t

theorem short_factor (hn : threshold ≤ N) (ht : t ∈ short N) :
    Kernel53.factor true N z₄ (BE07.radius N t) ≤ tariff N t := by
  obtain ⟨hw,hlim⟩ := mem_filter.mp ht
  have hc := (mem_powersetCard.mp hw).2
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have he : 4 * ordinary + Quartic70.excess N t = ∑ q ∈ t, size N q := by
    rw [Quartic70.excess,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat,
      add_sub_cancel]
  let s := (0.499899 - (4 * ordinary + Quartic70.excess N t)) / z₄
  have hs : log (Kernel53.level N z₄ (BE07.radius N t)) / log (Core53.z N z₄) = s := by
    rw [Quartic70.level_eq hn hw,Core53.z,log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 1.625 ≤ s := by unfold s; rw [le_div_iff₀ (by norm_num : 0 < z₄)]; linarith only [he,hlim]
  have hp' : 0 < s := by linarith only [hp]
  have hu : s ≤ 3 := by
    have hl := (Quartic70.size_sum hw).1
    unfold s ordinary
    rw [div_le_iff₀ (by norm_num : 0 < z₄)]
    linarith only [hl]
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hp' hu]
  have hl := (Quartic70.size_sum hw).1

  have hu' : Quartic70.excess N t < 0.0218712 := by
    unfold ordinary at he
    linarith only [he,hlim]
  let y := 0.0218712 - Quartic70.excess N t
  have hy : 0 ≤ y := sub_nonneg.mpr hu'.le
  have ey : 0.0218712 - y = Quartic70.excess N t := sub_sub_cancel _ _
  have hb : cBuchstab / s ≤ model (Quartic70.excess N t) +
      (b₁*y+b₂*y^2) * A93N15.slope N t - 1/10^25 := by
    rw [div_le_iff₀ hp']
    unfold s A93N15.slope
    rw [max_eq_right hl,← mul_div_assoc,le_div_iff₀ (by norm_num : 0 < z₄)]
    have hx := envelope y hy (sub_le_self _ hl)
    rw [ey] at hx
    exact hx
  have hj : Quartic70.excess N t < (J:ℝ)*δ := by norm_num; linarith only [hu']
  have eg : gap N t J = y := by
    unfold gap y
    rw [max_eq_right (sub_nonneg.mpr hj.le)]
    norm_num
  have ef : F N t J = A93N15.slope N t := by unfold A93N15.F A93N15.fit; rw [ite_eq_left hj]; rfl
  obtain ⟨h1,h2⟩ := moments hl J
  rw [eg] at h1 h2
  have hc := compensate (mem_powersetCard.mp hw).1 hl hu'.le
  have ed : diagonal N J t = A93N15.slope N t * squares N t :=
    congrArg (fun r ↦ r * squares N t) ef
  rw [tariff,strong,ite_eq_left hj,ed]
  linarith only [hb,hc,h1,h2,QuarticEnvelope74.residual]

#print axioms short_factor

theorem short_mass (hn : threshold ≤ N) :
    (∑ t ∈ short N, tariff N t * wt t) ≤ 0.0000120590879699887 := by
  have hnn (t : Finset ℕ) : 0 ≤ tariff N t := by
    have h1 (i : ℕ) : 0 ≤ F N t i := Article169.A93N15.fit_nn _ _ _
    have h2 (i : ℕ) : 0 ≤ cum (F N t) i := sum_nonneg fun _ _ ↦ h1 _
    have h3 : 0 ≤ cum (cum (F N t)) J := sum_nonneg fun _ _ ↦ h2 _
    have hx := strong_nn N J t
    have hy := h2 J
    have hd : 0 ≤ diagonal N J t := mul_nonneg (h1 J) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    unfold tariff
    positivity
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun t ↦
    (∑ q ∈ t, size N q) ≤ 0.37) (Quartic70.window N))
    (f:=fun t ↦ tariff N t * wt t)
    (fun t _ _ ↦ mul_nonneg (hnn t) (by unfold wt; positivity))).trans ?_
  change (∑ t ∈ (band N).powersetCard 4, tariff N t * wt t) ≤ _
  simp only [tariff,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  rw [Article169.A93N15.cum_mass N (F N),Article169.A93N15.cum_mass N (fun t ↦ cum (F N t))]
  simp_rw [Article169.A93N15.cum_mass N (F N)]
  have h0 := linear hn 4
  simp only [cutCount,Nat.cast_ofNat] at h0
  have h1 := cum_bound h0
  have h2 := cum_bound h1
  have hj : J ≤ 2*L := by norm_num
  have hu := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (cubic hn 4 J hj) (by norm_num : 0 ≤ b₀))
    (mul_le_mul_of_nonneg_left (h1 J hj) (by norm_num : 0 ≤ b₁ * δ)))
    (mul_le_mul_of_nonneg_left (h2 J hj) (by norm_num : 0 ≤ b₂ * (2*δ^2))))
    (mul_le_mul_of_nonneg_left (diagonal_bound hn) (by norm_num : 0 ≤ b₃))
  simp only [mul_assoc] at hu
  refine hu.trans ?_
  norm_num [cutCount,Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

#print axioms short_mass
theorem short_price (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ short N, Ideal53.price true N (modulus t) z₄ (BE07.radius N t) (T09.X N)) ≤
      0.00016948121059553 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z₄).le
  have ha := short_mass hn
  have hu := mul_le_mul ha
    (Quartic70.scale hn he) hx (by norm_num)
  refine le_trans ?_ (hu.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (short_factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold Ideal53.price
    unfold wt at h ⊢
    convert h using 1
    ring
  · linarith only [P13.hpos (above hn)]

theorem short_bound (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ 0.00016948121662853 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hc : z₄ ≤ ordinary := by norm_num [ordinary]
  have h := A85N12.localized a (s := short N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn (mem_filter.mp ht).1)
    (fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2)
    (fun _ ht ↦ Quartic70.support hn (mem_filter.mp ht).1) true
  refine le_trans ?_ ((add_le_add (short_price hn he) h).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
      ((Test53.tests hn he (by norm_num : (0:ℝ) < z₄) _ (BE07.radius N t)).2.trans ?_)
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  · have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
    unfold A85N12.fee
    linarith only [ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,P13.hpos (above hn)]

#print axioms short_price
#print axioms short_bound

open A90N18 (Y)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
open Best93 (anchor reserve credit credit_nn)

/-- Delete the whole central image before counting short rows, without
losing any multiplicity from short moduli on the other remainders. -/
theorem outside_eq (hn : threshold ≤ N) :
    bill N = ∑ p ∈ V20.survivors N \ central N,
      (((short N).filter fun t ↦ modulus t ∣ N-p).card:ℝ) := by
  rw [bill_support]
  refine sum_subset ?_ ?_
  · intro p hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,fun hc ↦
      disjoint_left.mp (disjoint_central hn) hp hc⟩
  · intro p hp hnot
    have e : (short N).filter (fun t ↦ modulus t ∣ N-p) = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht ↦ hnot ?_
      exact mem_filter.mpr ⟨(mem_sdiff.mp hp).1,t,mem_filter.mp ht⟩
    rw [e,card_empty,Nat.cast_zero]

/-- The two disjoint contributions in units of the final signed count. -/
theorem joint_bound (hn : threshold ≤ N) (he : Even N) :
    ((A90N18.core N Y).card:ℝ) + A92N05.credit N (E90N02.S N) +
      (∑ p ∈ V20.survivors N \ central N,
        (((short N).filter fun t ↦ modulus t ∣ N-p).card:ℝ)) / 6 ≤
      0.017711199357412906741118 * H N := by
  rw [← outside_eq hn]
  have hc := A93N12.core_credit hn he
  unfold A92N05.coeff at hc
  linarith only [hc,short_bound hn he,P13.hpos (above hn)]

#print axioms outside_eq
#print axioms joint_bound

/-- Keep the R93 ledger and all its credits unchanged. -/
theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76655300042322597197 * H N + reserve N) + 2 * H N / 10^107 < score N := by
  unfold score reserve Best92.reserve
  have h := anchor hn he
  unfold scored at h
  have hc := joint_bound hn he
  rw [← outside_eq hn] at hc
  linarith only [h,Union92.combined hn,B90N08.cross_lower hn he,
    A93N20.wing_signed hn he,hc,A93N20.tail_bound hn he,Quartic93.fourth hn he,P13.hpos (above hn)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76655300042322597197 * H N + reserve N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76655300042322597197 * H N + credit N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold credit
  linarith only [h,clean hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76655300042322597197 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,credit_nn hn he]

#print axioms lower
#print axioms signed
#print axioms chen

/-- The quartic saving is divided by six in the signed count. -/
theorem reduction (hn : threshold ≤ N) (he : Even N) :
    bill N + 6 * (0.000000294437705745 * H N) ≤ 0.000171247842863 * H N := by
  linarith only [short_bound hn he]

open B90N09 (box)
open Overlap93 (rest)
open A90N09.Coupled (pairWave)

/-- The original overlap test gains twice the improvement in the signed count. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Overlap93.limit N + 0.00000058887541149 * H N -
        A90N09.Joint.mass N * (box N).card) / 2 < (D b170 N:ℝ) := by
  unfold Overlap93.limit
  linarith only [Overlap93.bound hn he,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + rest N + 0.00000235550164596 * H N <
      pairWave N 4 + 8 * Close86.gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth Close86.gap
  linarith only [hr,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,Overlap93.combine hn he,
    P13.hpos (above hn)]

/-- Both improved tests must fail at the same even integer. -/
theorem necessary (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Overlap93.limit N + 0.00000058887541149 * H N < A90N09.Joint.mass N * (box N).card ∧
    Close93.fourth N + rest N + 0.00000235550164596 * H N < pairWave N 4 := by
  have hg : Close86.gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨by linarith only [margin hn he,hd],by linarith only [wave hn he,hg]⟩

#print axioms reduction
#print axioms margin
#print axioms wave
#print axioms necessary
end Article169.A94N15
