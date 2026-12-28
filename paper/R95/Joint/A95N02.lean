import Square94

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A95N02
open Finset Real
open Square94 (part)
open A90N09 (edge)
open A90N09.Coupled (band)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N m : ℕ}

/-- The side with the two factors above the angular cut. -/
def far (N : ℕ) := (part N 2).filter fun m =>
  ∀ p : ℕ, p ∈ m.primeFactorsList → (N:ℝ)^edge < (p:ℝ)
def near (N : ℕ) := part N 2 \ far N
def switched (N : ℕ) := (B90N03.minusRows N).filter fun x => x.1*x.2 ∈ part N 2
def other (N : ℕ) := B90N03.minusRows N \ switched N

theorem endpoints (hn : threshold ≤ N) (hm : m ∈ part N 2) :
    m < N ∧ ∃ a b r q : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      m.primeFactorsList = [a,b] ∧ a*b = m ∧ r ∈ Annulus94.support N ∧
      q ∈ Annulus94.support N ∧ a*b + r*q = N ∧ Distinct94.balanced (r*q) := by
  obtain ⟨hs,hk⟩ := mem_filter.mp hm
  obtain ⟨hc,hf⟩ := mem_filter.mp hs
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  obtain ⟨hu,hbal,ht⟩ := Distinct94.shape hn ha
  have hpos := (ht.resolve_left hp).1
  obtain ⟨a,b,h⟩ := List.length_eq_two.mp hk
  have hab : a*b = m := by
    simpa only [h,List.prod_cons,List.prod_nil,mul_one] using
      Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have hne : a ≠ b := by
    have hd := hf.nodup_primeFactorsList
    simpa [h] using hd
  have pa : a.Prime := Nat.prime_of_mem_primeFactorsList
    (show a ∈ m.primeFactorsList by simp [h])
  have pb : b.Prime := Nat.prime_of_mem_primeFactorsList
    (show b ∈ m.primeFactorsList by simp [h])
  obtain ⟨⟨r,q⟩,hx,hx'⟩ := mem_image.mp (mem_filter.mp ha).1
  have hz : (r,q) ∈ A88N05.region (Annulus94.support N) (Annulus94.support N) N := by
    rcases mem_union.mp hx with hw|hs
    · exact Composite94.wide_sub hn (Distinct94.W_sub N hw)
    · exact Composite94.shell_sub hn (Distinct94.T_sub N hs)
  obtain ⟨hs,hrq⟩ := mem_filter.mp hz
  obtain ⟨hr,hq⟩ := mem_product.mp hs
  change r*q ≤ N at hrq
  change N-r*q = m at hx'
  have eq : N-m = r*q := by omega
  exact ⟨hu,a,b,r,q,pa,pb,hne,h,hab,hr,hq,by omega,eq ▸ hbal⟩

/-- The complementary semiprime passes the reversed sieve with negative phase.
Every prime divisor of it is strictly above the small-prime cut. -/
theorem reverse_test (hn : threshold ≤ N) (hm : m ∈ part N 2) :
    ¬ (N-m).Prime ∧ ¬ B90N03.plus (N-m) ∧
    ∀ p ∈ A90N09.Joint.cutPrimes N, ¬p ∣ N-m := by
  obtain ⟨_,a,b,r,q,_,_,_,_,hab,hr,hq,he,_⟩ := endpoints hn hm
  have eq : N-m = r*q := by omega
  rw [eq]
  have pr := (mem_filter.mp hr).2.1
  have pq := (mem_filter.mp hq).2.1
  refine ⟨Nat.not_prime_mul pr.ne_one pq.ne_one,?_,?_⟩
  · unfold B90N03.plus
    rw [(Nat.perm_primeFactorsList_mul pr.ne_zero pq.ne_zero).length_eq,
      Nat.primeFactorsList_prime pr,Nat.primeFactorsList_prime pq]
    norm_num
  intro p hp hd
  have pp := (mem_filter.mp (mem_filter.mp hp).1).2
  have small := (mem_filter.mp hp).2.1
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have avoid (t : ℕ) (ht : t ∈ Annulus94.support N) : ¬p ∣ t := by
    intro hd'
    obtain ⟨_,pt,lt⟩ := mem_filter.mp ht
    have e := (Nat.prime_dvd_prime_iff_eq pp pt).mp hd'
    rw [← e] at lt
    have hl := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) lt
    rw [log_rpow (zero_lt_one.trans hN)] at hl
    linarith only [hl,(div_lt_iff₀ (log_pos hN)).mp small,log_pos hN]
  exact (pp.dvd_mul.mp hd).elim (avoid r hr) (avoid q hq)

theorem reverse_mem (hn : threshold ≤ N) {a b : ℕ} (ha : a ∈ band N)
    (hb : b ∈ band N) (hm : a*b ∈ part N 2) :
    (a,b) ∈ switched N := by
  obtain ⟨hp,hk,ht⟩ := reverse_test hn hm
  have hx : (a,b) ∈ B90N03.domain N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(endpoints hn hm).1.le⟩
  have ht' : B90N03.test N (a,b) = 1 := by
    simp only [B90N03.test,siftInd,rem]
    exact ite_eq_left ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,
    fun h => hp (mem_filter.mp h).2⟩,hk,ht'⟩,hm⟩

private theorem row_data {a b : ℕ} (h : (a,b) ∈ switched N) :
    a ∈ band N ∧ b ∈ band N ∧ a*b ∈ part N 2 := by
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  have hd := (mem_sdiff.mp (mem_filter.mp hm).1).1
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hd).1
  exact ⟨ha,hb,ht⟩

/-- Each surviving squarefree semiprime supplies two distinct ordered rows. -/
theorem switch_exact (hn : threshold ≤ N) :
    (switched N).card = 2 * (far N).card := by
  let f : ℕ × ℕ → ℕ × Bool := fun x => (x.1*x.2, decide (x.1 < x.2))
  have hi : Set.InjOn f (switched N : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    obtain ⟨ha,hb,_⟩ := row_data hx
    obtain ⟨hc,hd,_⟩ := row_data hy
    have h : a*b=c*d := congrArg Prod.fst he
    have hd' : decide (a<b) = decide (c<d) := congrArg Prod.snd he
    have hh : a<b ↔ c<d := by simpa using hd'
    rcases A92N01.same_product (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
      (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 h with e|e <;>
      apply Prod.ext <;> dsimp <;> omega
  have eq : (switched N).image f = far N ×ˢ (univ : Finset Bool) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨⟨a,b⟩,ha',rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hb,ht⟩ := row_data ha'
      refine mem_product.mpr ⟨mem_filter.mpr ⟨ht,?_⟩, mem_univ _⟩
      intro p hp
      change p ∈ (a*b).primeFactorsList at hp
      obtain ⟨_,pa,la⟩ := mem_filter.mp ha
      obtain ⟨_,pb,lb⟩ := mem_filter.mp hb
      have hu := (Nat.perm_primeFactorsList_mul pa.ne_zero pb.ne_zero).mem_iff.mp hp
      simp [Nat.primeFactorsList_prime pa, Nat.primeFactorsList_prime pb] at hu
      rcases hu with rfl|rfl
      · exact la
      · exact lb
    · rintro ⟨m,o⟩ h
      have hs : m ∈ far N := (mem_product.mp h).1
      obtain ⟨hm,high⟩ := mem_filter.mp hs
      obtain ⟨hu,a,b,r,q,pa,pb,hne,hl,hab,_⟩ := endpoints hn hm
      have ha : a ∈ band N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_mul_of_pos_right a pb.pos).trans (hab.trans_le hu.le))),pa,
        high a (by simp [hl])⟩
      have hb : b ∈ band N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_mul_of_pos_left b pa.pos).trans (hab.trans_le hu.le))),pb,
        high b (by simp [hl])⟩
      by_cases ho : decide (a < b) = o
      · exact mem_image.mpr ⟨(a,b),reverse_mem hn ha hb (hab.symm ▸ hm), Prod.ext hab ho⟩
      · have hba : b*a=m := (Nat.mul_comm ..).trans hab
        refine mem_image.mpr ⟨(b,a), reverse_mem hn hb ha (hba.symm ▸ hm),Prod.ext hba ?_⟩
        change decide (b<a)=o
        cases o <;> simp at ho ⊢ <;> omega
  rw [← card_image_of_injOn hi,eq,card_product,show (univ : Finset Bool).card = 2 by decide,
    Nat.mul_comm]

/-- Exact accounting in the dual sieve, including the unswitched rows. -/
theorem account (hn : threshold ≤ N) : B90N09.mass N =
    (other N).card + 2 * ((far N).card:ℝ) + B90N03.falsePlus N + B90N09.primeMass N := by
  have e : (other N).card + 2 * (far N).card = (B90N03.minusRows N).card := by
    rw [← switch_exact hn]
    exact card_sdiff_add_card_eq_card
      (show switched N ⊆ B90N03.minusRows N from filter_subset _ _)
  have h := congrArg (Nat.cast (R:=ℝ)) e
  push_cast at h
  rw [h,← B90N03.negative_count]
  exact B90N03.rough_eq N

def leftOver (N : ℕ) : ℝ :=
  ((other N).card + B90N03.falsePlus N + B90N03.unused N)/2 + (A93N10.hits N).card + Best94.gain N

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + ((far N).card:ℝ) + leftOver N -
      2.0868626290693299159465203576608 * H N < (D b170 N:ℝ) := by
  have hc : 0.76656321887403938175 * H N + Best94.gain N < (D12 N:ℝ) := by
    linarith only [Best94.signed hn he,A94N09.credit_floor hn,
      (A94N09.diagonal_gain hn he).1,A94N09.scale_ge hn,P13.hpos (above hn)]
  rw [P01.split b170,Nat.cast_add] at hc
  unfold leftOver
  linarith only [hc,account hn,A93N08.mass_bound hn he,A93N10.bad_exact hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

def remaining (N : ℕ) : ℝ :=
  ((near N).card:ℝ) + ∑ k ∈ Icc 3 6, ((part N k).card:ℝ)

theorem split (hn : threshold ≤ N) :
    ((Square94.rest N).card:ℝ) = ((far N).card:ℝ) + remaining N := by
  have h : (near N).card + (far N).card = (part N 2).card :=
    card_sdiff_add_card_eq_card (show far N ⊆ part N 2 from filter_subset _ _)
  have e := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at e
  rw [Square94.pieces hn,show Icc 2 6 = insert 2 (Icc 3 6 : Finset ℕ) by decide,
    sum_insert (by decide : 2 ∉ (Icc 3 6 : Finset ℕ)),← e,remaining]
  ring

/-- The two bounds have opposite coefficients of the high semiprimes. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (4.8599110444653089702032796423392 * H N + Composite94.credit N / 2 +
        leftOver N - remaining N)/2 < (D b170 N:ℝ) := by
  have h := Square94.margin hn he
  rw [split hn,Square94.limit] at h
  linarith only [h,far_margin hn he]

theorem leftOver_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ leftOver N := by
  unfold leftOver
  have hf := B90N03.falsePlus_nn N
  have hu := B90N03.unused_nn hn
  have hg := Best94.gain_nn hn he
  positivity

/-- Absolute cap for the part of rank two on which switching is available. -/
theorem far_bound (hn : threshold ≤ N) (he : Even N) :
    ((far N).card:ℝ) + ((other N).card + B90N03.falsePlus N + B90N03.unused N)/2 <
      2.853422408685369297696520357660795 * H N := by
  have hp : 0 ≤ B90N09.primeMass N := by
    change 0 ≤ B90N03.primeMass N
    exact sum_nonneg fun x _ => B90N03.test_nn N x
  linarith only [account hn,A93N08.mass_bound hn he,hp]

/-- A smaller prime on the unswitched side lies in the closed middle interval. -/
theorem near_shape (hn : threshold ≤ N) (hm : m ∈ near N) :
    ∃ a b r q : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧
      (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ) ∧ (a:ℝ) ≤ (N:ℝ)^edge ∧
      a*b = m ∧ r ∈ Annulus94.support N ∧ q ∈ Annulus94.support N ∧
      a*b + r*q = N ∧ Distinct94.balanced (r*q) := by
  obtain ⟨ht,he⟩ := mem_sdiff.mp hm
  obtain ⟨_,a,b,r,q,pa,pb,hne,hl,hab,hr,hq,eq,hbal⟩ := endpoints hn ht
  obtain ⟨ha,hp⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1
  have low := ((Distinct94.shape hn ha).2.2.resolve_left hp).2.2
  have upper : (↑(min a b):ℝ) ≤ (N:ℝ)^edge := by
    by_contra! hx
    apply he
    refine mem_filter.mpr ⟨ht,?_⟩
    intro p hp'
    simp [hl] at hp'
    apply hx.trans_le
    exact_mod_cast (show min a b ≤ p by
      rcases hp' with rfl|rfl
      · exact min_le_left _ _
      · exact min_le_right _ _)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le] at upper
    exact ⟨a,b,r,q,pa,pb,h,low a (by simp [hl]),upper,hab,hr,hq,eq,hbal⟩
  · rw [min_eq_right h.le] at upper
    rw [Nat.mul_comm a b] at hab eq
    exact ⟨b,a,r,q,pb,pa,h,low b (by simp [hl]),upper,hab,hr,hq,eq,hbal⟩

/-- Necessary inequalities for any failure of the original target. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    (((far N).card:ℝ) + leftOver N < 2.0868626290693299159465203576608 * H N ∧
      4.8599110444653089702032796423392 * H N + Composite94.credit N / 2 + leftOver N <
        remaining N) := by
  by_cases h : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)
  · exact Or.inl h
  right
  constructor
  · linarith only [h,far_margin hn he]
  · linarith only [h,margin hn he]

#print axioms endpoints
#print axioms reverse_test
#print axioms switch_exact
#print axioms account
#print axioms far_bound
#print axioms far_margin
#print axioms leftOver_nonneg
#print axioms near_shape
#print axioms margin
#print axioms obstruction
end Article169.A95N02
