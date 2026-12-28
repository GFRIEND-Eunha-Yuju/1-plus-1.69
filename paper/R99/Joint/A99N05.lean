import A98N14
import A97N05

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A99N05
open Finset Real Sift Charge55 Angle Tables Pricing
open Square94 (part)
open B95N20 (outside triples excess)
variable {N q : ℕ}

def rank (N : ℕ) := (live N).filter fun q => (N-q).primeFactorsList.length = 3
def central (N : ℕ) := (rank N).filter fun q => N-q ∈ triples N

lemma prime_left (h : q ∈ rank N) :
    q.Prime ∧ q < N ∧ Squarefree (N-q) := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨hp,hl,_,_,hs⟩ := Exceptions.conditions hc hr
  exact ⟨hp,hl,hs⟩

lemma no_rebate (h : q ∈ rank N) : J07a.rebate N (N-q) = 0 := by
  obtain ⟨_,hl,hs⟩ := prime_left h
  have e := (A95N05.factor_card (Nat.sub_pos_of_lt hl) hs).trans (mem_filter.mp h).2
  norm_num [J07a.rebate,e]

lemma switched (hn : threshold ≤ N) (hq : q ∈ central N) : N-q ∈ outside N := by
  obtain ⟨hr,ht⟩ := mem_filter.mp hq
  obtain ⟨hp,hl,_⟩ := prime_left hr
  refine mem_sdiff.mpr ⟨ht,?_⟩
  intro hm
  have ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  have hb := (Distinct94.shape hn ha).2.1
  rw [Nat.sub_sub_self hl.le] at hb
  obtain ⟨r,s,pr,ps,_,eq,_⟩ := hb
  have hd : r ∣ q := by rw [eq]; exact dvd_mul_right _ _
  have e := (Nat.prime_dvd_prime_iff_eq pr hp).mp hd
  have hlt : r < r*s := by simpa using Nat.mul_lt_mul_of_pos_left ps.one_lt pr.pos
  omega

theorem joint (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + (central N).card + excess N (triples N) + A96N10.extra N <
      5.469455512045672216471619377130963931672572 * H N := by
  have hi : (central N).card ≤ (outside N).card := by
    refine card_le_card_of_injOn (fun q => N-q) (fun _ h => switched hn h) ?_
    intro x hx y hy h
    have a := (prime_left (mem_filter.mp hx).1).2.1
    have b := (prime_left (mem_filter.mp hy).1).2.1
    change N-x = N-y at h
    omega
  have hi' : ((central N).card:ℝ) ≤ (outside N).card := by exact_mod_cast hi
  have h := A97N05.three hn he
  rw [A97N05.gain3,add_max,max_lt_iff] at h
  have h1 := h.1
  unfold B95N20.credit at h1
  have e : excess N (outside N) + excess N (part N 3) = excess N (triples N) :=
    sum_sdiff (B95N20.inside hn)
  linarith only [h1,hi',e,B95N20.refund_lower hn,A97N05.guaranteed hn he]

def debit (N q : ℕ) := pay (charge N) (N-q)
def spare (N q : ℕ) := max (debit N q - V17.positive N (N-q)) 0

lemma net (N q : ℕ) : U20.residual N (N-q) - spare N q =
    V17.positive N (N-q) - debit N q := by
  have h := V17.residual_add_min N (N-q)
  unfold spare debit
  rcases le_total (V17.positive N (N-q)) (pay (charge N) (N-q)) with a|a
  · rw [min_eq_left a] at h
    rw [max_eq_left (sub_nonneg.mpr a)]
    linarith only [h]
  · rw [min_eq_right a] at h
    rw [max_eq_right (sub_nonpos.mpr a)]
    linarith only [h]

def tailCost (N : ℕ) :=
  ∑ i ∈ (Ico 3 8).erase 3, reduced N (charge N) i
def otherSaving (N : ℕ) := ∑ q ∈ live N \ rank N, spare N q

theorem split (N : ℕ) :
    Rows93.ranks N - V17.saving N =
      tailCost N - otherSaving N +
        ∑ q ∈ rank N, (V17.positive N (N-q) - debit N q) := by
  have hs : otherSaving N + ∑ q ∈ rank N, spare N q = V17.saving N :=
    sum_sdiff (show rank N ⊆ live N from filter_subset _ _)
  have hr : Rows93.ranks N = (∑ q ∈ rank N, U20.residual N (N-q)) + tailCost N :=
    (add_sum_erase (Ico 3 8) (reduced N (charge N)) (by decide : 3 ∈ Ico (3:ℕ) 8)).symm
  simp_rw [← net]
  rw [sum_sub_distrib,hr,← hs]
  ring

theorem J07a_untouched (N : ℕ) :
    J07a.credit N = ∑ q ∈ pool N \ rank N, J07a.rebate N (N-q) := by
  symm
  apply sum_subset sdiff_subset
  intro q h hq
  exact no_rebate (by by_contra hh; exact hq (mem_sdiff.mpr ⟨h,hh⟩))

/-- Replace the central positive weight by its tail above a chosen price.
The full prime-factor tariff remains on the row. -/
def clipped (N : ℕ) (t : ℝ) := ∑ q ∈ rank N,
  ((if q ∈ central N then max (V17.positive N (N-q) - t) 0
    else V17.positive N (N-q)) - debit N q)

theorem clip_bound (N : ℕ) (t : ℝ) :
    Rows93.ranks N - V17.saving N ≤
    tailCost N - otherSaving N + clipped N t + t * (central N).card := by
  have e : t * (central N).card =
      ∑ q ∈ rank N, if q ∈ central N then t else (0:ℝ) := by
    rw [← sum_filter]
    have eq : (rank N).filter (fun q => q ∈ central N) = central N := by
      ext q
      exact mem_filter.trans ⟨fun a => a.2, fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    rw [eq,sum_const,nsmul_eq_mul,mul_comm]
  rw [split,e,add_assoc]
  apply add_le_add_right
  unfold clipped
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases h : q ∈ central N
  · rw [ite_eq_left h,ite_eq_left h]
    linarith only [le_max_left (V17.positive N (N-q) - t) 0]
  · simp only [ite_eq_right h,add_zero,le_refl]

def room (N : ℕ) :=
    5.469455512045672216471619377130963931672572 * H N -
    ((part N 3).card + excess N (triples N) + A96N10.extra N)

theorem margin (hn : threshold ≤ N) (he : Even N) (t : ℝ) (ht : 0 ≤ t) :
    (3439258:ℝ)/10^12 * H N -
      (tailCost N - otherSaving N + clipped N t + t * room N -
        (14.13363107984548818 * H N + (A98N14.credit N - V17.saving N))) / 18 <
      (D b170 N:ℝ) := by
  have h := A98N14.margin hn he
  unfold A98N14.gap at h
  have e : ((central N).card:ℝ) ≤ room N := by
    unfold room
    linarith only [joint hn he]
  linarith only [h,clip_bound N t,mul_le_mul_of_nonneg_left e ht]

theorem central_of (h : q ∈ rank N)
    (hq : A95N10.d ≤ log q / log N)
    (hf : ∀ p ∈ (N-q).primeFactorsList, (N:ℝ)^A95N10.d ≤ (p:ℝ)) :
    q ∈ central N := by
  obtain ⟨hp,hl,hs⟩ := prime_left h
  have e := (mem_filter.mp h).2
  have ha : 1 < N-q := by
    by_contra! h'
    have : N-q = 1 := by omega
    rw [this] at e
    simp at e
  have hpos := hp.pos
  refine mem_filter.mpr ⟨h,mem_filter.mpr ⟨mem_Ioo.mpr ⟨ha,by omega⟩,hs,e,hf,?_⟩⟩
  intro t ht hd
  rw [Nat.sub_sub_self hl.le] at hd
  obtain ⟨ht',hs',_⟩ := mem_filter.mp ht
  have pt : t.Prime := (mem_filter.mp ht').2
  have eq := (Nat.prime_dvd_prime_iff_eq pt hp).mp hd
  subst t
  exact (not_lt.mpr hq) hs'

theorem two_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N -
      (tailCost N + clipped N 2 - (3.194720055754143747056761245738072136654856 * H N +
       2 * ((part N 3).card + excess N (triples N) + A96N10.extra N) +
       (A98N14.credit N - V17.saving N) + otherSaving N)) / 18 < (D b170 N:ℝ) := by
  have h := margin hn he 2 (by norm_num)
  unfold room at h
  linarith only [h]

#print axioms central_of
#print axioms J07a_untouched
#print axioms joint
#print axioms margin
#print axioms two_margin
end Article169.A99N05
