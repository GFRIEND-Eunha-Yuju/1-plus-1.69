import A101N18
import Gap101

/-! Completing the angular partition. The inner band can fail the sieve
even when the complement is prime: the complement itself may be a sieve
prime. Recover exactly these clean rows and account for fixed points of
the shell involution separately from representations. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A102N16
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09 (edge)
open A90N09.Coupled (band)
open A90N09.Joint (cutPrimes z)
open A93N10 (fitsRows hits)
open A95N18 (seen supplement primeRows low)
open A101N16 (fresh arc border)
open Annulus94 (support small tall)
open A93N11 (outer mid shell)
open A88N05 (region)
open C86N05 (rem)
open Distinct94 (outputs accepted)
open Cover94 (primeBox primeShell)
variable {N p r q : ℕ}

def missed (N : ℕ) := (primes N).filter fun p ↦
  p ∈ Base57.clean N ∧ p ∈ cutPrimes N ∧
  ∃ r ∈ band N, ∃ q ∈ band N, r ≤ q ∧ N-p = r*q ∧ (r:ℝ) ≤ (q:ℝ)^b170

def prior (N : ℕ) :=
  border N ∪ ((fresh N).image (rem N) ∪ (supplement N ∪ seen N))

lemma missed_sub (N : ℕ) : missed N ⊆ fitsRows N := by
  intro p hp
  obtain ⟨hp,_,_,r,hr,q,hq,hl,he,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,Or.inr ⟨r,q,(mem_filter.mp hr).2.1,
    (mem_filter.mp hq).2.1,hl,he,hb⟩⟩

lemma prior_sub (hn : threshold ≤ N) : prior N ⊆ fitsRows N :=
  union_subset (A101N16.border_sub hn) (union_subset (A101N16.fresh_sub N)
    (union_subset (union_subset (A95N18.low_sub hn)
      (sdiff_subset.trans (A94N18.direct_sub _))) (A95N18.seen_sub hn)))

theorem no_hits (N : ℕ) : Disjoint (missed N) (hits N) := by
  refine disjoint_left.mpr fun p hp h ↦ ?_
  have hc := (mem_filter.mp hp).2.2.1
  obtain ⟨x,hx,e⟩ := mem_image.mp (mem_inter.mp h).1
  have hv := (mem_filter.mp hx).2
  unfold B90N09.rough siftInd at hv
  rw [e,ite_eq_right (fun hs ↦ hs p hc (dvd_refl p))] at hv
  exact zero_ne_one hv

lemma not_low (hn : threshold ≤ N) (hr : r ∈ band N) (hq : q ∈ band N)
    (he : N-p = r*q) : p ∉ low N := by
  intro hp
  have pr := (mem_filter.mp hr).2.1
  have pq := (mem_filter.mp hq).2.1
  have h := (A94N10.nested hn).trans ((A93N11.nested hn).trans (Annulus94.outer_sub hn))
  rcases (mem_filter.mp hp).2 with hp|⟨s,hs,hl⟩
  · rw [he] at hp
    have eq := (Nat.prime_dvd_prime_iff_eq pr hp).mp (dvd_mul_right r q)
    exact pq.ne_one (Nat.mul_left_cancel pr.pos (by rw [← eq,Nat.mul_one]))
  rw [he,Nat.primeFactors_mul pr.ne_zero pq.ne_zero,pr.primeFactors,pq.primeFactors] at hs
  have hu : (N:ℝ) ^ (1/6:ℝ) < s := by
    rcases mem_union.mp hs with h'|h'
    · rw [mem_singleton.mp h']; exact (mem_filter.mp (h hr)).2.2
    rw [mem_singleton.mp h']; exact (mem_filter.mp (h hq)).2.2
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  exact hl.not_gt (by simpa only [log_rpow hN] using log_lt_log (rpow_pos_of_pos hN _) hu)

/-- Non-overlap follows from factorization, apart from the low and spare
classes where it uses the sieve cut and the clean-row hypothesis. -/
theorem disjoint (hn : threshold ≤ N) : Disjoint (missed N) (prior N) := by
  refine disjoint_left.mpr fun p hp ho ↦ ?_
  obtain ⟨_,hc,_,r,hr,q,hq,hl,he,_⟩ := mem_filter.mp hp
  have pr := (mem_filter.mp hr).2.1
  have pq := (mem_filter.mp hq).2.1
  have same {s t : ℕ} (ps : s.Prime) (pt : t.Prime) (hu : s*t = N-p) :
      s ∈ band N := by
    rcases A92N01.same_product ps pt pr pq (hu.trans he) with e|e
    · exact e.1.symm ▸ hr
    exact e.1.symm ▸ hq
  rcases mem_union.mp ho with hb|ho
  · obtain ⟨_,_,s,hs,t,ht,_,_,es,_⟩ := mem_filter.mp hb
    have h := same (Wide94.facts hn hs).1 ht es.symm
    exact disjoint_left.mp (Cover94.separate hn) hs (A93N11.nested hn (A94N10.nested hn h))
  rcases mem_union.mp ho with hf|ho
  · obtain ⟨⟨s,t⟩,hy,e⟩ := mem_image.mp hf
    obtain ⟨ps,pt,hu,_,_,_,hb⟩ := A101N16.data (mem_filter.mp hy).1
    change N-s*t = p at e
    exact hb (same ps pt (by omega))
  rcases mem_union.mp ho with hs|ho
  · rcases mem_union.mp hs with hl|hd
    · exact not_low hn hr hq he hl
    exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hd).1).1).2 hc
  rcases mem_union.mp ho with hy|hh
  · have hm : p ∈ outputs N := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
    obtain ⟨x,hx,e⟩ := mem_image.mp hm
    obtain ⟨s,t,ps,pt,_,hu,eh,hb⟩ := Distinct94.ordered hn hx
    unfold rem at e
    have ha := same ps pt (by omega)
    exact hb.not_gt (mem_filter.mp ha).2.2
  exact disjoint_left.mp (no_hits N) hp hh

lemma supplied (h : p ∉ prior N) : p ∉ supplement N ∧ p ∉ seen N := by
  constructor
  · exact fun hp ↦ h (mem_union_right _ (mem_union_right _ (mem_union_left _ hp)))
  exact fun hp ↦ h (mem_union_right _ (mem_union_right _ (mem_union_right _ hp)))

lemma old_output (hp : p.Prime) (hb : Distinct94.balanced (N-p))
    (ho : p ∈ outputs N) : p ∈ prior N := by
  have hs : Squarefree p := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList hp.ne_zero,Nat.primeFactorsList_prime hp]
    simp
  by_contra h
  exact (supplied h).2 (mem_union_left _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ho,hb⟩,hs⟩,hp⟩))

lemma clean_pair (hp : p ∈ fitsRows N) (ho : p ∉ prior N) :
    p ∈ Base57.clean N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧
      N-p = r*q ∧ (r:ℝ) ≤ (q:ℝ)^b170 ∧
      (1/6) * log N < log r := by
  obtain ⟨hs,hv⟩ := supplied ho
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  have ht : Two (N-p) := by
    rcases hf with h|⟨r,q,hr,hq,hl,he,_⟩
    · exact Or.inl h
    exact Or.inr ⟨r,q,hr,hq,hl,he⟩
  have hc : p ∈ Base57.clean N := by
    by_contra h
    have hd : p ∈ A93N18.direct N :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,ht⟩,h⟩,hf⟩
    exact hs (mem_union_right _ (mem_sdiff.mpr ⟨hd,hv⟩))
  have hl : p ∉ low N := fun h ↦ hs (mem_union_left _ h)
  have hk : p ∈ B90N07.cleanTwo N := mem_filter.mpr ⟨hc,ht⟩
  refine ⟨hc,?_⟩
  rcases hf with h|⟨r,q,hr,hq,hle,he,hb⟩
  · exact (hl (mem_filter.mpr ⟨hk,Or.inl h⟩)).elim
  refine ⟨r,q,hr,hq,hle,he,hb,lt_of_not_ge fun h ↦ hl
    (mem_filter.mpr ⟨hk,Or.inr ⟨r,?_,h⟩⟩)⟩
  rw [he]
  exact Nat.mem_primeFactors.mpr ⟨hr,dvd_mul_right _ _,(Nat.mul_pos hr.pos hq.pos).ne'⟩

lemma inner (hn : threshold ≤ N) (hp : p ∈ primes N) (ho : p ∉ prior N)
    (hr : r.Prime) (hq : q.Prime) (hl : r ≤ q) (he : N-p = r*q)
    (hb : (r:ℝ) ≤ (q:ℝ)^b170) (hlog : (1/6) * log N < log r) :
    r ∈ band N ∧ q ∈ band N := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hpos := zero_lt_one.trans hN
  obtain ⟨hpr,hpp⟩ := mem_filter.mp hp
  have hu := he.symm.trans_le (Nat.sub_le _ _)
  have heq : rem N (r,q) = p := by
    change N-r*q = p
    rw [← he,Nat.sub_sub_self (mem_range.mp hpr).le]
  have hprime : (rem N (r,q)).Prime := heq.symm ▸ hpp
  have qN := (Nat.le_mul_of_pos_left q hr.pos).trans hu
  have rq := mem_range.mpr (Nat.lt_succ_of_le qN)
  have rr := mem_range.mpr (Nat.lt_succ_of_le (hl.trans qN))
  have hsup : r ∈ support N := by
    refine mem_filter.mpr ⟨rr,hr,?_⟩
    rw [← log_lt_log_iff (rpow_pos_of_pos hpos _) (Nat.cast_pos.mpr hr.pos),log_rpow hpos]
    exact hlog
  have hbal : Distinct94.balanced (N-p) := ⟨r,q,hr,hq,hl,he,hb⟩
  have hre : r ∈ outer N := by
    by_contra hm
    have hv : (r:ℝ) ≤ (N:ℝ)^(0.41175:ℝ) :=
      le_of_not_gt fun h ↦ hm (mem_filter.mpr ⟨rr,hr,h⟩)
    have hs : r ∈ small N := by
      have h := log_le_log (Nat.cast_pos.mpr hr.pos) hv
      rw [log_rpow hpos] at h
      exact mem_filter.mpr ⟨hsup,(div_le_iff₀ (log_pos hN)).mpr h⟩
    by_cases ht : q ∈ tall N
    · have hw : (r,q) ∈ primeBox N :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,hu⟩,hprime⟩
      exact ho (old_output hpp hbal (mem_image.mpr ⟨(r,q),
        mem_union_left _ (mem_union_right _ hw),heq⟩))
    exact ho (mem_union_left _ (mem_filter.mpr ⟨hp,(supplied ho).1,r,hs,q,hq,ht,hl,he,hb⟩))
  have hm : r ∈ mid N := by
    by_contra h
    have hq' : q ∈ outer N := mem_filter.mpr
      ⟨rq,hq,(mem_filter.mp hre).2.2.trans_le (Nat.cast_le.mpr hl)⟩
    have hx : (r,q) ∈ primeShell N := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hre,hq'⟩,hu⟩,hprime⟩,?_⟩
      exact fun h' ↦ h (mem_product.mp (mem_filter.mp (mem_filter.mp h').1).1).1
    exact ho (old_output hpp hbal (mem_image.mpr ⟨(r,q),
      mem_union_right _ (mem_union_right _ hx),heq⟩))
  have hrb : r ∈ band N := by
    by_contra h
    have hq' : q ∈ mid N := mem_filter.mpr
      ⟨rq,hq,(mem_filter.mp hm).2.2.trans_le (Nat.cast_le.mpr hl)⟩
    have ha : (r,q) ∈ arc N := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hm,h⟩,hq'⟩,hu⟩,hb⟩
    have hf : (r,q) ∈ fresh N :=
      mem_filter.mpr ⟨ha,hprime,heq.symm ▸ (supplied ho).1⟩
    exact ho (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(r,q),hf,heq⟩)))
  exact ⟨hrb,mem_filter.mpr ⟨rq,hq,(mem_filter.mp hrb).2.2.trans_le (Nat.cast_le.mpr hl)⟩⟩

theorem partition (hn : threshold ≤ N) :
    fitsRows N = missed N ∪ prior N := by
  refine Subset.antisymm ?_ (union_subset (missed_sub N) (prior_sub hn))
  intro p hp
  by_cases ho : p ∈ prior N
  · exact mem_union_right _ ho
  obtain ⟨hc,r,q,hr,hq,hl,he,hb,hh⟩ := clean_pair hp ho
  have hp' := (mem_filter.mp hp).1
  obtain ⟨ha,hv⟩ := inner hn hp' ho hr hq hl he hb hh
  refine mem_union_left _ (mem_filter.mpr ⟨hp',hc,?_,r,ha,q,hv,hl,he,hb⟩)
  by_contra hx
  have hu := he.symm.trans_le (Nat.sub_le _ _)
  have pr := (mem_filter.mp hp').2
  have e : rem N (r,q) = p := by
    change N-r*q = p
    rw [← he,Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp').1).le]
  apply (supplied ho).2
  refine mem_union_right _ (mem_inter.mpr ⟨mem_image.mpr ⟨(r,q),mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hv⟩,hu⟩,?_⟩,?_⟩,e⟩,hp⟩)
  · rwa [e]
  unfold B90N09.rough siftInd
  rw [e]
  refine ite_eq_left fun t ht hd ↦ hx ?_
  rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ t ht) pr).mp hd]
  exact ht

/-- Full cardinal identity without rounding or orientation weights. -/
theorem rows_exact (hn : threshold ≤ N) :
    D b170 N = (missed N).card + (border N).card + (fresh N).card +
      (supplement N).card + (seen N).card := by
  have hi := (A101N16.injective N).mono
    (show (fresh N : Set (ℕ × ℕ)) ⊆ arc N from filter_subset _ _)
  have hd : Disjoint (supplement N) (seen N) :=
    disjoint_left.mpr fun _ h k ↦ (mem_union.mp h).elim
      (fun t ↦ disjoint_left.mp (A95N18.separate hn) t k) (fun t ↦ (mem_sdiff.mp t).2 k)
  change (fitsRows N).card = _
  rw [partition hn,card_union_of_disjoint (disjoint hn),prior,
    card_union_of_disjoint (A101N16.border_disjoint hn),
    card_union_of_disjoint (A101N16.new_rows hn),card_image_of_injOn hi,
    card_union_of_disjoint hd]
  omega

theorem exhausted (hn : threshold ≤ N) {U : Finset ℕ}
    (hu : U ⊆ fitsRows N) (hd : Disjoint U (prior N)) : U ⊆ missed N := by
  intro p hp
  have h := hu hp
  rw [partition hn] at h
  exact (mem_union.mp h).resolve_right (disjoint_left.mp hd hp)

theorem missed_cap (hn : threshold ≤ N) : (missed N).card ≤ z N := by
  have hs : missed N ⊆ Icc 1 (z N) := by
    intro p hp
    obtain ⟨hp,_,hc,_⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos,Nat.le_floor (S10.small_lt_z hn hc).le⟩
  simpa [Nat.card_Icc] using card_le_card hs

open Distinct94 (T W)
open A94N19 (tight screened)
open Composite94 (wide)
open A99N01 (diagonal)

lemma flip {x : ℕ × ℕ} (hx : x ∈ T N) : x.swap ∈ T N := by
  have sh : x.swap ∈ shell N := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (Distinct94.T_sub N hx)
    refine mem_sdiff.mpr ⟨A94N10.flip_region ha,fun h ↦ hb ?_⟩
    simpa only [Prod.swap_swap] using A94N10.flip_region h
  rcases mem_union.mp hx with ht|hp
  · refine mem_union_left _ (mem_filter.mpr ⟨sh,?_⟩)
    unfold screened
    rw [A94N10.rem_flip]
    exact (mem_filter.mp ht).2
  have hc : (rem N x.swap).Prime := by
    rw [A94N10.rem_flip]
    exact (mem_filter.mp (mem_sdiff.mp hp).1).2
  exact mem_union_right _ (mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨(mem_sdiff.mp sh).1,hc⟩,fun h ↦ (mem_sdiff.mp sh).2 (mem_filter.mp h).1⟩)

/-- Sorting the two coordinates is bijective on the orbit space. -/
lemma orders (N : ℕ) :
    (T N).card + (diagonal (T N)).card = 2 * ((T N).image (rem N)).card := by
  let L := (T N).filter fun x ↦ x.1 ≤ x.2
  let R := (T N).filter fun x ↦ x.2 ≤ x.1
  have hLR : L.image Prod.swap = R := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨flip (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    intro h
    exact mem_image.mpr ⟨x.swap,mem_filter.mpr ⟨flip (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      Prod.swap_swap _⟩
  have hcnt : R.card = L.card := by rw [← hLR,card_image_of_injective _ Prod.swap_injective]
  have hun : L ∪ R = T N := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,fun h ↦ (le_total x.1 x.2).imp
      (fun t ↦ ⟨h,t⟩) (fun t ↦ ⟨h,t⟩)⟩
  have hin : L ∩ R = diagonal (T N) := by
    ext x
    simp only [L,R,diagonal,mem_inter,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,le_antisymm h.1.2 h.2.2⟩,fun h ↦
      ⟨⟨h.1,h.2.le⟩,⟨h.1,h.2.ge⟩⟩⟩
  have hi : Set.InjOn (rem N) (L : Set (ℕ × ℕ)) := by
    intro x hx y hy h
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    rcases A94N10.unique (mem_sdiff.mp (Distinct94.T_sub N hx)).1
        (mem_sdiff.mp (Distinct94.T_sub N hy)).1 h with a|a
    · exact a
    rw [a] at hx' ⊢
    change y.2 ≤ y.1 at hx'
    exact Prod.ext (le_antisymm hx' hy') (le_antisymm hy' hx')
  have him : (T N).image (rem N) = L.image (rem N) := by
    refine Subset.antisymm ?_ (image_mono (rem N) (filter_subset _ _))
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rcases le_total x.1 x.2 with h|h
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_image.mpr ⟨x.swap,mem_filter.mpr ⟨flip hx,h⟩,A94N10.rem_flip _ _⟩
  have h := card_union_add_card_inter L R
  rw [hun,hin,hcnt] at h
  rw [him,card_image_of_injOn hi,two_mul,h]

def correction (N : ℕ) : ℝ := ((diagonal (T N)).card:ℝ) / 2

theorem orientation (hn : threshold ≤ N) :
    ((wide N).card:ℝ) + (primeBox N).card +
      (((tight N).card:ℝ) + (primeShell N).card) / 2 + correction N = (outputs N).card := by
  have dw : Disjoint (wide N) (primeBox N) :=
    disjoint_left.mpr fun _ h k ↦ (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) :=
    disjoint_left.mpr fun _ h k ↦ (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := congrArg (Nat.cast (R:=ℝ)) (orders N)
  rw [show (T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs correction
  rw [image_union,card_union_of_disjoint (Distinct94.separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (Distinct94.W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h]

open A101N16 (gain increment)
open Joint100 (net other)
open Gap101 (expanded)

/-- This includes the orientation correction on the left, not as a charge
on the right. The diagonal is not a new Goldbach representation. -/
theorem exact_count (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + (primeShell N).card / 2 + other N +
      (fresh N).card + (border N).card + (missed N).card + correction N =
    (D b170 N:ℝ) + A101N16.loss N := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (A95N18.count_seen hn)
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show accepted N ⊆ outputs N from filter_subset _ _))
  have ht : (Square94.simple N).card + (Square94.repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have hv := congrArg (Nat.cast (R:=ℝ)) ht
  have he := congrArg (Nat.cast (R:=ℝ)) (rows_exact hn)
  push_cast at h hv hc he
  unfold A101N16.loss other
  linarith only [he,h,hv,hc,orientation hn,A95N19.bill_eq hn]

def bonus (N : ℕ) : ℝ := (missed N).card + correction N
def improved (N : ℕ) : ℝ := expanded N + bonus N

theorem bonus_nn (N : ℕ) : 0 ≤ bonus N := by unfold bonus correction; positivity

theorem dominates (N : ℕ) : expanded N ≤ improved N :=
  le_add_of_nonneg_right (bonus_nn N)

/-- Two independently controlled transfer errors are all that remain. -/
theorem identity (hn : threshold ≤ N) :
    (D b170 N:ℝ) + 2 * (H N / 10^300) - improved N =
      (((primeBox N).card:ℝ) + (primeShell N).card / 2 + other N - net N) +
        (((fresh N).card:ℝ) - gain N) := by
  unfold improved expanded bonus increment
  linarith only [exact_count hn]

theorem actual (hn : threshold ≤ N) (he : Even N) :
    (D b170 N:ℝ) + 2 * (H N / 10^300) - improved N ∈
      Set.Icc 0 ((4e-241 + 3e-300) * H N + A101N16.unused N) := by
  rw [identity hn]
  obtain ⟨hl,hu⟩ := Joint100.precision hn he
  obtain ⟨ha,hb,_⟩ := A101N16.precision hn he
  exact ⟨add_nonneg hl ha,add_le_add hu hb⟩

theorem precision (hn : threshold ≤ N) (he : Even N) :
    improved N ≤ (D b170 N:ℝ) + 2e-300 * H N ∧
    (D b170 N:ℝ) ≤ improved N + (5e-241 + 1e-300) * H N := by
  obtain ⟨hl,hu⟩ := actual hn he
  constructor
  · linarith only [hl]
  linarith only [hu,(A101N16.precision hn he).2.2]

theorem scored (hn : threshold ≤ N) (he : Even N) :
    net N + gain N + (border N).card + (missed N).card + correction N ≤
      (D b170 N:ℝ) + A101N16.loss N := by
  linarith only [exact_count hn,(Joint100.precision hn he).1,A101N16.gain_le hn]

/-- The sieve primes all lie below N^(1/6). Even after scaling by N^(5/6)
their total is smaller than the old power allowance. -/
theorem missed_power (hn : threshold ≤ N) :
    ((missed N).card:ℝ) * (N:ℝ)^(5/6:ℝ) ≤ H N / 10^500 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hz : ((missed N).card:ℝ) ≤ (N:ℝ)^(0.16666666666666666666:ℝ) :=
    (Nat.cast_le.mpr (missed_cap hn)).trans (Nat.floor_le (by unfold Core53.z; positivity))
  have ht : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  have h : (N:ℝ)^(0.16666666666666666666:ℝ) * (N:ℝ)^(5/6:ℝ) * 10^350 ≤
      Sector.tiny N := by
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_rpow hp,log_rpow hp,log_pow]
    push_cast
    linarith only [Grid80.tall hn,D89N06.tiny_log_fine hn,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  linarith only [h,Sector.tiny_bound hn,
    mul_le_mul_of_nonneg_right hz (show 0 ≤ (N:ℝ)^(5/6:ℝ) by positivity)]

lemma diagonal_cap (N : ℕ) :
    ((diagonal (T N)).card:ℝ) ≤ (N:ℝ)^(0.41176401384:ℝ) := by
  have h : (diagonal (T N)).card ≤ (Icc 1 ⌊(N:ℝ)^(0.41176401384:ℝ)⌋₊).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨ho,hm⟩ := mem_sdiff.mp (Distinct94.T_sub N hx)
      obtain ⟨ha,hu⟩ := mem_filter.mp ho
      obtain ⟨hr,hq⟩ := mem_product.mp ha
      obtain ⟨ht,hp,_⟩ := mem_filter.mp hr
      refine mem_Icc.mpr ⟨hp.pos,Nat.le_floor (le_of_not_gt fun h ↦ hm ?_)⟩
      have hv : x.1 ∈ mid N := mem_filter.mpr ⟨ht,hp,h⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,he ▸ hv⟩,hu⟩
    intro x hx y hy e
    exact Prod.ext e ((mem_filter.mp hx).2.symm.trans (e.trans (mem_filter.mp hy).2))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem correction_power (hn : threshold ≤ N) :
    2 * correction N * (N:ℝ)^(1-edge) ≤ H N / 10^500 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have ht : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  have h : (N:ℝ)^(0.41176401384:ℝ) * (N:ℝ)^(1-edge) * 10^350 ≤ Sector.tiny N := by
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_rpow hp,log_rpow hp,log_pow]
    push_cast
    unfold edge
    linarith only [Grid80.tall hn,D89N06.tiny_log_fine hn,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  unfold correction
  linarith only [h,Sector.tiny_bound hn,mul_le_mul_of_nonneg_right
    (diagonal_cap N) (show 0 ≤ (N:ℝ)^(1-edge) by positivity)]

/-- No as yet uncounted, disjoint class can have a fixed positive
density: all such classes are confined to the small sieve primes. -/
theorem saturation (hn : threshold ≤ N) {U : Finset ℕ} (hu : U ⊆ fitsRows N)
    (hd : Disjoint U (prior N)) :
    (U.card:ℝ) * (N:ℝ)^(5/6:ℝ) ≤ H N / 10^500 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (exhausted hn hu hd)))
    (by positivity)).trans (missed_power hn)

theorem bonus_bound (hn : threshold ≤ N) : bonus N ≤ 1.5 * (H N / 10^500) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hm := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (missed N).card)
    (one_le_rpow hN (by norm_num : (0:ℝ) ≤ 5/6))).trans (missed_power hn)
  have hd := (le_mul_of_one_le_right (by unfold correction; positivity : 0 ≤ 2 * correction N)
    (one_le_rpow hN (by norm_num [edge] : (0:ℝ) ≤ 1-edge))).trans (correction_power hn)
  unfold bonus
  linarith only [hm,hd]

theorem loss_bound (hn : threshold ≤ N) : A101N16.loss N ≤ 2 * (H N / 10^500) := by
  unfold A101N16.loss
  linarith only [(A101N18.small hn).1,(A101N18.small hn).2]

theorem arc_error (hn : threshold ≤ N) (he : Even N) :
    0 ≤ ((fresh N).card:ℝ) - gain N ∧
    ((fresh N).card:ℝ) - gain N ≤ H N / 10^500 := by
  obtain ⟨hr,hq,hb⟩ := A101N16.supports hn
  obtain ⟨hl,hu,_⟩ := A101N16.precision hn he
  exact ⟨hl,hu.trans (max_le (div_nonneg (P13.hpos (above hn)).le (by positivity))
    (abs_le.mp (A101N18.centered hn he hr hq hb)).2)⟩

open A88N05 (survivors PrimeBand)
open Centered100 (kept)

/-- Count the prime sites below the sieve cut exactly and apply the
positive-row estimate to the rest. -/
def squarePrice (N : ℕ) (S : Finset ℕ) : ℝ :=
  Variation100.positive N S S + ((survivors S S N \ kept N S S).card:ℝ)

lemma square_close (hn : threshold ≤ N) (he : Even N)
    {S : Finset ℕ} (hs : S ⊆ support N) (hb : PrimeBand S N) :
    |((survivors S S N).card:ℝ) - squarePrice N S| ≤ H N / 10^500 := by
  have h : kept N S S ⊆ survivors S S N :=
    filter_subset_filter _ (filter_subset _ _)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card h)
  rw [Nat.cast_add] at hc
  unfold squarePrice
  rw [← hc,add_comm (Variation100.positive _ _ _),add_sub_add_left_eq_sub]
  exact A101N18.price_close hn he hs hs hb

def shellPrice (N : ℕ) := (squarePrice N (outer N) - squarePrice N (mid N)) / 2

theorem shell_close (hn : threshold ≤ N) (he : Even N) :
    |(primeShell N).card / (2:ℝ) - shellPrice N| ≤ H N / 10^500 := by
  have hs := A93N11.nested hn
  have h : survivors (mid N) (mid N) N ⊆ survivors (outer N) (outer N) N :=
    filter_subset_filter _ (filter_subset_filter _ (product_subset_product hs hs))
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card h)
  rw [Nat.cast_add] at hc
  have ho := Annulus94.outer_sub hn
  obtain ⟨lo,uo⟩ := abs_le.mp (square_close hn he ho
    (A88N05.band_above hn (by norm_num)))
  obtain ⟨li,ui⟩ := abs_le.mp (square_close hn he (hs.trans ho)
    (A88N05.band_above hn (by norm_num)))
  unfold primeShell shellPrice
  rw [abs_le]
  constructor <;> linarith only [hc,lo,uo,li,ui]

/-- The inner band omitted by the old sieve is distinct from the small
complements in the old box. The latter are already priced by box_precise. -/
def price (N : ℕ) : ℝ :=
  ((A101N18.missed N).card + Box100.price N) + shellPrice N + other N + gain N +
    (border N).card + bonus N - A101N16.loss N

/-- A signed estimate for all admissible representations. The fresh
arc can only undercount, which saves one unit on the lower side. -/
theorem price_bounds (hn : threshold ≤ N) (he : Even N) :
    (D b170 N:ℝ) - price N ∈ Set.Icc (-(2 * (H N / 10^500))) (3 * (H N / 10^500)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (A101N18.box_precise hn he)
  obtain ⟨sl,su⟩ := abs_le.mp (shell_close hn he)
  obtain ⟨al,au⟩ := arc_error hn he
  unfold price bonus
  constructor <;> linarith only [hl,hu,sl,su,al,au,exact_count hn]

/-- A refinement of the R101 estimate using the upper allowance of
each previously priced branch. This counts neither diagonal twice. -/
theorem reserve (hn : threshold ≤ N) (he : Even N) :
    net N + gain N + (border N).card + bonus N + (A101N18.missed N).card +
      min 2 (H N / 10^241 - H N / 10^500) + (1e-300 - 3e-500) * H N <
        (D b170 N:ℝ) := by
  have hw : Joint100.wideBound N + (A101N18.missed N).card +
      min 2 (H N / 10^241 - H N / 10^500) ≤ ((primeBox N).card:ℝ) := by
    rw [A101N18.wide_eq hn he,← le_sub_iff_add_le,← le_sub_iff_add_le,max_le_iff]
    constructor
    · linarith only [(abs_le.mp (A101N18.box_precise hn he)).1,
        min_le_right (2:ℝ) (H N / 10^241 - H N / 10^500)]
    have hu : ((A101N18.missed N).card:ℝ) ≤ (primeBox N).card :=
      Nat.cast_le.mpr (card_le_card sdiff_subset)
    linarith only [hu,min_le_left (2:ℝ) (H N / 10^241 - H N / 10^500)]
  unfold net bonus
  linarith only [exact_count hn,A101N16.gain_le hn,hw,A101N18.side_reserve hn he,
    loss_bound hn,A101N18.four_le hn,P13.hpos (above hn)]

/-- A sharper transfer dominates the previous angular lower bound
and its improvement is at most five units of the new error from the true count. -/
def lower (N : ℕ) : ℝ :=
  max (expanded N - 2e-300 * H N) (price N - 2 * (H N / 10^500))

theorem lower_bounds (hn : threshold ≤ N) (he : Even N) :
    expanded N - 2e-300 * H N ≤ lower N ∧ lower N ≤ (D b170 N:ℝ) ∧
      (D b170 N:ℝ) ≤ lower N + 5 * (H N / 10^500) := by
  obtain ⟨hl,hu⟩ := price_bounds hn he
  unfold lower
  refine ⟨le_max_left _ _,max_le ?_ ?_,?_⟩
  · linarith only [(Gap101.extension hn he).2]
  · linarith only [hl]
  linarith only [hu,le_max_right (expanded N - 2e-300 * H N)
    (price N - 2 * (H N / 10^500))]

theorem no_uniform {δ : ℝ} (hd : 0 < δ) :
    ¬ ∀ N : ℕ, Even N → threshold ≤ N →
      ∃ U ⊆ fitsRows N, Disjoint U (prior N) ∧ δ * H N ≤ (U.card:ℝ) := by
  obtain ⟨n,h⟩ := exists_nat_gt ((1/δ)^(6/5:ℝ))
  let m := n + threshold
  let N := m + m
  have he : Even N := ⟨m,rfl⟩
  have hn : threshold ≤ N := by unfold N m; omega
  have hl : (1/δ)^(6/5:ℝ) < (N:ℝ) :=
    h.trans_le (Nat.cast_le.mpr (show n ≤ N by unfold N m; omega))
  have hg := Real.rpow_lt_rpow (by positivity) hl (by norm_num : (0:ℝ) < 5/6)
  rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ 1/δ),
    show (6/5:ℝ) * (5/6) = 1 by norm_num,Real.rpow_one] at hg
  intro hall
  obtain ⟨U,hu,hs,hc⟩ := hall N he hn
  have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hg) (P13.hpos (above hn))
  have hcap := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (N:ℝ)^(5/6:ℝ))).trans
    (saturation hn hu hs)
  linarith only [hm,hcap,P13.hpos (above hn)]

def boxRefund (N : ℕ) : ℝ := min (H N / 10^241) (Box100.price N + 2)

lemma refund_eq (hn : threshold ≤ N) (he : Even N) :
    Box100.price N - Joint100.wideBound N = boxRefund N := by
  rw [A101N18.wide_eq hn he,boxRefund]
  rcases le_total (Box100.price N - H N / 10^241) (-2) with h|h
  · rw [max_eq_right h,min_eq_right (by linarith only [h])]
    ring
  rw [max_eq_left h,min_eq_left (by linarith only [h])]
  ring

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ boxRefund N := by
  have hp : 0 ≤ Box100.price N := by
    unfold Box100.price Variation100.positive
    apply sum_nonneg
    intro i hi
    exact le_max_left _ _
  exact le_min (div_nonneg (P13.hpos (above hn)).le (by positivity)) (by linarith only [hp])

/-- Uniform improvement over the *lower bound* of R101. The reserve
comes from replacing the transfer allowances; it is not a lower estimate
of the number of newly recovered primes. -/
theorem strict_improvement (hn : threshold ≤ N) (he : Even N) :
    expanded N - 2e-300 * H N + bonus N + (A101N18.missed N).card + boxRefund N +
      (1e-300 - 4e-500) * H N < price N - 2 * (H N / 10^500) := by
  have hs := (abs_le.mp (shell_close hn he)).2
  unfold price expanded increment net
  linarith only [hs,A101N18.side_reserve hn he,refund_eq hn he,A101N18.four_le hn,
    P13.hpos (above hn)]

theorem strict_floor (hn : threshold ≤ N) (he : Even N) :
    expanded N - 2e-300 * H N + (1e-300 - 4e-500) * H N <
      price N - 2 * (H N / 10^500) := by
  linarith only [strict_improvement hn he,bonus_nn N,refund_nn hn,
    Nat.cast_nonneg (α:=ℝ) (A101N18.missed N).card]

theorem lower_eq (hn : threshold ≤ N) (he : Even N) :
    lower N = price N - 2 * (H N / 10^500) := by
  apply max_eq_right
  linarith only [strict_floor hn he,P13.hpos (above hn)]

/-- A direct plug-in estimate, keeping the coefficient multiplying H
distinct from the integer returns and the correction for fixed points. -/
theorem improved_transfer (hn : threshold ≤ N) (he : Even N) :
    expanded N + bonus N + (A101N18.missed N).card + boxRefund N <
      (D b170 N:ℝ) + (1e-300 + 4e-500) * H N := by
  linarith only [strict_improvement hn he,(price_bounds hn he).1]

theorem wide_transfer (hn : threshold ≤ N) (he : Even N)
    (hw : H N / 10^241 ≤ Box100.price N + 2) :
    expanded N + bonus N + (A101N18.missed N).card +
      (1e-241 - 1e-300 - 4e-500) * H N < (D b170 N:ℝ) := by
  have h := improved_transfer hn he
  rw [boxRefund,min_eq_left hw] at h
  linarith only [h]

#print axioms strict_improvement
#print axioms strict_floor
#print axioms improved_transfer
#print axioms wide_transfer
#print axioms lower_eq

#print axioms partition
#print axioms disjoint
#print axioms rows_exact
#print axioms exact_count
#print axioms precision
#print axioms saturation
#print axioms no_uniform
#print axioms bonus_bound
#print axioms price_bounds
#print axioms reserve
#print axioms lower_bounds
end Article169.A102N16

