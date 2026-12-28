import Correlation92

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A93N07
open Finset Real
open A90N18 (marksAt M core wing Y)
open A92N01 (outputs missed)
open Reverse92 (score)
open Correlation92 (difference)
open B90N09 (primeMass good)
variable {N p : ℕ}
open A90N09 (edge)
open V20 (survivors)

/-- Residual weights after charging the two triple classes. -/
def doubleRows (N : ℕ) := (survivors N).filter fun p =>
  marksAt N p Y = 0 ∧ p ∉ core N Y
def singleRows (N : ℕ) := (survivors N).filter fun p =>
  marksAt N p Y = 1 ∧ p ∉ wing N Y
def gain (N : ℕ) := doubleRows N \ outputs N
def loss (N : ℕ) := outputs N \ doubleRows N

theorem tally (N : ℕ) :
    score N = 2 * ((doubleRows N).card:ℝ) + (singleRows N).card := by
  have ht : A90N18.tail N Y ⊆ survivors N := (filter_subset _ _).trans inter_subset_left
  have hw : wing N Y ⊆ survivors N := (filter_subset _ _).trans ht
  have hc : core N Y ⊆ survivors N := (filter_subset _ _).trans ht
  have hp (p : ℕ) (_ : p ∈ survivors N) :
      ((min (marksAt N p Y) 2 : ℕ):ℝ) +
      (if p ∈ wing N Y then (1:ℝ) else 0) +
      2 * (if p ∈ core N Y then (1:ℝ) else 0) +
      2 * (if marksAt N p Y = 0 ∧ p ∉ core N Y then (1:ℝ) else 0) +
      (if marksAt N p Y = 1 ∧ p ∉ wing N Y then (1:ℝ) else 0) = 2 := by
    by_cases w : p ∈ wing N Y
    · have a := (mem_filter.mp w).2
      have b : p ∉ core N Y := fun h => one_ne_zero (a.symm.trans (mem_filter.mp h).2)
      norm_num [w,a,b]
    by_cases c : p ∈ core N Y
    · norm_num [w,c,(mem_filter.mp c).2]
    rcases Nat.eq_zero_or_pos (marksAt N p Y) with h|h
    · norm_num [h,w,c]
    by_cases i : marksAt N p Y = 1
    · norm_num [w,c,i]
    norm_num [w,c,i,h.ne',min_eq_right (show 2 ≤ marksAt N p Y by omega)]
  have h := sum_congr (rfl : survivors N = survivors N) hp
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hw,
    inter_eq_right.mpr hc,sum_const,nsmul_eq_mul] at h
  unfold score doubleRows singleRows
  rw [← Clip90.split]
  unfold Clip90.debit
  linarith only [h]

/-- No tiny or squarefree exclusions are needed on the output side. -/
theorem output_data (hp : p ∈ outputs N) :
    p ∈ primes N ∧ Two (N-p) ∧ 1 < N-p ∧
    ∀ r ∈ (N-p).primeFactors, (N:ℝ)^edge < r := by
  obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  obtain ⟨_,hpa,hxa⟩ := mem_filter.mp ha
  obtain ⟨_,hpb,hxb⟩ := mem_filter.mp hb
  change a*b ≤ N at hu
  change Nat.Prime (N-a*b) at hp
  have hv : 1 < a*b := hpa.one_lt.trans_le (Nat.le_mul_of_pos_right _ hpb.pos)
  change N-a*b ∈ primes N ∧ Two (N-(N-a*b)) ∧ 1 < N-(N-a*b) ∧
    ∀ r ∈ (N-(N-a*b)).primeFactors, (N:ℝ)^edge < r
  rw [Nat.sub_sub_self hu]
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,Or.inr ?_,hv,?_⟩
  · rcases le_total a b with h|h
    · exact ⟨a,b,hpa,hpb,h,rfl⟩
    exact ⟨b,a,hpb,hpa,h,Nat.mul_comm _ _⟩
  intro r hr
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  rcases hpr.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hpr hpa).mp h]
    exact hxa
  rw [(Nat.prime_dvd_prime_iff_eq hpr hpb).mp h]
  exact hxb

theorem mem_loss (hn : threshold ≤ N) : p ∈ loss N ↔ p ∈ outputs N ∧ p ∣ N := by
  constructor
  · intro h
    obtain ⟨ho,hd⟩ := mem_sdiff.mp h
    refine ⟨ho,by_contra fun hx => hd ?_⟩
    obtain ⟨hp,ht,hv,hh⟩ := output_data ho
    have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
    have hm (r : ℕ) (hr : r ∈ (N-p).primeFactors) : Y ≤ V04.size N r := by
      have h := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) (hh r hr)
      rw [log_rpow (zero_lt_one.trans hN)] at h
      exact (show Y ≤ edge by norm_num [Y,edge]).trans ((le_div_iff₀ (log_pos hN)).mpr h.le)
    have hrough : Tables.rough N (N-p) :=
      ⟨hv,fun r hr => le_trans (by norm_num [Y] : (100:ℝ)/1149 ≤ Y) (hm r hr)⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hv,hx⟩,hrough⟩,?_,?_⟩
    · apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun r hr =>
        (hm r (mem_filter.mp hr).1).not_gt (mem_filter.mp hr).2
    exact fun h => (mem_filter.mp (mem_filter.mp h).1).2.1 ht
  rintro ⟨ho,hp⟩
  exact mem_sdiff.mpr ⟨ho,fun h =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.2 hp⟩

theorem loss_le_two (hn : threshold ≤ N) : (loss N).card ≤ 2 := by
  have hn0 : 0 < N := zero_lt_one.trans (show 1 < N from above hn)
  have hs : loss N ⊆ N.primeFactors := by
    intro p h
    obtain ⟨ho,hd⟩ := (mem_loss hn).mp h
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (output_data ho).1).2,hd,hn0.ne'⟩
  have hu : (∏ p ∈ loss N, (p:ℝ)) ≤ N := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn0 ((prod_dvd_prod_of_subset _ _ id hs).trans
      (Nat.prod_primeFactors_dvd N)))
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hl : (∑ _p ∈ loss N, edge * log N) ≤ ∑ p ∈ loss N, log p := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨ho,hd⟩ := (mem_loss hn).mp hp
    obtain ⟨h,_,hv,hmin⟩ := output_data ho
    have hx := hmin p (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2,
      Nat.dvd_sub hd (dvd_refl p),(zero_lt_one.trans hv).ne'⟩)
    have hi := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) hx
    rw [log_rpow (zero_lt_one.trans hN)] at hi
    exact hi.le
  have hp (p : ℕ) (h : p ∈ loss N) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hs h)).pos
  have hx := log_le_log (Finset.prod_pos hp) hu
  rw [Real.log_prod (fun i hi => (hp i hi).ne')] at hx
  rw [sum_const,nsmul_eq_mul] at hl
  by_contra! h
  have h3 : (3:ℝ) ≤ (loss N).card := by exact_mod_cast (show 3 ≤ (loss N).card from h)
  unfold edge at hl
  linarith only [hl,hx,log_pos hN,mul_le_mul_of_nonneg_right h3 (log_pos hN).le]

open C86N05 (rem)
open A90N09.Joint (cutPrimes)
open GoldbachBelowTwo.Lower170 (siftInd)

def charged (N : ℕ) := (good N).filter fun x => ∀ q ∈ cutPrimes N, ¬ q ∣ rem N x
def orient (N : ℕ) (x : ℕ × ℕ) := (decide (x.1 ≤ x.2),rem N x)
def unused (N : ℕ) :=
  ((univ : Finset Bool) ×ˢ outputs N) \ (charged N).image (orient N)

theorem oriented (N : ℕ) :
    primeMass N + ((unused N).card:ℝ) = 2 * (outputs N).card := by
  have hm : primeMass N = ((charged N).card:ℝ) := by
    unfold primeMass B90N09.rough siftInd charged
    rw [sum_boole]
  have hs : (charged N).image (orient N) ⊆ (univ : Finset Bool) ×ˢ outputs N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩⟩
  have hi : Set.InjOn (orient N) ↑(charged N) := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    obtain ⟨hx,hu⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1
    obtain ⟨hy,hv⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hc,hd⟩ := mem_product.mp hy
    change a*b ≤ N at hu
    change c*d ≤ N at hv
    have hp : N - a*b = N - c*d := congrArg Prod.snd he
    have h : decide (a ≤ b) = decide (c ≤ d) := congrArg Prod.fst he
    have ho : a ≤ b ↔ c ≤ d := by simpa using h
    have eq : a*b = c*d := by omega
    rcases A92N01.same_product (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
      (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 eq with h|h
    · exact Prod.ext h.1 h.2
    exact Prod.ext (show a = c by omega) (show b = d by omega)
  have h := card_sdiff_add_card_eq_card hs
  rw [card_image_of_injOn hi,card_product] at h
  rw [hm,add_comm]
  unfold unused
  exact_mod_cast (show _ = 2 * (outputs N).card from h)

theorem split_exact (hn : threshold ≤ N) :
    difference N + 12 * (loss N).card =
      12 * ((gain N).card:ℝ) + 6 * (singleRows N).card + 6 * (unused N).card := by
  have hc : ((gain N).card:ℝ) + (outputs N).card =
      ((loss N).card:ℝ) + (doubleRows N).card := by
    have h := card_sdiff_add_card_inter (doubleRows N) (outputs N)
    have k := card_sdiff_add_card_inter (outputs N) (doubleRows N)
    rw [inter_comm] at k
    unfold gain loss
    exact_mod_cast (show (doubleRows N \ outputs N).card + (outputs N).card =
      (outputs N \ doubleRows N).card + (doubleRows N).card by omega)
  unfold difference
  rw [Correlation92.sixth_identity hn,tally]
  linarith only [hc,oriented N]

theorem lower (hn : threshold ≤ N) :
    12 * ((gain N).card:ℝ) + 6 * (singleRows N).card + 6 * (unused N).card - 24 ≤
      difference N := by
  have h : ((loss N).card:ℝ) ≤ 2 := by exact_mod_cast loss_le_two hn
  linarith only [split_exact hn,h]

theorem loss_removed (hn : threshold ≤ N) : loss N ⊆ Exceptions.removed N := by
  intro p hp
  obtain ⟨ho,hd⟩ := (mem_loss hn).mp hp
  exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (output_data ho).1).2,hd,
    (zero_lt_one.trans (show 1 < N from above hn)).ne'⟩)

theorem stronger (hn : threshold ≤ N) :
    12 * ((gain N).card:ℝ) + 6 * (singleRows N).card + 6 * (unused N).card -
      12 * H N / 10^107 ≤ difference N := by
  have hs := loss_removed hn
  have hu := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans (Exceptions.removed_card hn)
  linarith only [split_exact hn,hu]

/-- Even N has a removed prime (2) which is never lost. -/
theorem two_removed (hn : threshold ≤ N) (he : Even N) :
    2 ∈ Exceptions.removed N ∧ 2 ∉ loss N := by
  have hn0 : 0 < N := zero_lt_one.trans (show 1 < N from above hn)
  have hr : 2 ∈ Exceptions.removed N := mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he.two_dvd,hn0.ne'⟩)
  have h2 : 2 ∉ loss N := by
    intro h
    obtain ⟨ho,hd⟩ := (mem_loss hn).mp h
    obtain ⟨_,_,hv,hmin⟩ := output_data ho
    have hh := hmin 2 (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,Nat.dvd_sub hd (dvd_refl 2),(zero_lt_one.trans hv).ne'⟩)
    have hx := log_lt_log (rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _) hh
    rw [log_rpow (Nat.cast_pos.mpr hn0),Nat.cast_ofNat] at hx
    unfold edge at hx
    linarith only [hx, Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨hr,h2⟩

theorem strict_lower (hn : threshold ≤ N) (he : Even N) :
    12 * ((gain N).card:ℝ) + 6 * (singleRows N).card + 6 * (unused N).card +
      12 - 12 * H N / 10^107 ≤ difference N := by
  have hs := loss_removed hn
  obtain ⟨hr,h2⟩ := two_removed hn he
  have hlt := card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨2,hr,h2⟩)
  have hu : ((loss N).card:ℝ) + 1 ≤ (Exceptions.removed N).card := by
    exact_mod_cast (show (loss N).card + 1 ≤ (Exceptions.removed N).card from hlt)
  linarith only [split_exact hn,hu,Exceptions.removed_card hn]

/-- A survivor in the image must be a double row. -/
theorem single_missed (hn : threshold ≤ N) (hp : p ∈ singleRows N) : p ∉ outputs N := by
  obtain ⟨hv,h1,_⟩ := mem_filter.mp hp
  intro ho
  have hl : p ∈ loss N := mem_sdiff.mpr ⟨ho, fun h =>
    one_ne_zero (h1.symm.trans (mem_filter.mp h).2.1)⟩
  exact (mem_filter.mp (mem_filter.mp hv).1).2.2 ((mem_loss hn).mp hl).2

def rows (N : ℕ) := gain N ∪ singleRows N
def kept (N : ℕ) := rows N \ Exceptions.removed N

theorem row_count (N : ℕ) : (rows N).card = (gain N).card + (singleRows N).card := by
  unfold rows
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ h k =>
    zero_ne_one ((mem_filter.mp (mem_sdiff.mp h).1).2.1.symm.trans (mem_filter.mp k).2.1)

theorem kept_missed (hn : threshold ≤ N) : kept N ⊆ missed N := by
  intro p hp
  obtain ⟨hr,ho⟩ := mem_sdiff.mp hp
  have hdata : p ∈ survivors N ∧ p ∉ outputs N ∧
      ((marksAt N p Y = 0 ∧ p ∉ core N Y) ∨ (marksAt N p Y = 1 ∧ p ∉ wing N Y)) := by
    rcases mem_union.mp hr with h|h
    · obtain ⟨hd,hu⟩ := mem_sdiff.mp h
      exact ⟨(mem_filter.mp hd).1,hu,Or.inl (mem_filter.mp hd).2⟩
    exact ⟨(mem_filter.mp h).1,single_missed hn h,Or.inr (mem_filter.mp h).2⟩
  obtain ⟨hv,hu,hmark⟩ := hdata
  have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
  have hc : p ∈ Base57.clean N := mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨hpr,ho⟩⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpr,?_⟩,hu⟩
  by_contra h
  rcases hmark with ⟨hm,hc'⟩|⟨hm,hw'⟩
  · exact hc' (mem_filter.mpr ⟨mem_filter.mpr ⟨hc,h,by omega⟩,hm⟩)
  exact hw' (mem_filter.mpr ⟨mem_filter.mpr ⟨hc,h,by omega⟩,hm⟩)

open private Article169.C89N06.strict_cut from C89N06

/-- Every bad factorization with large product occurs in the image,
including the diagonal. -/
theorem bad_output (hn : threshold ≤ N) (hp : p ∈ primes N)
    (hbig : Sector.tiny N < ((N-p:ℕ):ℝ)) (hbad : Bad b170 (N-p)) :
    p ∈ outputs N := by
  obtain ⟨r,q,hr,hq,hle,heq,hbad⟩ := hbad
  have hb : 0 ≤ b170 := by norm_num [b170]
  have hg : (1+b170)*edge*log N ≤ b170*log (Sector.tiny N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (D89N06.tiny_log_fine hn) hb)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [edge,b170]) (log_natCast_nonneg N)
  rw [heq,Nat.cast_mul] at hbig
  have hx := Article169.C89N06.strict_cut hn hb hg hr hq hbad hbig
  have hm : r*q ≤ N := heq.symm.trans_le (Nat.sub_le N p)
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans hm
  have hrS : r ∈ A90N09.Coupled.band N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hqn)),hr,hx⟩
  have hqS : q ∈ A90N09.Coupled.band N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hx.trans_le (Nat.cast_le.mpr hle)⟩
  have he : rem N (r,q) = p := by
    change N-r*q = p
    rw [← heq,Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp).1).le]
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hrS,hqS⟩,hm⟩,?_⟩,he⟩
  rw [he]
  exact (mem_filter.mp hp).2

theorem kept_sub (hn : threshold ≤ N) :
    kept N ⊆ (primes N).filter (fun p => Fits b170 (N-p)) := by
  intro p hp
  obtain ⟨ht,hu⟩ := mem_sdiff.mp (kept_missed hn hp)
  obtain ⟨hpr,ht⟩ := mem_filter.mp ht
  have hbig : Sector.tiny N < ((N-p:ℕ):ℝ) := by
    by_contra! h
    exact (mem_sdiff.mp hp).2 (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpr,h⟩)))
  refine mem_filter.mpr ⟨hpr,?_⟩
  rcases ht with h|⟨r,q,hr,hq,hle,heq⟩
  · exact Or.inl h
  exact Or.inr ⟨r,q,hr,hq,hle,heq,le_of_not_gt fun h =>
    hu (bad_output hn hpr hbig ⟨r,q,hr,hq,hle,heq,h⟩)⟩

theorem kept_le (hn : threshold ≤ N) : (kept N).card ≤ D b170 N :=
  card_le_card (kept_sub hn)

theorem count_bound (hn : threshold ≤ N) :
    ((gain N).card:ℝ) + (singleRows N).card ≤ (D b170 N:ℝ) + H N / 10^107 := by
  have hc : (gain N).card + (singleRows N).card ≤ D b170 N + (Exceptions.removed N).card := by
    rw [← row_count,← card_sdiff_add_card_inter (rows N) (Exceptions.removed N)]
    exact Nat.add_le_add (kept_le hn) (card_le_card inter_subset_right)
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_add] at h
  linarith only [h,Exceptions.removed_card hn]


/-- Both orientations are available off the diagonal and outside the small primes. -/
theorem unused_sub (N : ℕ) :
    unused N ⊆ ((univ : Finset Bool) ×ˢ cutPrimes N) ∪
      (({false} : Finset Bool) ×ˢ Q06.diagonal N) := by
  rintro ⟨b,p⟩ h
  obtain ⟨h,hu⟩ := mem_sdiff.mp h
  have ho : p ∈ outputs N := (mem_product.mp h).2
  by_cases hsmall : p ∈ cutPrimes N
  · exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,hsmall⟩)
  have hp := (output_data ho).1
  have hok (q : ℕ) (hq : q ∈ cutPrimes N) : ¬ q ∣ p := by
    intro hd
    have hq' : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2
    exact hsmall ((Nat.prime_dvd_prime_iff_eq hq' (mem_filter.mp hp).2).mp hd ▸ hq)
  obtain ⟨⟨r,s⟩,hx,heq⟩ := mem_image.mp ho
  obtain ⟨hm,hrp⟩ := mem_filter.mp hx
  obtain ⟨ht,hm⟩ := mem_filter.mp hm
  obtain ⟨hr,hs⟩ := mem_product.mp ht
  change r*s ≤ N at hm
  change N-r*s = p at heq
  have orient_ne (u v : ℕ) (ha : u ∈ A90N09.Coupled.band N) (hb : v ∈ A90N09.Coupled.band N)
      (hm : u*v ≤ N) (heq : N-u*v = p) : decide (u ≤ v) ≠ b := by
    intro h
    have he : rem N (u,v) = p := heq
    have hx : (u,v) ∈ charged N := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨ha,hb⟩,hm⟩,?_⟩,?_⟩
      · rw [he]
        exact (mem_filter.mp hp).2
      rw [he]
      exact hok
    exact hu (mem_image.mpr ⟨(u,v),hx,Prod.ext h he⟩)
  have h1 := orient_ne r s hr hs hm heq
  rw [Nat.mul_comm r s] at hm heq
  have h2 := orient_ne s r hs hr hm heq
  cases b with
  | true =>
    simp only [ne_eq,decide_eq_true_eq] at h1 h2
    omega
  | false =>
    have he : r = s := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h|h
      · exact h2 (decide_eq_false h.not_ge)
      exact h1 (decide_eq_false h.not_ge)
    subst s
    exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,
      mem_filter.mpr ⟨hp,r,(mem_filter.mp hr).2.1,by rw [← heq,Nat.sub_sub_self hm]⟩⟩)

theorem unused_bound (hn : threshold ≤ N) :
    ((unused N).card:ℝ) ≤ 3 * H N / 10^150 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hl := log_pos hN
  have ht : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  have hs : cutPrimes N ⊆ Icc 1 ⌊Sector.tiny N⌋₊ := by
    intro q hq
    obtain ⟨hp,hq,_⟩ := mem_filter.mp hq
    have hpos := (mem_filter.mp hp).2.pos
    refine mem_Icc.mpr ⟨hpos,Nat.le_floor ?_⟩
    rw [← log_le_log_iff (Nat.cast_pos.mpr hpos) ht]
    have hh := (div_lt_iff₀ hl).mp hq
    linarith only [hh,D89N06.tiny_log_fine hn,hl]
  have hsc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hsc
  have hsmall := (Nat.cast_le (α:=ℝ) |>.mpr hsc).trans ((Nat.floor_le ht.le).trans
    (Sector.tiny_bound hn))
  have h := (card_le_card (unused_sub N)).trans (card_union_le _ _)
  simp only [card_product,card_univ,Fintype.card_bool,card_singleton,one_mul] at h
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hc
  linarith only [hc,hsmall,C89N06.diagonal hn]

theorem upper (hn : threshold ≤ N) :
    difference N + 6 * (singleRows N).card + 12 * (loss N).card ≤
      12 * (D b170 N:ℝ) + (12/10^107 + 18/10^150) * H N := by
  linarith only [split_exact hn, count_bound hn, unused_bound hn]

/-- Valid rows outside this score, including any valid rows in the image. -/
def outside (N : ℕ) := ((primes N).filter fun p => Fits b170 (N-p)) \ rows N

theorem sharp_count (hn : threshold ≤ N) (he : Even N) :
    ((gain N).card:ℝ) + (singleRows N).card + (loss N).card + 1 + (outside N).card ≤
      (D b170 N:ℝ) + H N / 10^107 := by
  have hsub (p : ℕ) (h : p ∈ rows N) : ¬p ∣ N := by
    have hv : p ∈ survivors N := by
      rcases mem_union.mp h with h|h
      · exact (mem_filter.mp (mem_sdiff.mp h).1).1
      exact (mem_filter.mp h).1
    exact (mem_filter.mp (mem_filter.mp hv).1).2.2
  let A := rows N ∩ Exceptions.removed N
  have hd : Disjoint A (loss N) := disjoint_left.mpr fun p h k =>
    hsub p (mem_inter.mp h).1 ((mem_loss hn).mp k).2
  have hs : A ∪ loss N ⊆ Exceptions.removed N := union_subset inter_subset_right (loss_removed hn)
  obtain ⟨hr,h2⟩ := two_removed hn he
  have h2' : 2 ∉ A ∪ loss N := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hsub 2 (mem_inter.mp h).1 he.two_dvd
    exact h2 h
  have hf := card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨2,hr,h2'⟩)
  rw [card_union_of_disjoint hd] at hf
  let F := (primes N).filter fun p => Fits b170 (N-p)
  have hgood : kept N ⊆ F := kept_sub hn
  have hg : (kept N).card ≤ (F ∩ rows N).card :=
    card_le_card (subset_inter hgood sdiff_subset)
  have hj : (outside N).card + (F ∩ rows N).card = D b170 N :=
    card_sdiff_add_card_inter F (rows N)
  have hk : (kept N).card + A.card = (gain N).card + (singleRows N).card :=
    (card_sdiff_add_card_inter (rows N) (Exceptions.removed N)).trans (row_count N)
  have hu : (gain N).card + (singleRows N).card + (loss N).card + 1 + (outside N).card ≤
      D b170 N + (Exceptions.removed N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hc
  linarith only [hc,Exceptions.removed_card hn]

theorem sharp_upper (hn : threshold ≤ N) (he : Even N) :
    difference N + 6 * (singleRows N).card + 24 * (loss N).card + 12 + 12 * (outside N).card ≤
      12 * (D b170 N:ℝ) + (12/10^107 + 18/10^150) * H N := by
  linarith only [split_exact hn,sharp_count hn he,unused_bound hn]

/-- A strict improvement over the old lower endpoint even for empty gains.
The absolute deduction never exceeds 24. -/
theorem endpoints (hn : threshold ≤ N) (he : Even N) :
    -(12 * H N / 10^107) <
      12 * ((gain N).card:ℝ) + 6 * (singleRows N).card + 6 * (unused N).card -
        min 24 (12 * H N / 10^107 - 12) ∧
    12 * ((gain N).card:ℝ) + 6 * (singleRows N).card + 6 * (unused N).card -
        min 24 (12 * H N / 10^107 - 12) ≤ difference N := by
  constructor
  · linarith only [min_le_right (24:ℝ) (12 * H N / 10^107 - 12),
      Nat.cast_nonneg (α:=ℝ) (gain N).card,Nat.cast_nonneg (α:=ℝ) (singleRows N).card,
      Nat.cast_nonneg (α:=ℝ) (unused N).card]
  rcases le_total (24:ℝ) (12 * H N / 10^107 - 12) with h|h
  · rw [min_eq_left h]
    exact lower hn
  rw [min_eq_right h]
  linarith only [strict_lower hn he]

/-- A failure forces a sparse union of two disjoint, directly countable sets. -/
theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    ((rows N).card:ℝ) + (loss N).card + 1 ≤
      ((3439258:ℝ)/10^12 + 1/10^107) * H N := by
  rcases lt_or_ge ((3439258:ℝ)/10^12 * H N) (D b170 N:ℝ) with h|h
  · exact Or.inl h
  right
  rw [row_count,Nat.cast_add]
  linarith only [h,sharp_count hn he,Nat.cast_nonneg (α:=ℝ) (outside N).card]

#print axioms split_exact
#print axioms mem_loss
#print axioms loss_le_two
#print axioms lower
#print axioms strict_lower
#print axioms kept_le
#print axioms count_bound
#print axioms unused_bound
#print axioms upper
#print axioms sharp_count
#print axioms sharp_upper
#print axioms endpoints
#print axioms alternative
end Article169.A93N07
