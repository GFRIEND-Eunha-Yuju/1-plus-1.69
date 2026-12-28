import Pooled92
import A92N20

/-! R93.10. Count the actual prime-mass fibers by their prime remainder. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A93N10
open Finset Real
open A90N13 (badRows high leftover high_sub)
open B90N09 (good primeMass rough)
open A90N09.Coupled (band)
open A90N09.Joint (z)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N p r q : ℕ}

def live (N : ℕ) := (good N).filter fun x ↦ rough N x = 1
def rows (N : ℕ) := (live N).image (rem N)
def fitsRows (N : ℕ) := (primes N).filter fun p ↦ Fits b170 (N-p)
def hits (N : ℕ) := rows N ∩ fitsRows N
def singles (N : ℕ) := rows N ∩ leftover N
def lost (N : ℕ) := high N \ rows N

theorem mass_card (N : ℕ) : primeMass N = ((live N).card : ℝ) := by
  rw [live, ← sum_boole]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold rough siftInd
  split <;> norm_num

theorem facts (h : (r,q) ∈ live N) :
    r ∈ band N ∧ q ∈ band N ∧ r*q ≤ N ∧ (N-r*q).Prime := by
  obtain ⟨hx,hp⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  exact ⟨(mem_product.mp hx).1,(mem_product.mp hx).2,hm,hp⟩

theorem flip (h : (r,q) ∈ live N) : (q,r) ∈ live N := by
  obtain ⟨hr,hq,hm,hp⟩ := facts h
  have hv := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq,hr⟩,?_⟩,?_⟩,?_⟩
  · change q*r ≤ N
    rwa [Nat.mul_comm]
  · change (N-q*r).Prime
    rwa [Nat.mul_comm]
  · simpa only [rough,rem,Nat.mul_comm q r] using hv

theorem sorted (h : p ∈ rows N) : ∃ r q, (r,q) ∈ live N ∧ r ≤ q ∧ N-r*q = p := by
  obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp h
  rcases le_total r q with hl|hl
  · exact ⟨r,q,hx,hl,rfl⟩
  exact ⟨q,r,flip hx,hl,by simp only [rem,Nat.mul_comm q r]⟩

theorem square_left (N : ℕ) : Q06.diagonal N ⊆ leftover N := by
  intro p hp
  obtain ⟨hp,r,hr,he⟩ := mem_filter.mp hp
  have hx : (r:ℝ)^b170 < r := rpow_lt_self_of_one_lt
    (by exact_mod_cast hr.one_lt) (by norm_num [b170])
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,r,r,hr,hr,le_rfl,he,hx⟩,?_⟩
  intro h
  obtain ⟨⟨a,b⟩,hx,he'⟩ := mem_image.mp h
  obtain ⟨hx,hab⟩ := mem_filter.mp hx
  obtain ⟨hx,_,hu,_⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  change a < b at hab
  change a*b < N at hu
  change N-a*b = p at he'
  have eq : a*b = r*r := by omega
  rcases A92N01.same_product (mem_filter.mp ha).2 (mem_filter.mp hb).2 hr hr eq with e|e <;>
    omega

theorem left_iff (hn : threshold ≤ N) (h : (r,q) ∈ live N) (hl : r ≤ q) :
    N-r*q ∈ leftover N ↔ r = q := by
  obtain ⟨hr,hq,hu,hp⟩ := facts h
  have pr : r.Prime := (mem_filter.mp hr).2.1
  have pq : q.Prime := (mem_filter.mp hq).2.1
  have ht := Nat.mul_pos pr.pos pq.pos
  have hm := hp.pos
  constructor
  · intro hh
    by_contra hne
    obtain ⟨hb,hout⟩ := mem_sdiff.mp hh
    obtain ⟨_,a,b,ha,hb,hab,he,hbad⟩ := mem_filter.mp hb
    rw [Nat.sub_sub_self hu] at he
    have eq := A92N01.same_product pr pq ha hb he
    have era : r = a := by omega
    have eqb : q = b := by omega
    subst a b
    have hqn := lt_of_le_of_lt (Nat.le_mul_of_pos_left q pr.pos) (show r*q < N by omega)
    exact hout (mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hl.trans_lt hqn),pr⟩,
        mem_filter.mpr ⟨mem_range.mpr hqn,pq⟩⟩,hl,show r*q < N by omega,hp,hbad,
          A92N20.band_log hn hr⟩,lt_of_le_of_ne hl hne⟩,rfl⟩)
  · intro eq
    subst q
    exact square_left N (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (show N-r*r < N by omega),hp⟩,r,pr,Nat.sub_sub_self hu⟩)

theorem singles_eq (hn : threshold ≤ N) : singles N = rows N ∩ Q06.diagonal N := by
  refine Subset.antisymm ?_ (inter_subset_inter_left (square_left N))
  intro p hp
  obtain ⟨h,hl⟩ := mem_inter.mp hp
  obtain ⟨r,q,hx,hr,rfl⟩ := sorted h
  have e := (left_iff hn hx hr).mp hl
  subst q
  obtain ⟨ha,_,hu,_⟩ := facts hx
  exact mem_inter.mpr ⟨h,mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hl).1).1,
    r,(mem_filter.mp ha).2.1,Nat.sub_sub_self hu⟩⟩

#print axioms singles_eq

theorem same {a b : ℕ} (hx : (r,q) ∈ live N) (hy : (a,b) ∈ live N)
    (e : N-r*q = N-a*b) : (r = a ∧ q = b) ∨ (r = b ∧ q = a) := by
  obtain ⟨hr,hq,hu,_⟩ := facts hx
  obtain ⟨ha,hb,hv,_⟩ := facts hy
  exact A92N01.same_product (mem_filter.mp hr).2.1 (mem_filter.mp hq).2.1
    (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1 (by omega)

/-- The increasing orientation covers all rows. The decreasing orientation
    covers exactly the rows outside the leftover. -/
theorem fibers (hn : threshold ≤ N) :
    (live N).card + (singles N).card = 2 * (rows N).card := by
  have ha : ((live N).filter fun x ↦ x.1 ≤ x.2).card = (rows N).card := by
    apply card_bij (fun x _ ↦ rem N x)
    · exact fun x hx ↦ mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩
    · rintro ⟨r,q⟩ hx ⟨a,b⟩ hy e
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      obtain ⟨hy,hk⟩ := mem_filter.mp hy
      change r ≤ q at hl
      change a ≤ b at hk
      have := same hx hy e
      exact Prod.ext (show r = a by omega) (show q = b by omega)
    intro p hp
    obtain ⟨r,q,hx,hl,e⟩ := sorted hp
    exact ⟨(r,q),mem_filter.mpr ⟨hx,hl⟩,e⟩
  have hb : ((live N).filter fun x ↦ ¬ x.1 ≤ x.2).card = (rows N \ leftover N).card := by
    apply card_bij (fun x _ ↦ rem N x)
    · rintro ⟨r,q⟩ hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      change ¬ r ≤ q at hl
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(r,q),hx,rfl⟩,?_⟩
      change N-r*q ∉ leftover N
      rw [Nat.mul_comm r q,left_iff hn (flip hx) (by omega)]
      omega
    · rintro ⟨r,q⟩ hx ⟨a,b⟩ hy e
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      obtain ⟨hy,hk⟩ := mem_filter.mp hy
      change ¬ r ≤ q at hl
      change ¬ a ≤ b at hk
      have := same hx hy e
      exact Prod.ext (show r = a by omega) (show q = b by omega)
    intro p hp
    obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
    obtain ⟨r,q,hx,hl,rfl⟩ := sorted hp
    rw [left_iff hn hx hl] at ho
    exact ⟨(q,r),mem_filter.mpr ⟨flip hx,show ¬ q ≤ r by omega⟩,
      by simp only [rem,Nat.mul_comm q r]⟩
  have h := card_filter_add_card_filter_not (s := live N) (fun x ↦ x.1 ≤ x.2)
  rw [ha,hb] at h
  unfold singles
  have := card_sdiff_add_card_inter (rows N) (leftover N)
  omega

theorem hits_eq (N : ℕ) : hits N = rows N \ badRows N := by
  ext p
  constructor
  · intro h
    obtain ⟨hr,hf⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨hr,fun hb ↦ P01.disjoint b170 (N-p)
      ⟨(mem_filter.mp hf).2,(mem_filter.mp hb).2⟩⟩
  intro h
  obtain ⟨hr,hb⟩ := mem_sdiff.mp h
  obtain ⟨r,q,hx,hl,rfl⟩ := sorted hr
  obtain ⟨ha,hc,hu,hp⟩ := facts hx
  have pr := (mem_filter.mp ha).2.1
  have pq := (mem_filter.mp hc).2.1
  have ht := Nat.mul_pos pr.pos pq.pos
  have hm : N-r*q ∈ primes N :=
    mem_filter.mpr ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩
  refine mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hm,Or.inr
    ⟨r,q,pr,pq,hl,Nat.sub_sub_self hu,le_of_not_gt fun hbad ↦ ?_⟩⟩⟩
  exact hb (mem_filter.mpr ⟨hm,r,q,pr,pq,hl,Nat.sub_sub_self hu,hbad⟩)

theorem hit_bound (hn : threshold ≤ N) (he : Even N) :
    (hits N).card ≤ D b170 N ∧ ((hits N).card:ℝ) ≤ 6.41e-21 * H N := by
  refine ⟨card_le_card (show hits N ⊆ fitsRows N from inter_subset_right),?_⟩
  have hs : hits N ⊆ (A92N01.boundary N).image (rem N) := by
    intro p hp
    rw [hits_eq] at hp
    obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
    obtain ⟨r,q,hx,hl,rfl⟩ := sorted hp
    obtain ⟨hr,hq,hu,hp⟩ := facts hx
    exact (mem_union.mp (A92N01.classify hn hr hq hl hu hp)).resolve_left hout
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans
    (A92N01.boundary_cap hn he)

theorem pieces (N : ℕ) :
    (rows N).card + (lost N).card =
      (hits N).card + (singles N).card + OffDiagonal.count N := by
  have e : (rows N ∩ badRows N) \ high N = singles N := by
    ext p
    simp only [singles,leftover,mem_inter,mem_sdiff,and_assoc]
  have f : (rows N ∩ badRows N) ∩ high N = high N ∩ rows N := by
    ext p
    simp only [mem_inter]
    exact ⟨fun h ↦ ⟨h.2,h.1.1⟩,fun h ↦ ⟨⟨h.2,high_sub N h.1⟩,h.1⟩⟩
  have h := card_sdiff_add_card_inter (rows N ∩ badRows N) (high N)
  rw [e,f] at h
  rw [hits_eq,← A90N13.high_card]
  unfold lost
  have := card_sdiff_add_card_inter (rows N) (badRows N)
  have hh := card_sdiff_add_card_inter (high N) (rows N)
  omega

theorem exact_mass (hn : threshold ≤ N) :
    primeMass N + 2 * (lost N).card =
    2 * (OffDiagonal.count N:ℝ) + 2 * (hits N).card + (singles N).card := by
  rw [mass_card]
  exact_mod_cast (show (live N).card + 2 * (lost N).card =
    2 * OffDiagonal.count N + 2 * (hits N).card + (singles N).card by
      have := pieces N
      have hf := fibers hn
      omega)

#print axioms exact_mass
#print axioms hit_bound

open A90N09 (edge)

/-- Power cutoff dictated by the actual strict log test in Q02.pairs. -/
def power (N : ℕ) (a : ℝ) : ℝ := (N:ℝ) ^ (a * (1+b170) / b170)
def tailRows (N : ℕ) (a : ℝ) :=
  (primes N).filter fun p ↦ ((N-p:ℕ):ℝ) ≤ power N a

theorem power_cut (hn : threshold ≤ N) {a : ℝ} (hr : r.Prime) (hq : q.Prime)
    (hb : (q:ℝ)^b170 < r) (hu : power N a < (r:ℝ)*q) :
    a * log N < log r := by
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.pos
  have ht : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have h1 := log_lt_log (rpow_pos_of_pos ht _) hb
  have h2 := log_lt_log (rpow_pos_of_pos hN _) hu
  rw [log_rpow ht] at h1
  rw [log_rpow hN,log_mul hp.ne' ht.ne'] at h2
  unfold b170 at h1 h2
  linarith only [h1,h2]

theorem tail_card (N : ℕ) (a : ℝ) : ((tailRows N a).card:ℝ) ≤ power N a := by
  have h : (tailRows N a).card ≤ (Icc 1 ⌊power N a⌋₊).card := by
    apply card_le_card_of_injOn (fun p ↦ N-p)
    · intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      have h := mem_range.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨show 1 ≤ N-p by omega,Nat.le_floor hu⟩
    intro p hp q hq e
    have ha := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
    have hb := mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1
    change N-p = N-q at e
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by unfold power; positivity))

/-- The same two exceptional sets pay for all missing bad rows, including squares. -/
theorem missing_power (hn : threshold ≤ N) :
    badRows N \ rows N ⊆ tailRows N edge ∪ Icc 1 (z N) := by
  intro p hp
  obtain ⟨h,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,q,hr,hq,hl,he,hbad⟩ := mem_filter.mp h
  have pr := (mem_filter.mp hp).2
  by_cases ht : ((N-p:ℕ):ℝ) ≤ power N edge
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,ht⟩)
  by_cases hz : p ≤ z N
  · exact mem_union_right _ (mem_Icc.mpr ⟨pr.pos,hz⟩)
  have hb := lt_of_not_ge ht
  rw [he,Nat.cast_mul] at hb
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have hc : (N:ℝ)^edge < r := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr hr.pos),log_rpow hN]
    exact power_cut hn hr hq hbad hb
  have hu : r*q ≤ N := he.symm.trans_le (Nat.sub_le _ _)
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans hu
  have hrS : r ∈ band N :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hl.trans hqn)),hr,hc⟩
  have hqS : q ∈ band N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hc.trans_le (Nat.cast_le.mpr hl)⟩
  have e : rem N (r,q) = p := by
    change N-r*q = p
    rw [← he,Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp).1).le]
  apply False.elim
  apply hout
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hrS,hqS⟩,hu⟩,?_⟩,?_⟩,e⟩
  · rwa [e]
  unfold rough siftInd
  rw [e]
  refine ite_eq_left ?_
  intro t ht hd
  apply hz
  rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ t ht) pr).mp hd]
  exact Nat.le_floor (S10.small_lt_z hn ht).le

theorem missing_sub (hn : threshold ≤ N) :
    badRows N \ rows N ⊆ Q18.u N ∪ Icc 1 (z N) := by
  refine Subset.trans (missing_power hn) (union_subset_union ?_ (Subset.refl _))
  intro p hp
  obtain ⟨hp,hu⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,hu.trans ?_⟩
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  unfold power
  rw [← log_le_log_iff (by positivity) ht,log_rpow hN]
  exact (mul_le_mul_of_nonneg_right (by norm_num [edge,b170]) (log_natCast_nonneg N)).trans
    (D89N06.tiny_log_fine hn)

theorem z_small (hn : threshold ≤ N) : (z N:ℝ) ≤ H N / 10^150 := by
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  unfold z Core53.z
  refine (Nat.floor_le (by positivity)).trans (le_trans ?_ (Sector.tiny_bound hn))
  rw [← log_le_log_iff (by positivity) ht,log_rpow hN]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg N)).trans
    (D89N06.tiny_log_fine hn)

theorem count_loss (N : ℕ) :
    (badRows N \ rows N).card + (singles N).card = (leftover N).card + (lost N).card := by
  have hh := card_sdiff_add_card_inter (rows N) (badRows N)
  have hb := card_sdiff_add_card_inter (badRows N) (rows N)
  rw [inter_comm (badRows N)] at hb
  have hs := A90N13.bad_split N
  change (leftover N).card + OffDiagonal.count N = (badRows N).card at hs
  have hp := pieces N
  rw [hits_eq] at hp
  omega

theorem loss (hn : threshold ≤ N) :
    ((leftover N).card:ℝ) + (lost N).card ≤ (singles N).card + 2 * (H N / 10^150) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (missing_sub hn)).trans (card_union_le _ _))
  rw [Nat.cast_add,Nat.card_Icc,Nat.add_sub_cancel] at h
  have e := congrArg (Nat.cast (R:=ℝ)) (count_loss N)
  rw [Nat.cast_add,Nat.cast_add] at e
  linarith only [h,e,Q18.card_u_le hn,z_small hn]

theorem leftover_bound (hn : threshold ≤ N) :
    ((leftover N).card:ℝ) ≤ 2 * (H N / 10^150) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (A92N20.leftover_sub hn)).trans (card_union_le _ _))
  rw [Nat.cast_add] at h
  linarith only [h,Q18.card_u_le hn,C89N06.diagonal hn]

theorem lost_bound (hn : threshold ≤ N) :
    ((lost N).card:ℝ) ≤ 2 * (H N / 10^150) := by
  have h : ((singles N).card:ℝ) ≤ (leftover N).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  linarith only [loss hn,h]

#print axioms loss
#print axioms leftover_bound
#print axioms lost_bound

/-- This quantity is exactly the deficit of the bad count after removing hits
    from half the mass. An observed square pays half instead of a full unit. -/
def defect (N : ℕ) : ℝ :=
  ((leftover N).card:ℝ) + (lost N).card - ((singles N).card:ℝ)/2

theorem defect_bounds (hn : threshold ≤ N) :
    ((leftover N).card:ℝ)/2 ≤ defect N ∧ defect N ≤ 2.5e-150 * H N := by
  have h : ((singles N).card:ℝ) ≤ (leftover N).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  have h' : ((singles N).card:ℝ) ≤ (Q06.diagonal N).card := by
    rw [singles_eq hn]
    exact Nat.cast_le.mpr (card_le_card inter_subset_right)
  unfold defect
  constructor
  · linarith only [h,Nat.cast_nonneg (α:=ℝ) (lost N).card]
  linarith only [loss hn,h',C89N06.diagonal hn]

theorem bad_exact (hn : threshold ≤ N) :
    (B b170 N:ℝ) + (hits N).card = primeMass N / 2 + defect N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at h
  unfold defect
  linarith only [h,exact_mass hn]

open Budget64 (edgeFee price)
open Pooled92 (estimate room)
open Sift Angle Tables Pricing

theorem edge_exact (hn : threshold ≤ N) :
    edgeFee N = estimate N + (defect N - (hits N).card) / H N := by
  unfold edgeFee estimate defect
  rw [Frontier92.evaluate hn]
  rw [show (OffDiagonal.count N:ℝ) = primeMass N / 2 + (lost N).card -
      (hits N).card - ((singles N).card:ℝ)/2 by linarith only [exact_mass hn]]
  ring

theorem edge_bound (hn : threshold ≤ N) :
    estimate N + (((leftover N).card:ℝ)/2 - (hits N).card) / H N ≤ edgeFee N ∧
    edgeFee N ≤ estimate N + 2.5e-150 - ((hits N).card:ℝ) / H N := by
  have hp := P13.hpos (above hn)
  rw [edge_exact hn,sub_div,sub_div,← add_sub_assoc,← add_sub_assoc]
  obtain ⟨hl,hu⟩ := defect_bounds hn
  constructor
  · linarith only [div_le_div_of_nonneg_right hl hp.le]
  linarith only [(div_le_iff₀ hp).mpr hu]

theorem edge_upper (hn : threshold ≤ N) (he : Even N) :
    edgeFee N + price + (((hits N).card:ℝ) + ((singles N).card:ℝ)/2 +
      A92N01.failedCount N / 2) / H N ≤ 2.8534224086853693035 + 2e-150 := by
  have hp := P13.hpos (above hn)
  unfold edgeFee
  rw [sub_add_cancel,← add_div,div_le_iff₀ hp]
  linarith only [exact_mass hn,A92N01.partition hn,B90N09.mass_bound hn he,lost_bound hn]

#print axioms edge_exact
#print axioms edge_bound
#print axioms edge_upper

/-- Unconditional margin with the exact overlap and all missing rows charged once. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Pooled92.cap N - Top.total N) / 18 + (hits N).card +
      (2.5e-100 * H N - defect N) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hx : (R - 18 * Pooled92.fee N) * H N < Budget64.S N := by
    rw [← lt_div_iff₀ hp]
    have hs := (Pooled92.rows hn he).2
    unfold Budget64.rowFee at hs
    linarith only [hs]
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (le_refl (edgeFee N)))
  have heq : edgeFee N * H N = estimate N * H N + defect N - (hits N).card := by
    rw [edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  unfold Pooled92.cap room
  linarith only [ht,hx,hu,heq,Ledger65.balance hn false,hp]

theorem margin_explicit (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Pooled92.cap N - Top.total N) / 18 + (hits N).card +
      (2.5e-100 - 2.5e-150) * H N < (D b170 N:ℝ) := by
  linarith only [margin hn he,(defect_bounds hn).2]

theorem gap_identity (hn : threshold ≤ N) :
    (D b170 N:ℝ) - (hits N).card =
      (D12 N:ℝ) - primeMass N / 2 - defect N := by
  rw [P01.split b170,Nat.cast_add]
  linarith only [bad_exact hn]

#print axioms margin
#print axioms margin_explicit
#print axioms gap_identity

theorem tail_sub (hn : threshold ≤ N) :
    leftover N \ Q06.diagonal N ⊆ tailRows N 0.41175 := by
  intro p hp
  obtain ⟨hp,hd⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,q,hr,hq,hl,e,hb⟩ := mem_filter.mp hp
  have hlt : r < q := hl.lt_of_ne fun h ↦
    hd (mem_filter.mpr ⟨hp,r,hr,by rw [e,h]⟩)
  refine mem_filter.mpr ⟨hp,le_of_not_gt fun ht ↦ ?_⟩
  rw [e,Nat.cast_mul] at ht
  have hc := power_cut hn hr hq hb ht
  have hpn := mem_range.mp (mem_filter.mp hp).1
  have hpos := (mem_filter.mp hp).2.pos
  have hu : r*q < N := by omega
  have hqn := lt_of_le_of_lt (Nat.le_mul_of_pos_left q hr.pos) hu
  have he : N-r*q = p := by omega
  apply hout
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hl.trans_lt hqn),hr⟩,
      mem_filter.mpr ⟨mem_range.mpr hqn,hq⟩⟩,hl,hu,?_,hb,hc⟩,hlt⟩,he⟩
  change (N-r*q).Prime
  rw [he]
  exact (mem_filter.mp hp).2

theorem leftover_power (hn : threshold ≤ N) :
    ((leftover N).card:ℝ) ≤ (Q06.diagonal N).card + power N 0.41175 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (tail_sub hn))
  have e := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (square_left N))
  rw [Nat.cast_add] at e
  linarith only [e,h,tail_card N 0.41175]

theorem leftover_explicit (hn : threshold ≤ N) :
    ((leftover N).card:ℝ) ≤ (Nat.sqrt N:ℝ) + (N:ℝ)^(0.999965966331332376:ℝ) := by
  refine (leftover_power hn).trans (add_le_add (Nat.cast_le.mpr (Q06.card_le_sqrt N)) ?_)
  exact rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by have := above hn; omega)) (by norm_num [b170])

#print axioms leftover_power
#print axioms leftover_explicit

theorem defect_power (hn : threshold ≤ N) :
    defect N ≤ power N edge + (z N:ℝ) + ((singles N).card:ℝ)/2 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (missing_power hn)).trans (card_union_le _ _))
  rw [Nat.cast_add,Nat.card_Icc,Nat.add_sub_cancel] at h
  have e := congrArg (Nat.cast (R:=ℝ)) (count_loss N)
  rw [Nat.cast_add,Nat.cast_add] at e
  unfold defect
  linarith only [h,e,tail_card N edge]

#print axioms defect_power

/-- The part of D outside the prime-mass support has an explicit signed lower bound. -/
theorem outside_margin (hn : threshold ≤ N) (he : Even N) :
    (0.766485823662994572551 - 2.5e-150) * H N + Best92.reserve N +
      B90N05.paid N A90N18.Y / 2 + ((B90N16.spare N).card:ℝ) <
    ((fitsRows N \ rows N).card:ℝ) + primeMass N / 2 := by
  have h := card_sdiff_add_card_inter (fitsRows N) (rows N)
  rw [inter_comm] at h
  change (fitsRows N \ rows N).card + (hits N).card = D b170 N at h
  have hc := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at hc
  linarith only [hc,Margin92.balance hn he,bad_exact hn,(defect_bounds hn).2]

/-- Exact remaining inequality after partitioning the prime remainders. -/
theorem target_iff (hn : threshold ≤ N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ↔
    primeMass N / 2 + defect N + (3439258:ℝ)/10^12 * H N <
      (D12 N:ℝ) + (hits N).card := by
  constructor <;> intro h <;> linarith only [gap_identity hn,h]

#print axioms outside_margin
#print axioms target_iff
end Article169.A93N10
