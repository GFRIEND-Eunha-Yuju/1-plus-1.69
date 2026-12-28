import Square94

/-! Switch squarefree two-factor residues back to their complementary product. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A95N07
open Finset Real
open Square94 (part rest)
open Distinct94 (accepted balanced)
open A93N11 (mid outer shell)
open A90N09.Joint (cutPrimes)
open A94N19 (screened tight)
open C86N05 (rem)
open A88N05 (region abovePrimes)
open A90N09.Coupled (band)
open GoldbachBelowTwo.Lower170 (siftInd)
variable {N m a b : ℕ}
open Annulus94 (support)
open A90N09 (edge)
open B90N03 (minusRows)
open private Article169.C89N06.strict_cut from C89N06

def bad (N : ℕ) := (part N 2).filter (Bad b170)
def large (N : ℕ) := (bad N).filter fun (m : ℕ) => Sector.tiny N < (m:ℝ)
def cells (N : ℕ) := (B90N09.box N).filter fun x => x.1*x.2 ∈ large N
def other (N : ℕ) := minusRows N \ cells N

theorem acc (h : m ∈ part N 2) : m ∈ accepted N :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1

theorem pair_length (ha : a.Prime) (hb : b.Prime) :
    (a*b).primeFactorsList.length = 2 := by
  have h := Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero
  simpa [Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb] using h.length_eq

theorem complement (hn : threshold ≤ N) (h : m ∈ part N 2) :
    m < N ∧ balanced (N-m) ∧ (N-m).primeFactorsList.length = 2 ∧
    ¬ (N-m).Prime ∧ ∀ p ∈ cutPrimes N, ¬ p ∣ N-m := by
  have hh := acc h
  obtain ⟨hl,hb,_⟩ := Distinct94.shape hn hh
  refine ⟨hl,hb,?_,?_,?_⟩
  · obtain ⟨r,q,hr,hq,_,he,_⟩ := hb
    rw [he]
    exact pair_length hr hq
  · obtain ⟨r,q,hr,hq,_,he,_⟩ := hb
    rw [he]
    exact Nat.not_prime_mul hr.ne_one hq.ne_one
  obtain ⟨ho,_⟩ := mem_filter.mp hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ho
  have hs : x ∈ region (support N) (support N) N := by
    rcases mem_union.mp hx with h|h
    · exact Composite94.wide_sub hn (Distinct94.W_sub N h)
    exact Composite94.shell_sub hn (Distinct94.T_sub N h)
  obtain ⟨hx,hu⟩ := mem_filter.mp hs
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  unfold rem
  rw [Nat.sub_sub_self hu]
  intro p hp hd
  obtain ⟨hp,hlog,_⟩ := mem_filter.mp hp
  have pr := (mem_filter.mp hp).2
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have no (t : ℕ) (ht : t ∈ support N) (h : p ∣ t) : False := by
    obtain ⟨_,pt,ht⟩ := mem_filter.mp ht
    have he := (Nat.prime_dvd_prime_iff_eq pr pt).mp h
    rw [← he] at ht
    have hv := log_lt_log (rpow_pos_of_pos h0 _) ht
    rw [log_rpow h0] at hv
    linarith only [hv,(div_lt_iff₀ (log_pos hN)).mp hlog,log_pos hN]
  exact (pr.dvd_mul.mp hd).elim (no _ hr) (no _ hq)

theorem tiny_loss (hn : threshold ≤ N) : ((bad N).card:ℝ) ≤ (large N).card + H N / 10^150 := by
  have h : bad N \ large N ⊆ Icc 1 ⌊Sector.tiny N⌋₊ := by
    intro m hm
    obtain ⟨hb,hl⟩ := mem_sdiff.mp hm
    have hu := (mem_filter.mp hb).2
    obtain ⟨r,q,hr,hq,_,he,_⟩ := hu
    exact mem_Icc.mpr ⟨he.symm ▸ Nat.mul_pos hr.pos hq.pos,
      Nat.le_floor (le_of_not_gt fun k => hl (mem_filter.mpr ⟨hb,k⟩))⟩
  have hc := card_le_card h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : 0 < Sector.tiny N := by
    have hN : (1:ℝ) < N := by exact_mod_cast above hn
    have := log_pos hN
    unfold Sector.tiny
    positivity
  have hu := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ((Nat.floor_le ht.le).trans (Sector.tiny_bound hn))
  have hh := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show large N ⊆ bad N from filter_subset _ _))
  rw [Nat.cast_add] at hh
  linarith only [hu,hh]

theorem factor_pair (hn : threshold ≤ N) (hm : m ∈ large N) :
    ∃ r q, r ∈ band N ∧ q ∈ band N ∧ r < q ∧ r*q = m ∧ m ≤ N := by
  obtain ⟨h,ht⟩ := mem_filter.mp hm
  obtain ⟨h,r,q,hr,hq,hle,he,hb⟩ := mem_filter.mp h
  have hu := (complement hn h).1
  have hf := (mem_filter.mp (mem_filter.mp h).1).2
  have hlt : r < q := hle.lt_of_ne fun e => by
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    exact hf r hr (by rw [he,← e])
  have hg : (1+b170)*edge*log N ≤ b170*log (Sector.tiny N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (D89N06.tiny_log_fine hn)
      (by norm_num [b170] : 0 ≤ b170))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [b170,edge]) (log_natCast_nonneg N)
  rw [he,Nat.cast_mul] at ht
  have hx := Article169.C89N06.strict_cut hn (by norm_num [b170]) hg hr hq hb ht
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans (he.symm.trans_le hu.le)
  exact ⟨r,q,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hqn)),hr,hx⟩,
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hx.trans_le (Nat.cast_le.mpr hle)⟩,
    hlt,he.symm,hu.le⟩

theorem cells_sub (hn : threshold ≤ N) : cells N ⊆ minusRows N := by
  intro x hx
  obtain ⟨hb,hm⟩ := mem_filter.mp hx
  have hp := (mem_filter.mp (mem_filter.mp hm).1).1
  obtain ⟨_,_,hl,hc,hs⟩ := complement hn hp
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,fun h => hc (mem_filter.mp h).2⟩,?_,?_⟩
  · unfold B90N03.plus rem
    rw [hl]
    decide
  unfold B90N03.test siftInd
  exact ite_eq_left hs

theorem doubled (hn : threshold ≤ N) : (cells N).card = 2 * (large N).card := by
  let f (x : ℕ × ℕ) := (decide (x.1 < x.2), x.1*x.2)
  have h : (cells N).card = ((univ : Finset Bool) ×ˢ large N).card := by
    apply card_bij (fun x _ => f x)
    · exact fun x hx => mem_product.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
      obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1
      have hp : a*b = c*d := congrArg Prod.snd he
      have hh : decide (a < b) = decide (c < d) := congrArg Prod.fst he
      have ht : a < b ↔ c < d := by simpa using hh
      rcases A92N01.same_product (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
          (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 hp with h|h
      · exact Prod.ext h.1 h.2
      exact Prod.ext (show a = c by omega) (show b = d by omega)
    rintro ⟨k,m⟩ h
    have hm : m ∈ large N := (mem_product.mp h).2
    obtain ⟨r,q,hr,hq,hl,hp,hu⟩ := factor_pair hn hm
    subst m
    cases k
    · refine ⟨(q,r),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq,hr⟩,
        (Nat.mul_comm q r).trans_le hu⟩,?_⟩,?_⟩
      · exact (show q*r ∈ large N by rwa [Nat.mul_comm q r])
      exact Prod.ext (decide_eq_false hl.asymm) (Nat.mul_comm _ _)
    exact ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,hu⟩,hm⟩,
      Prod.ext (decide_eq_true hl) rfl⟩
  simpa using h

theorem conservation (hn : threshold ≤ N) :
    2 * ((large N).card:ℝ) + (other N).card + B90N03.falsePlus N + B90N03.unused N =
      A90N09.refund N edge := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (cells_sub hn))
  rw [doubled hn] at hc
  push_cast at hc
  unfold other B90N03.unused
  rw [B90N03.negative_count]
  linarith only [hc]

open A90N09.Joint (weight payment)

/-- Every reverse orientation pays exactly one. No unused upper payment
on these cells can be taken a second time as a sieve refund. -/
theorem unit_pay (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ cells N) :
    payment N (weight N) x = 1 := by
  obtain ⟨hb,hm⟩ := mem_filter.mp hx
  have hp := (mem_filter.mp (mem_filter.mp hm).1).1
  have hf := (complement hn hp).2.2.2.2
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hmem := (A90N09.Joint.support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hmem,ite_eq_left (Subsingleton.elim _ _),h1]
  intro d hd hne
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hv := (Q10.dvd_sub_iff_modEq (mem_filter.mp hb).2).mpr he.symm
    by_contra hw
    have hs := (A90N09.Joint.support hn hw).2.2.1
    have hdiv := Nat.mem_divisors.mp (T05.coeff_support hw).1
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdiv.1 (Nat.pos_of_ne_zero hdiv.2)).ne'
    have hpr := Nat.minFac_prime hne
    exact hf d.minFac (hs (Nat.mem_primeFactors.mpr ⟨hpr,Nat.minFac_dvd d,hd0⟩))
      (dvd_trans (Nat.minFac_dvd d) hv)
  exact rfl

theorem unspent (hn : threshold ≤ N) :
    (∑ x ∈ B90N03.failed N \ cells N, payment N (weight N) x) + 2 * (large N).card =
      A90N09.refund N edge := by
  have hs : cells N ⊆ B90N03.failed N := (cells_sub hn).trans (filter_subset _ _)
  have h := sum_sdiff (f:=payment N (weight N)) hs
  rw [sum_congr (rfl : cells N = cells N) (fun _ hx => unit_pay hn hx),
    sum_const,nsmul_eq_mul,mul_one,doubled hn,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

/-- What is still reserved on the inner box, apart from the two
orientations already assigned to each large bad residue. -/
def reserve (N : ℕ) : ℝ :=
  (((other N).card:ℝ) + B90N03.falsePlus N + A93N08.rebate N + A94N08.bonus N) / 2

theorem reserve_nn (hn : threshold ≤ N) : 0 ≤ reserve N := by
  have h : 0 ≤ A94N08.bonus N :=
    le_trans (show 0 ≤ Overlap93.rest N from sum_nonneg fun _ _ => le_max_left _ _)
      (A94N08.bonus_ge hn)
  have hf := B90N03.falsePlus_nn N
  unfold reserve A93N08.rebate
  positivity

theorem bad_cap (hn : threshold ≤ N) (he : Even N) :
    ((bad N).card:ℝ) + B b170 N + reserve N < 2.85342240868536930401 * H N := by
  unfold reserve
  linarith only [tiny_loss hn,conservation hn,A94N08.bonus_le hn he,
    A90N09.bad_bound hn he,P13.hpos (above hn)]

theorem bad_margin (hn : threshold ≤ N) (he : Even N) :
    ((bad N).card:ℝ) + reserve N < 2.08685918981132992226 * H N + (D b170 N:ℝ) := by
  have h := Best94.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [bad_cap hn he,h]

def good (N : ℕ) := part N 2 \ bad N
def high (N : ℕ) := ∑ k ∈ Icc 3 6, ((part N k).card:ℝ)

theorem split (hn : threshold ≤ N) :
    ((rest N).card:ℝ) = (good N).card + ((bad N).card:ℝ) + high N := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show bad N ⊆ part N 2 from filter_subset _ _))
  rw [Nat.cast_add] at hc
  unfold good high
  rw [Square94.pieces hn,show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,
    sum_insert (by decide)]
  rw [hc]

/-- A pointwise obstruction with the entire bad part removed. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    4.8599110444653089638898 * H N + Composite94.credit N / 2 + reserve N +
      2 * ((3439258:ℝ)/10^12 * H N - (D b170 N:ℝ)) <
      ((good N).card:ℝ) + high N := by
  have h := Square94.margin hn he
  rw [split hn] at h
  unfold Square94.limit at h
  linarith only [h,bad_margin hn he]


theorem two_factors (hn : threshold ≤ N) (h : m ∈ part N 2) :
    ∃ r q, r.Prime ∧ q.Prime ∧ r < q ∧ m = r*q ∧ Square94.cut N ≤ (r:ℝ) := by
  have h0 := (mem_filter.mp (mem_filter.mp h).1).1
  obtain ⟨_,_,hv⟩ := Distinct94.shape hn (mem_filter.mp h0).1
  obtain ⟨hm,_,hc⟩ := hv.resolve_left (mem_filter.mp h0).2
  have hp := Nat.prod_primeFactorsList (zero_lt_one.trans hm).ne'
  have hl := (mem_filter.mp h).2
  have he : ∃ a b, m.primeFactorsList = [a,b] := by
    cases h1 : m.primeFactorsList with
    | nil => simp [h1] at hl
    | cons a l =>
      cases l with
      | nil => simp [h1] at hl
      | cons b l =>
        simp [h1] at hl
        exact ⟨a,b,by rw [hl]⟩
  obtain ⟨a,b,hab⟩ := he
  have ha : a ∈ m.primeFactorsList := by simp [hab]
  have hb : b ∈ m.primeFactorsList := by simp [hab]
  have pa := Nat.prime_of_mem_primeFactorsList ha
  have pb := Nat.prime_of_mem_primeFactorsList hb
  rw [hab,List.prod_cons,List.prod_singleton] at hp
  have hne : a ≠ b := by
    have hs := (Nat.squarefree_iff_nodup_primeFactorsList (zero_lt_one.trans hm).ne').mp
      (mem_filter.mp (mem_filter.mp h).1).2
    simpa [hab] using hs
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨a,b,pa,pb,h,hp.symm,hc _ ha⟩
  exact ⟨b,a,pb,pa,h,hp.symm.trans (Nat.mul_comm _ _),hc _ hb⟩

theorem fits_good (hn : threshold ≤ N) (h : m ∈ good N) : balanced m := by
  obtain ⟨hm,hb⟩ := mem_sdiff.mp h
  obtain ⟨r,q,hr,hq,hl,he,_⟩ := two_factors hn hm
  exact ⟨r,q,hr,hq,hl.le,he,le_of_not_gt fun hx =>
    hb (mem_filter.mpr ⟨hm,r,q,hr,hq,hl.le,he,hx⟩)⟩

theorem square_complement (hn : threshold ≤ N) (h : m ∈ part N 2) :
    Squarefree (N-m) := by
  obtain ⟨r,q,hr,hq,hl,he,hs⟩ := (complement hn h).2.1
  have hne : r ≠ q := by
    intro e
    rw [e] at hs
    exact (rpow_lt_self_of_one_lt (by exact_mod_cast hq.one_lt : (1:ℝ) < q)
      (by norm_num [b170] : b170 < 1)).not_ge hs
  rw [he,Nat.squarefree_iff_nodup_primeFactorsList (Nat.mul_pos hr.pos hq.pos).ne']
  have hp := Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero
  rw [hp.nodup_iff,Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq]
  simp [hne]

def paired (N : ℕ) := (part N 2).filter fun m => N-m ∈ part N 2
def escape (N : ℕ) := good N \ paired N
def left (N : ℕ) := (paired N).filter fun m => m < N-m
def right (N : ℕ) := (paired N).filter fun m => N-m < m
def fixed (N : ℕ) := (paired N).filter fun m => N-m = m

theorem reverse_iff (hn : threshold ≤ N) (h : m ∈ good N) :
    N-m ∈ part N 2 ↔ ∃ x ∈ Extent94.box N ∪ shell N, x.1*x.2 = m := by
  obtain ⟨hm,_⟩ := mem_sdiff.mp h
  obtain ⟨hl,hb,hlen,hc,hs⟩ := complement hn hm
  constructor
  · intro hp
    obtain ⟨ho,_⟩ := mem_filter.mp (acc hp)
    obtain ⟨x,hx,he⟩ := mem_image.mp ho
    have hr : x ∈ Extent94.box N ∪ shell N :=
      (mem_union.mp hx).elim (fun h => mem_union_left _ (Distinct94.W_sub N h))
        (fun h => mem_union_right _ (Distinct94.T_sub N h))
    obtain ⟨_,_,_,_,_,hu,hprod,_⟩ := Distinct94.ordered hn hx
    unfold rem at he
    exact ⟨x,hr,by omega⟩
  rintro ⟨x,hx,hprod⟩
  have he : rem N x = N-m := by unfold rem; rw [hprod]
  have hpos : 1 < N-m := by
    obtain ⟨r,q,hr,hq,_,he,_⟩ := hb
    rw [he]
    exact hr.one_lt.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hsc : screened N x := by unfold screened; rw [he]; exact ⟨hpos,hc,hs⟩
  have ho : N-m ∈ Distinct94.outputs N := by
    refine mem_image.mpr ⟨x,?_,he⟩
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hsc⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,hsc⟩))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨ho,by rw [Nat.sub_sub_self hl.le]; exact fits_good hn h⟩,hc⟩,square_complement hn hm⟩,hlen⟩

theorem involution (hn : threshold ≤ N) (h : m ∈ paired N) :
    N-m ∈ paired N ∧ N-(N-m) = m := by
  obtain ⟨hm,hu⟩ := mem_filter.mp h
  have he := Nat.sub_sub_self (complement hn hm).1.le
  exact ⟨mem_filter.mpr ⟨hu,he.symm ▸ hm⟩,he⟩

theorem paired_good (hn : threshold ≤ N) : paired N ⊆ good N := by
  intro m h
  obtain ⟨hm,hu⟩ := mem_filter.mp h
  have hb := (complement hn hu).2.1
  rw [Nat.sub_sub_self (complement hn hm).1.le] at hb
  exact mem_sdiff.mpr ⟨hm,fun h =>
    P01.disjoint b170 m ⟨Or.inr hb,(mem_filter.mp h).2⟩⟩

theorem separate (hn : threshold ≤ N) : Disjoint (paired N) (bad N) :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp (paired_good hn h)).2

theorem fixed_bound (hn : threshold ≤ N) : (fixed N).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨hb,hf⟩ := mem_filter.mp hb
  have hu := (involution hn ha).2
  have hv := (involution hn hb).2
  have h0 := (complement hn (mem_filter.mp ha).1).1
  have h1 := (complement hn (mem_filter.mp hb).1).1
  omega

theorem halves (hn : threshold ≤ N) : (left N).card = (right N).card := by
  apply card_bij (fun m _ => N-m)
  · intro m hm
    obtain ⟨hp,hl⟩ := mem_filter.mp hm
    obtain ⟨h,hx⟩ := involution hn hp
    exact mem_filter.mpr ⟨h,by rw [hx]; exact hl⟩
  · intro a ha b hb he
    have hu := (involution hn (mem_filter.mp ha).1).2
    have hv := (involution hn (mem_filter.mp hb).1).2
    exact hu.symm.trans ((congrArg (fun t => N-t) he).trans hv)
  intro m hm
  obtain ⟨hp,hl⟩ := mem_filter.mp hm
  obtain ⟨h,hx⟩ := involution hn hp
  exact ⟨N-m,mem_filter.mpr ⟨h,by rw [hx]; exact hl⟩,hx⟩

theorem orbit_count (hn : threshold ≤ N) :
    (good N).card = 2 * (left N).card + (fixed N).card + (escape N).card := by
  have hu : (paired N).filter (fun m => ¬ m < N-m) = right N ∪ fixed N := by
    ext m
    simp only [right,fixed,mem_filter,mem_union]
    rw [← and_or_left,not_lt,le_iff_lt_or_eq]
  have hd : Disjoint (right N) (fixed N) :=
    disjoint_left.mpr fun m h k => (mem_filter.mp h).2.ne (mem_filter.mp k).2
  have hc := card_filter_add_card_filter_not (s:=paired N) (fun m => m < N-m)
  rw [hu,card_union_of_disjoint hd,← halves hn] at hc
  have hg := card_sdiff_add_card_eq_card (paired_good hn)
  unfold escape left
  unfold left at hc
  omega

theorem count_two (hn : threshold ≤ N) :
    (part N 2).card = (bad N).card + 2 * (left N).card + (fixed N).card + (escape N).card := by
  have h : (good N).card + (bad N).card = (part N 2).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [orbit_count hn] at h
  omega

theorem forced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      (((bad N).card:ℝ) + reserve N < 2.08686262906932992226 * H N ∧
       4.85991104446530896388 * H N + Composite94.credit N / 2 + reserve N <
         2 * ((left N).card:ℝ) + (escape N).card + high N) := by
  rcases lt_or_ge ((3439258:ℝ)/10^12 * H N) (D b170 N:ℝ) with h|h
  · exact Or.inl h
  right
  constructor
  · linarith only [h,bad_margin hn he]
  have ho := congrArg (Nat.cast (R:=ℝ)) (orbit_count hn)
  push_cast at ho
  have hf : ((fixed N).card:ℝ) ≤ 1 := by exact_mod_cast fixed_bound hn
  linarith only [ho,hf,h,obstruction hn he,A92N20.four_small hn,P13.hpos (above hn)]


/-- Away from small m the only unpaired balanced residues occur in
the two thin boundary intervals in the smaller prime exponent. -/
def boundary (N : ℕ) := (escape N).filter fun m : ℕ => Sector.tiny N < (m:ℝ)

theorem localize (hn : threshold ≤ N) (hm : m ∈ boundary N) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r*q ∧
      (A76N09.z N r ∈ Set.Icc (0.16666666666666666666:ℝ) (1/6) ∨
       A76N09.z N r ∈ Set.Ioc (0.41176401384:ℝ) (699998/1699998)) := by
  obtain ⟨hm,ht⟩ := mem_filter.mp hm
  obtain ⟨hg,hp⟩ := mem_sdiff.mp hm
  obtain ⟨hu,hbad⟩ := mem_sdiff.mp hg
  obtain ⟨r,q,hr,hq,hl,he,hcut⟩ := two_factors hn hu
  refine ⟨r,q,hr,hq,hl,he,?_⟩
  have hx := (complement hn hu).1
  have hprod := he.symm.trans_le hx.le
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans hprod
  have hrn := hl.le.trans hqn
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hR : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.pos
  have hQ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have hc : (0.16666666666666666666:ℝ) ≤ A76N09.z N r := by
    have h := log_le_log (rpow_pos_of_pos h0 _) hcut
    rw [log_rpow h0] at h
    exact (le_div_iff₀ hL).mpr h
  rcases le_or_gt (A76N09.z N r) (1/6) with h|h
  · exact .inl (⟨hc,h⟩)
  right
  have hfit : (r:ℝ) ≤ (q:ℝ)^b170 := le_of_not_gt fun k =>
    hbad (mem_filter.mpr ⟨hu,r,q,hr,hq,hl.le,he,k⟩)
  have hupper : A76N09.z N r ≤ 699998/1699998 := by
    have hh := log_le_log hR hfit
    rw [log_rpow hQ] at hh
    have hv := log_le_log (mul_pos hR hQ) (by exact_mod_cast hprod : (r:ℝ)*q ≤ N)
    rw [log_mul hR.ne' hQ.ne'] at hv
    unfold b170 at hh
    apply (div_le_iff₀ hL).mpr
    linarith only [hh,hv]
  refine ⟨?_,hupper⟩
  have enter (t : ℝ) (ht : t < A76N09.z N r) : (N:ℝ)^t < r := by
    rw [← log_lt_log_iff (rpow_pos_of_pos h0 _) hR,log_rpow h0]
    exact (lt_div_iff₀ hL).mp ht
  by_contra! hmid
  apply hp
  refine mem_filter.mpr ⟨hu,(reverse_iff hn hg).mpr ⟨(r,q),?_,he.symm⟩⟩
  rcases le_or_gt (A76N09.z N r) 0.41175 with hsmall|hlarge
  · have hb : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
    rw [he,Nat.cast_mul] at ht
    have ht' := log_lt_log hb ht
    rw [log_mul hR.ne' hQ.ne'] at ht'
    have hqbig : (N:ℝ)^(0.58824:ℝ) < q := by
      rw [← log_lt_log_iff (rpow_pos_of_pos h0 _) hQ,log_rpow h0]
      linarith only [ht',(div_le_iff₀ hL).mp hsmall,D89N06.tiny_log_fine hn,hL]
    have hrs : r ∈ Annulus94.small N := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hrn),hr,enter _ h⟩,hsmall⟩
    have hqs : q ∈ Annulus94.tall N := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hqbig⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hrs,hqs⟩,hprod⟩)
  have hrs : r ∈ outer N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hrn),hr,enter _ hlarge⟩
  have hqs : q ∈ outer N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,(enter _ hlarge).trans (Nat.cast_lt.mpr hl)⟩
  refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hrs,hqs⟩,hprod⟩,?_⟩)
  intro k
  have hrm : r ∈ mid N := (mem_product.mp (mem_filter.mp k).1).1
  have hi := log_lt_log (rpow_pos_of_pos h0 _) (mem_filter.mp hrm).2.2
  rw [log_rpow h0] at hi
  exact hmid.not_gt ((lt_div_iff₀ hL).mpr hi)

theorem escape_bound (hn : threshold ≤ N) :
    ((escape N).card:ℝ) ≤ (boundary N).card + H N / 10^150 := by
  have h : escape N \ boundary N ⊆ Icc 1 ⌊Sector.tiny N⌋₊ := by
    intro m hm
    obtain ⟨hg,hl⟩ := mem_sdiff.mp hm
    obtain ⟨r,q,hr,hq,_,he,_⟩ := fits_good hn (mem_sdiff.mp hg).1
    exact mem_Icc.mpr ⟨he.symm ▸ Nat.mul_pos hr.pos hq.pos,
      Nat.le_floor (le_of_not_gt fun k => hl (mem_filter.mpr ⟨hg,k⟩))⟩
  have hc := card_le_card h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : 0 < Sector.tiny N := by
    have hN : (1:ℝ) < N := by exact_mod_cast above hn
    have := log_pos hN
    unfold Sector.tiny
    positivity
  have hu := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ((Nat.floor_le ht.le).trans (Sector.tiny_bound hn))
  have hh := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show boundary N ⊆ escape N from filter_subset _ _))
  rw [Nat.cast_add] at hh
  linarith only [hu,hh]

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    4.85991104446530896388 * H N + Composite94.credit N / 2 + reserve N +
       2 * ((3439258:ℝ)/10^12 * H N - (D b170 N:ℝ)) <
       2 * ((left N).card:ℝ) + (boundary N).card + high N := by
  have ho := congrArg (Nat.cast (R:=ℝ)) (orbit_count hn)
  push_cast at ho
  have hf : ((fixed N).card:ℝ) ≤ 1 := by exact_mod_cast fixed_bound hn
  linarith only [ho,hf,escape_bound hn,obstruction hn he,A92N20.four_small hn,P13.hpos (above hn)]

#print axioms doubled
#print axioms conservation
#print axioms unspent
#print axioms reserve_nn
#print axioms bad_cap
#print axioms bad_margin
#print axioms obstruction
#print axioms reverse_iff
#print axioms involution
#print axioms separate
#print axioms count_two
#print axioms forced
#print axioms localize
#print axioms escape_bound
#print axioms reduced
end Article169.A95N07
