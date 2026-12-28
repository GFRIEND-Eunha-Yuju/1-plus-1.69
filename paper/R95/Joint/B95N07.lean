import A95N07
import A95N10
import High95
import Transfer95

/-! Reflection of two-factor payments, including the one-sided boundary. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.B95N07
open Finset Real
open Square94 (part)
open A95N07 (bad good paired escape boundary fixed left right)
open Transfer95 (test sumRow)
open A88N05 (region)
open C86N05 (strip)
open private Article169.A94N20.strip_mass from A94N20
variable {N m : ℕ}

def unordered (N : ℕ) := (good N).image (fun m => min m (N-m))

theorem representatives (hn : threshold ≤ N) :
    (unordered N).card + (left N).card = (good N).card := by
  have sub : right N ⊆ good N := fun _ h => A95N07.paired_good hn (mem_filter.mp h).1
  have hcard : (good N \ right N).card = (unordered N).card := by
    apply card_bij (fun m _ => min m (N-m))
    · exact fun m h => mem_image.mpr ⟨m,(mem_sdiff.mp h).1,rfl⟩
    · intro a ha b hb he
      obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
      obtain ⟨hb,hnb⟩ := mem_sdiff.mp hb
      have pa := (mem_sdiff.mp ha).1
      have pb := (mem_sdiff.mp hb).1
      have ha' := (A95N07.complement hn pa).1
      have hb' := (A95N07.complement hn pb).1
      have na : N-a = b → a ≤ b := by
        intro h
        exact le_of_not_gt fun k => hna (mem_filter.mpr ⟨mem_filter.mpr
          ⟨pa,by rw [h]; exact pb⟩,by omega⟩)
      have nb : N-b = a → b ≤ a := by
        intro h
        exact le_of_not_gt fun k => hnb (mem_filter.mpr ⟨mem_filter.mpr
          ⟨pb,by rw [h]; exact pa⟩,by omega⟩)
      omega
    · intro y hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      by_cases hr : m ∈ right N
      · obtain ⟨hp,hl⟩ := mem_filter.mp hr
        obtain ⟨hh,he⟩ := A95N07.involution hn hp
        exact ⟨N-m,mem_sdiff.mpr ⟨A95N07.paired_good hn hh,fun h => by
          have := (mem_filter.mp h).2
          omega⟩,by rw [he,min_comm]⟩
      exact ⟨m,mem_sdiff.mpr ⟨hm,hr⟩,rfl⟩
  rw [← hcard,A95N07.halves hn]
  exact card_sdiff_add_card_eq_card sub

theorem exact_saving (hn : threshold ≤ N) :
    (part N 2).card + (fixed N).card + (escape N).card =
      (bad N).card + 2 * (unordered N).card := by
  have := representatives hn
  have := A95N07.orbit_count hn
  have := A95N07.count_two hn
  omega

def diag (N : ℕ) : ℕ := if N/2 ∈ part N 2 then 1 else 0

theorem diagonal (hn : threshold ≤ N) (he : Even N) : (fixed N).card = diag N := by
  obtain ⟨k,hk⟩ := he
  have eq : fixed N = if N/2 ∈ part N 2 then {N/2} else ∅ := by
    ext m
    constructor
    · intro h
      obtain ⟨hp,heq⟩ := mem_filter.mp h
      have hm := (mem_filter.mp hp).1
      have := (A95N07.complement hn hm).1
      have e : m = N/2 := by omega
      rw [e] at hm ⊢
      simp [hm]
    · split
      · next ht =>
          intro h
          rw [mem_singleton.mp h]
          have e : N-N/2 = N/2 := by omega
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by rw [e]; exact ht⟩,e⟩
      · simp
  rw [eq]
  unfold diag
  split <;> simp

theorem parity (hn : threshold ≤ N) (he : Even N) :
    (paired N).card % 2 = diag N ∧
    (part N 2).card % 2 = ((bad N).card + diag N + (escape N).card) % 2 := by
  have ht : (escape N).card + (paired N).card = (good N).card :=
    card_sdiff_add_card_eq_card (A95N07.paired_good hn)
  have := A95N07.orbit_count hn
  have := A95N07.count_two hn
  have := diagonal hn he
  have := A95N07.fixed_bound hn
  omega

#print axioms exact_saving
#print axioms parity

theorem diag_mod_four (hn : threshold ≤ N) (he : Even N) (hd : diag N = 1) :
    N % 4 = 2 := by
  have hm : N/2 ∈ part N 2 := by
    by_contra h
    simp [diag,h] at hd
  obtain ⟨r,q,hr,hq,hl,heq,hcut⟩ := A95N07.two_factors hn hm
  have h0 : 0 < (N:ℝ) := zero_lt_one.trans (by exact_mod_cast above hn)
  have h := log_le_log (rpow_pos_of_pos h0 _) hcut
  rw [log_rpow h0] at h
  have hr2 : 2 < r := by
    by_contra! hh
    have hv := log_le_sub_one_of_pos (Nat.cast_pos (α:=ℝ) |>.mpr hr.pos)
    linarith only [h,Grid80.tall hn,hv,show (r:ℝ) ≤ 2 by exact_mod_cast hh]
  have hod : Odd (N/2) := heq.symm ▸ (hr.odd_of_ne_two hr2.ne').mul
    (hq.odd_of_ne_two (hr2.trans hl).ne')
  obtain ⟨k,hk⟩ := hod
  obtain ⟨l,hl⟩ := he
  omega

/-- Two thin prime strips supporting all large one-sided orbits. -/
def strips (N : ℕ) := strip N Transfer95.a (1/6) ∪ strip N 0.41176401384 (699998/1699998)

theorem strip_cost (hn : threshold ≤ N) (he : Even N) {a b : ℝ}
    (ha : Transfer95.a ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    a * (1-b) * (∑ p ∈ strip N a b, sumRow N p) ≤
      8.000000000000000017 * H N * (b-a+1/10^38) + a * Transfer95.E N := by
  have hL := A95N10.logpos hn
  have h0 : 0 < (N:ℝ) := zero_lt_one.trans (by exact_mod_cast above hn)
  have ha0 : 0.087 ≤ a := le_trans (by norm_num [Transfer95.a]) ha
  have hapos : 0 ≤ a := by linarith
  have spec (p : ℕ) (hp : p ∈ strip N a b) :
      Product85.w N < p ∧ p ≤ N ∧
      (∀ q, A90N09.Joint.weight N q ≠ 0 → p.Coprime q) ∧
      (1-b)*log N ≤ log ((N:ℝ)/p) := by
    obtain ⟨h,hl,hu⟩ := mem_filter.mp hp
    obtain ⟨hm,pr⟩ := mem_filter.mp h
    obtain ⟨hw,hc⟩ := A90N09.Joint.Flex.eligible hn pr ((le_div_iff₀ hL).mp (ha.trans hl))
    refine ⟨hw,(mem_range.mp hm).le,hc,?_⟩
    rw [log_div h0.ne' (Nat.cast_pos.mpr pr.pos).ne']
    linarith only [(div_le_iff₀ hL).mp hu]
  have ready : Transfer95.Ready N (strip N a b) := by
    refine ⟨fun p hp => mem_Ioc.mpr ⟨(spec p hp).1,(spec p hp).2.1⟩,
      fun p hp => (spec p hp).2.2.1,fun p hp => ?_⟩
    exact (mul_le_mul_of_nonneg_right (by linarith : Transfer95.a ≤ 1-b) hL.le).trans
      (spec p hp).2.2.2
  have low : (1-b) * (∑ p ∈ strip N a b, sumRow N p) ≤
      ∑ p ∈ strip N a b, Transfer95.f N p * sumRow N p := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hL).mpr (spec p hp).2.2.2)
      (sum_nonneg fun x _ => Transfer95.nn N x)
  have mass : a * (∑ p ∈ strip N a b, 1/(p:ℝ)) ≤ b-a+1/10^38 := by
    rw [mul_sum]
    refine le_trans ?_ (Article169.A94N20.strip_mass hn ha0 hab)
    refine sum_le_sum fun p hp => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (mem_filter.mp hp).2.1 (Nat.cast_nonneg _)
  have hh := mul_le_mul_of_nonneg_left (low.trans (Transfer95.weighted hn he ready)) hapos
  have ht := mul_le_mul_of_nonneg_left mass (show 0 ≤ 8.000000000000000017 * H N by
    have := P13.hpos (above hn)
    positivity)
  linarith only [hh,ht]

def live (N : ℕ) := (region (strips N) (Transfer95.P N) N).filter fun x => test N x = 1
def unused (N : ℕ) := (live N).filter fun x => x.1*x.2 ∉ boundary N

theorem cover (hn : threshold ≤ N) :
    (boundary N).card + (unused N).card ≤ (live N).card := by
  let S := (live N).filter fun x => x.1*x.2 ∈ boundary N
  have sub : boundary N ⊆ S.image (fun x => x.1*x.2) := by
    intro m hm
    obtain ⟨r,q,hr,hq,hl,he,hz⟩ := A95N07.localize hn hm
    have hp := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hm).1).1).1
    obtain ⟨hu,_,_,_,hs⟩ := A95N07.complement hn hp
    have hprod := he.symm.trans_lt hu
    have hqN := (Nat.le_mul_of_pos_left _ hr.pos).trans_lt hprod
    have hpr : r ∈ (range N).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (hl.trans hqN),hr⟩
    have hstrip : r ∈ strips N := by
      rcases hz with hz|hz
      · exact mem_union_left _ (mem_filter.mpr ⟨hpr,hz.1,hz.2⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hpr,hz.1.le,hz.2⟩)
    have hlow : Transfer95.a ≤ A76N09.z N r := by
      rcases hz with hz|hz
      · exact hz.1
      exact le_trans (by norm_num [Transfer95.a]) hz.1.le
    have hqP : q ∈ Transfer95.P N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqN.le),hq,
      ((le_div_iff₀ (A95N10.logpos hn)).mp hlow).trans
        (log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le.mpr hl.le))⟩
    have htest : test N (r,q) = 1 := by
      change GoldbachBelowTwo.Lower170.siftInd (A90N09.Joint.cutPrimes N) (N-r*q) = 1
      rw [← he,GoldbachBelowTwo.Lower170.siftInd,ite_eq_left hs]
    exact mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hstrip,hqP⟩,hprod.le⟩,htest⟩,
        show r*q ∈ boundary N by rwa [← he]⟩,he.symm⟩
  have hc := (card_le_card sub).trans card_image_le
  exact (Nat.add_le_add_right hc _).trans_eq (card_filter_add_card_filter_not
    (s:=live N) (fun x => x.1*x.2 ∈ boundary N))

theorem live_cost (hn : threshold ≤ N) (he : Even N) :
    ((live N).card:ℝ) < 0.0000000000005377844 * H N := by
  have hc : ((live N).card:ℝ) ≤ ∑ p ∈ strips N, sumRow N p := by
    rw [Transfer95.total]
    unfold live
    rw [← sum_boole]
    refine sum_le_sum fun x _ => ?_
    split
    · next h => exact h.ge
    exact Transfer95.nn N x
  have hU : (∑ p ∈ strips N, sumRow N p) ≤
      (∑ p ∈ strip N Transfer95.a (1/6), sumRow N p) +
      ∑ p ∈ strip N 0.41176401384 (699998/1699998), sumRow N p := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun x _ => Transfer95.nn N x)
  have hlo := strip_cost hn he (a:=Transfer95.a) (b:=1/6) le_rfl
    (by norm_num [Transfer95.a]) (by norm_num)
  have hhi := strip_cost hn he (a:=0.41176401384) (b:=699998/1699998)
    (by norm_num [Transfer95.a]) (by norm_num) (by norm_num)
  refine lt_of_le_of_lt (hc.trans hU) ?_
  unfold Transfer95.a Transfer95.E at *
  linarith only [hlo,hhi,P13.hpos (above hn)]

theorem escape_cost (hn : threshold ≤ N) (he : Even N) :
    ((escape N).card:ℝ) + (unused N).card < 0.0000000000005377845 * H N := by
  have h : ((boundary N).card:ℝ) + (unused N).card ≤ (live N).card := by
    exact_mod_cast cover hn
  linarith only [h,A95N07.escape_bound hn,live_cost hn he,P13.hpos (above hn)]

#print axioms diag_mod_four
#print axioms escape_cost

/-- Each orientation takes at most one representative from an unordered pair. -/
def smaller (N : ℕ) (S : Finset ℕ) : ℕ :=
  min (S.filter fun m => m < N-m).card (S.filter fun m => N-m < m).card

theorem smaller_eq (hn : threshold ≤ N) :
    smaller N (good N) = (left N).card + smaller N (escape N) := by
  have h (p : ℕ → Prop) [DecidablePred p] :
      ((good N).filter p).card = ((paired N).filter p).card + ((escape N).filter p).card := by
    have hsub : (paired N).filter p ⊆ (good N).filter p :=
      filter_subset_filter p (A95N07.paired_good hn)
    have hdiff : (good N).filter p \ (paired N).filter p = (escape N).filter p := by
      ext m
      simp only [escape,mem_filter,mem_sdiff]
      tauto
    have hcard := card_sdiff_add_card_eq_card hsub
    rw [hdiff] at hcard
    omega
  unfold smaller
  rw [h,h (fun m => N-m < m)]
  change min ((left N).card + _) ((right N).card + _) = _
  rw [← A95N07.halves hn]
  omega

theorem smaller_exact (hn : threshold ≤ N) (he : Even N) :
    (part N 2).card + 2 * smaller N (escape N) =
      (bad N).card + 2 * smaller N (good N) + diag N + (escape N).card := by
  rw [smaller_eq hn,A95N07.count_two hn,diagonal hn he]
  omega

/-- Only the imbalance of the two orientations costs anything.  Keep all
unused live products from the thin strips as an additional saving. -/
theorem smaller_upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) + 2 * smaller N (escape N) + (unused N).card <
      (bad N).card + 2 * (smaller N (good N):ℝ) + diag N +
        0.0000000000005377845 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (smaller_exact hn he)
  push_cast at h
  linarith only [h,escape_cost hn he]

def refund (N : ℕ) : ℝ := Composite94.credit N / 2 + A95N10.refund N

theorem part_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5185767457606211853398 * H N + refund N <
      (D b170 N:ℝ) + (part N 2).card := by
  have h := A95N10.margin hn he
  rw [show (Icc (2:ℕ) 6).erase 3 = {2,4,5,6} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton] at h
  unfold refund
  linarith only [h,High95.four hn he,High95.five hn he,High95.six hn he,P13.hpos (above hn)]

theorem unordered_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5185767457606211853398 * H N +
      refund N + diag N + (escape N).card <
      (D b170 N:ℝ) + (bad N).card + 2 * (unordered N).card := by
  have h := exact_saving hn
  rw [diagonal hn he] at h
  have h' := congrArg (Nat.cast (R:=ℝ)) h
  push_cast at h'
  linarith only [h',part_margin hn he]

theorem smaller_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5185767457600834008398 * H N +
      refund N + (unused N).card + 2 * smaller N (escape N) <
      (D b170 N:ℝ) + (bad N).card + 2 * smaller N (good N) + diag N := by
  linarith only [part_margin hn he,smaller_upper hn he]

#print axioms smaller_exact
#print axioms smaller_upper
#print axioms unordered_margin
#print axioms smaller_margin

/-- A sieve-free set of products.  Both factors come from the original
geometric ranges. Membership does not test the residue N-m. -/
def products (N : ℕ) : Finset ℕ :=
  ((Extent94.box N ∪ A93N11.shell N).image fun x => x.1*x.2).filter Distinct94.balanced

def strictPairs (N : ℕ) := (products N).filter fun m => m < N-m ∧ N-m ∈ products N

theorem product_info (hn : threshold ≤ N) (h : m ∈ products N) :
    m ≤ N ∧ 1 < m ∧ ¬m.Prime ∧ ∀ p ∈ A90N09.Joint.cutPrimes N, ¬p ∣ m := by
  obtain ⟨hm,hb⟩ := mem_filter.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  have hs : x ∈ region (Annulus94.support N) (Annulus94.support N) N :=
    (mem_union.mp hx).elim (fun h => Composite94.wide_sub hn h)
      (fun h => Composite94.shell_sub hn h)
  obtain ⟨hx,hu⟩ := mem_filter.mp hs
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  refine ⟨hu,?_⟩
  obtain ⟨a,b,pa,pb,_,e,_⟩ := hb
  refine ⟨by rw [e]; exact pa.one_lt.trans_le (Nat.le_mul_of_pos_right _ pb.pos),
    by rw [e]; exact Nat.not_prime_mul pa.ne_one pb.ne_one,?_⟩
  intro p hp hd
  obtain ⟨hp,hlog,_⟩ := mem_filter.mp hp
  have pr := (mem_filter.mp hp).2
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have no (t : ℕ) (ht : t ∈ Annulus94.support N) (h : p ∣ t) : False := by
    obtain ⟨_,pt,ht⟩ := mem_filter.mp ht
    have he := (Nat.prime_dvd_prime_iff_eq pr pt).mp h
    rw [← he] at ht
    have hv := log_lt_log (rpow_pos_of_pos h0 _) ht
    rw [log_rpow h0] at hv
    linarith only [hv,(div_lt_iff₀ (log_pos hN)).mp hlog,log_pos hN]
  exact (pr.dvd_mul.mp hd).elim (no _ hr) (no _ hq)

theorem products_part (hn : threshold ≤ N) (h : m ∈ products N)
    (k : N-m ∈ products N) : m ∈ part N 2 := by
  obtain ⟨hu,hsc⟩ := product_info hn h
  obtain ⟨hk,hb⟩ := mem_filter.mp k
  obtain ⟨x,hx,e⟩ := mem_image.mp hk
  have hx' : A94N19.screened N x := by
    unfold A94N19.screened C86N05.rem
    rw [e,Nat.sub_sub_self hu]
    exact hsc
  have ho : m ∈ Distinct94.outputs N := by
    refine mem_image.mpr ⟨x,?_,by unfold C86N05.rem; rw [e,Nat.sub_sub_self hu]⟩
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hx'⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,hx'⟩))
  obtain ⟨r,q,hr,hq,_,he,hs⟩ := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ho,hb⟩,
    by rw [he]; exact Nat.not_prime_mul hr.ne_one hq.ne_one⟩,?_⟩,
    by rw [he]; exact A95N07.pair_length hr hq⟩
  have hne : r ≠ q := by
    intro eq
    rw [eq] at hs
    exact (rpow_lt_self_of_one_lt (by exact_mod_cast hq.one_lt : (1:ℝ) < q)
      (by norm_num [b170] : b170 < 1)).not_ge hs
  rw [he,Nat.squarefree_iff_nodup_primeFactorsList (Nat.mul_pos hr.pos hq.pos).ne']
  have hp := Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero
  rw [hp.nodup_iff,Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq]
  simp [hne]

theorem paired_iff (hn : threshold ≤ N) :
    m ∈ paired N ↔ m ∈ products N ∧ N-m ∈ products N := by
  have one {t : ℕ} (h : t ∈ paired N) : t ∈ products N := by
    have hg := A95N07.paired_good hn h
    exact mem_filter.mpr ⟨mem_image.mpr ((A95N07.reverse_iff hn hg).mp (mem_filter.mp h).2),
      A95N07.fits_good hn hg⟩
  constructor
  · exact fun h => ⟨one h,one (A95N07.involution hn h).1⟩
  rintro ⟨h,k⟩
  exact mem_filter.mpr ⟨products_part hn h k,products_part hn k
    (by rw [Nat.sub_sub_self (product_info hn h).1]; exact h)⟩

theorem strict_eq (hn : threshold ≤ N) : strictPairs N = left N := by
  ext m
  simp only [strictPairs,left,mem_filter,paired_iff hn]
  tauto

theorem diagonal_iff (hn : threshold ≤ N) (he : Even N) :
    diag N = 1 ↔ N/2 ∈ products N := by
  obtain ⟨k,hk⟩ := he
  have e : N-N/2 = N/2 := by omega
  have h := paired_iff (m:=N/2) hn
  simpa [paired,e,diag] using h

#print axioms strict_eq
#print axioms diagonal_iff

/-- The whole paired cost is a representation count for the unsifted
product set. Each unordered pair of distinct products occurs just once. -/
def pairCost (N : ℕ) : ℕ :=
  2 * (strictPairs N).card + if N/2 ∈ products N then 1 else 0

theorem cost_identity (hn : threshold ≤ N) (he : Even N) :
    (part N 2).card = (bad N).card + pairCost N + (escape N).card := by
  have hd : diag N = if N/2 ∈ products N then 1 else 0 := by
    split
    · next ht => exact (diagonal_iff hn he).mpr ht
    · next ht =>
        have h := mt (diagonal_iff hn he).mp ht
        by_cases hm : N/2 ∈ part N 2
        · exact False.elim (h (by simp [diag,hm]))
        simp [diag,hm]
  unfold pairCost
  rw [strict_eq hn,← hd,A95N07.count_two hn,diagonal hn he]
  omega

theorem pair_cost_upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) + (unused N).card <
      (bad N).card + (pairCost N:ℝ) + 0.0000000000005377845 * H N := by
  rw [cost_identity hn he,Nat.cast_add,Nat.cast_add]
  linarith only [escape_cost hn he]

theorem product_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5185767457600834008398 * H N +
      refund N + (unused N).card <
      (D b170 N:ℝ) + (bad N).card + pairCost N := by
  linarith only [part_margin hn he,pair_cost_upper hn he]

#print axioms paired_iff
#print axioms cost_identity
#print axioms pair_cost_upper
#print axioms product_margin
end Article169.B95N07
