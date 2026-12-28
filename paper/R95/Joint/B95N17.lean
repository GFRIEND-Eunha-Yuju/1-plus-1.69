import High95
import A95N10

/-! Removing collisions from the two-factor remainder at the original threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.B95N17
open Finset Real
open Square94 (part cut)
variable {N m p : ℕ}

open Distinct94 (accepted balanced)
open private Article169.D89N06.log_cut_fine from D89N06

def large (N : ℕ) := N.primeFactors.filter fun (p : ℕ) ↦ (N:ℝ)^(1/6:ℝ) < p
def bad (N : ℕ) := (part N 2).filter fun m ↦ 1 < m.gcd N
def good (N : ℕ) := (part N 2).filter fun m ↦ m.Coprime N

theorem large_card (hn : threshold ≤ N) : (large N).card ≤ 5 := by
  have hn0 : 0 < N := Nat.zero_lt_of_lt (above hn)
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn0
  have ht : 0 < log N := by linarith only [Grid80.tall hn]
  have hv := dvd_trans (prod_dvd_prod_of_subset (large N) N.primeFactors
    (fun p : ℕ => p) (filter_subset _ _)) (Nat.prod_primeFactors_dvd N)
  have hpos (p : ℕ) (h : p ∈ large N) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos
  have hh : (∑ p ∈ large N, log p) ≤ log N := by
    rw [← Real.log_prod (f:=fun p : ℕ => (p:ℝ)) (fun p h => (hpos p h).ne')]
    apply log_le_log (prod_pos hpos)
    have hv' := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd hn0 hv)
    rw [Nat.cast_prod] at hv'
    exact hv'
  by_contra! h
  have h6 : (6:ℝ) ≤ (large N).card := by exact_mod_cast (show 6 ≤ (large N).card by omega)
  have hu : ∑ _p ∈ large N, (1/6:ℝ)*log N < ∑ p ∈ large N, log p := by
    apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
    intro p hp'
    rw [← log_rpow hp]
    exact log_lt_log (by positivity) (mem_filter.mp hp').2
  rw [sum_const,nsmul_eq_mul] at hu
  linarith only [hh,hu,mul_le_mul_of_nonneg_right h6 ht.le]

theorem right_large (hn : threshold ≤ N) (ha : m ∈ accepted N)
    (hp : p.Prime) (hd : p ∣ N-m) : (N:ℝ)^(1/6:ℝ) < p := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have hr : x ∈ A88N05.region (Annulus94.support N) (Annulus94.support N) N := by
    rcases mem_union.mp hx with h|h
    · exact Composite94.wide_sub hn (Distinct94.W_sub N h)
    exact Composite94.shell_sub hn (Distinct94.T_sub N h)
  obtain ⟨h,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,ht⟩ := mem_product.mp h
  unfold C86N05.rem at hd
  rw [Nat.sub_sub_self hu] at hd
  have each {t : ℕ} (h : t ∈ Annulus94.support N) (hd : p ∣ t) : (N:ℝ)^(1/6:ℝ) < p := by
    obtain ⟨_,pt,hc⟩ := mem_filter.mp h
    rw [(Nat.prime_dvd_prime_iff_eq hp pt).mp hd]
    exact hc
  exact (hp.dvd_mul.mp hd).elim (each hs) (each ht)

theorem shared_dvd (hm : m ≤ N) (h1 : p ∣ m) (h2 : p ∣ N-m) : p ∣ N := by
  simpa only [Nat.sub_add_cancel hm] using dvd_add h2 h1

theorem shared_iff (hn : threshold ≤ N) (hm : m ∈ part N 2) :
    m ∈ bad N ↔ ∃ p ∈ large N, p ∣ m ∧ p ∣ N-m := by
  have ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  obtain ⟨hl,hu,_⟩ := Switch95.data (k:=1) hn hm
  have h0 := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans hl)
  constructor
  · intro h
    have h1 := (mem_filter.mp h).2
    have hc : ¬m.Coprime N := by rw [Nat.coprime_iff_gcd_eq_one]; omega
    obtain ⟨p,hp,hd,hn'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hr := Nat.dvd_sub hn' hd
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hn',by omega⟩,
      right_large hn ha hp hr⟩,hd,hr⟩
  rintro ⟨p,hp,hd,hr⟩
  have pr := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  have hne := Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,hd,shared_dvd hu.le hd hr⟩
  rw [Nat.coprime_iff_gcd_eq_one] at hne
  exact mem_filter.mpr ⟨hm,by omega⟩

theorem union_bound (hn : threshold ≤ N) :
    ((bad N).card:ℝ) ≤ ∑ p ∈ large N, (N:ℝ)/p := by
  let s (p : ℕ) := (range N).filter fun e ↦ p ∣ e+1
  have data {m : ℕ} (hm : m ∈ bad N) := Switch95.data (k:=1) hn (mem_filter.mp hm).1
  have h : (bad N).card ≤ ((large N).biUnion s).card := by
    apply card_le_card_of_injOn (fun m ↦ m-1)
    · intro m hm
      obtain ⟨hp,hl,_⟩ := data hm
      obtain ⟨p,hy,hd,_⟩ := (shared_iff hn (mem_filter.mp hm).1).mp hm
      exact mem_biUnion.mpr ⟨p,hy,mem_filter.mpr ⟨mem_range.mpr (show m-1 < N by omega),
        by rw [Nat.sub_add_cancel hp.le]; exact hd⟩⟩
    intro m hm n hn' h
    have ha := (data hm).1
    have hb := (data hn').1
    change m-1 = n-1 at h
    omega
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h.trans card_biUnion_le)
  rw [Nat.cast_sum] at hu
  refine hu.trans (sum_le_sum fun p _ ↦ ?_)
  unfold s
  rw [Nat.card_multiples]
  exact Nat.cast_div_le

theorem power_bound (hn : threshold ≤ N) :
    ((bad N).card:ℝ) ≤ 5*(N:ℝ)/(N:ℝ)^(1/6:ℝ) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  refine (union_bound hn).trans (le_trans (b:=∑ _p ∈ large N, (N:ℝ)/(N:ℝ)^(1/6:ℝ)) ?_ ?_)
  · exact sum_le_sum fun p h => div_le_div_of_nonneg_left hp.le (by positivity)
      (mem_filter.mp h).2.le
  rw [sum_const,nsmul_eq_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast large_card hn) (by positivity)

#print axioms power_bound

theorem bad_log (hn : threshold ≤ N) :
    ((bad N).card:ℝ) ≤ H N / 10^150 / log N := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have ht : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  rw [le_div_iff₀ hl]
  refine (mul_le_mul_of_nonneg_right (power_bound hn) hl.le).trans
    (le_trans ?_ (Sector.tiny_bound hn))
  rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) hl.ne',
    log_div (by positivity) (by positivity),log_mul (by norm_num) hN.ne',log_rpow hN]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5), Grid80.tall hn,
    D89N06.tiny_log_fine hn,Article169.D89N06.log_cut_fine (K15.huge hn),
    log_le_log hl (le_add_of_nonneg_left zero_le_one : log N ≤ 1 + log N)]

theorem bad_tiny (hn : threshold ≤ N) :
    ((bad N).card:ℝ) ≤ H N / 10^150 :=
  (bad_log hn).trans (div_le_self (div_nonneg (P13.hpos (above hn)).le (by norm_num))
    (by linarith only [Grid80.tall hn]))

theorem split (hn : threshold ≤ N) :
    (part N 2).card = (good N).card + (bad N).card := by
  have hb : bad N = (part N 2).filter fun m ↦ ¬m.Coprime N := by
    ext m
    simp only [bad,mem_filter,Nat.coprime_iff_gcd_eq_one]
    by_cases hm : m ∈ part N 2
    · have h := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans (Switch95.data (k:=1) hn hm).1)
      simp only [hm,true_and]
      omega
    simp [hm]
  rw [hb,good]
  exact (card_filter_add_card_filter_not _).symm

#print axioms large_card
#print axioms right_large
#print axioms shared_iff
#print axioms bad_log
#print axioms split

/-- Each prime pair is ordered once. No order between the two pairs is imposed. -/
def Four (N a b r q : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ r.Prime ∧ q.Prime ∧ a < b ∧ r < q ∧
  [a,b,r,q].Nodup ∧ a*b + r*q = N ∧ cut N ≤ a ∧ (N:ℝ)^(1/6:ℝ) < r ∧
  (r:ℝ) ≤ (q:ℝ)^b170

theorem shape (hn : threshold ≤ N) (hm : m ∈ good N) :
    ∃ a b r q : ℕ, Four N a b r q ∧ m = a*b ∧ N-m = r*q := by
  obtain ⟨hpart,hcop⟩ := mem_filter.mp hm
  obtain ⟨h1,hu,hs,_⟩ := Switch95.data (k:=1) hn hpart
  obtain ⟨hr,h2⟩ := mem_filter.mp hpart
  obtain ⟨ha,hp⟩ := mem_filter.mp (mem_filter.mp hr).1
  obtain ⟨_,hbal,hsh⟩ := Distinct94.shape hn ha
  obtain ⟨r,q,pr,pq,hrq,he,hcut⟩ := hbal
  obtain ⟨a,b,hlist⟩ := List.length_eq_two.mp h2
  have hl : a ≤ b := by
    have h := (Nat.primeFactorsList_sorted m).pairwise
    rw [hlist] at h
    exact (List.pairwise_cons.mp h).1 b (by simp)
  have h0 : m ≠ 0 := by omega
  rw [Nat.squarefree_iff_nodup_primeFactorsList h0,hlist] at hs
  have hab : a < b := lt_of_le_of_ne hl (by simpa using hs)
  have ma : a ∈ m.primeFactorsList := by simp [hlist]
  have mb : b ∈ m.primeFactorsList := by simp [hlist]
  obtain ⟨pa,da⟩ := (Nat.mem_primeFactorsList h0).mp ma
  obtain ⟨pb,db⟩ := (Nat.mem_primeFactorsList h0).mp mb
  have eq := Nat.prod_primeFactorsList h0
  rw [hlist] at eq
  simp only [List.prod_cons,List.prod_nil,mul_one] at eq
  have hr' : r ∣ N-m := he.symm ▸ dvd_mul_right _ _
  have hq' : q ∣ N-m := he.symm ▸ dvd_mul_left _ _
  have hq1 : (1:ℝ) < q := by exact_mod_cast pq.one_lt
  have hrq' : r < q := by
    have h := hcut.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hq1
      (by norm_num [b170] : b170 < 1))
    rw [rpow_one] at h
    exact_mod_cast h
  have dis {p t : ℕ} (pp : p.Prime) (hd : p ∣ m) (ht : t ∣ N-m) : p ≠ t := by
    rintro rfl
    exact (pp.coprime_iff_not_dvd.mp (hcop.of_dvd_left hd)) (shared_dvd hu.le hd ht)
  refine ⟨a,b,r,q,⟨pa,pb,pr,pq,hab,hrq',?_,?_,
    (hsh.resolve_left hp).2.2 _ ma,right_large hn ha pr hr',hcut⟩,eq.symm,he⟩
  · simp [hab.ne,hrq'.ne,dis pa da hr',dis pa da hq',dis pb db hr',dis pb db hq']
  · rw [eq,← he,Nat.add_sub_of_le hu.le]

theorem coprime_both (hn : threshold ≤ N) (hm : m ∈ good N) :
    m.Coprime (N-m) ∧ (N-m).Coprime N := by
  have hu := (Switch95.data (k:=1) hn (mem_filter.mp hm).1).2.1
  have hc := (mem_filter.mp hm).2
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_sub_self_right hu.le]
    exact hc.gcd_eq_one
  by_contra h
  obtain ⟨p,hp,hd,hN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left
    ((Nat.dvd_sub_iff_right hu.le hN).mp hd))) hN

#print axioms shape
#print axioms coprime_both

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)
def left (x : Quad) := x.1.1 * x.1.2

/-- A sieve-independent superset. The ordering is internal to each prime pair. -/
def quads (N : ℕ) :=
  (((range N ×ˢ range N) ×ˢ (range N ×ˢ range N))).filter fun x =>
    Four N x.1.1 x.1.2 x.2.1 x.2.2

/-- The exact population with the original output restriction retained. -/
def actual (N : ℕ) := (quads N).filter fun x => left x ∈ Distinct94.outputs N

theorem mem_quads {a b r q : ℕ} (h : Four N a b r q) :
    ((a,b),(r,q)) ∈ quads N := by
  have hf := h
  obtain ⟨pa,pb,pr,pq,_,_,_,hs,_⟩ := h
  have h1 := Nat.mul_pos pa.pos pb.pos
  have h2 := Nat.mul_pos pr.pos pq.pos
  have hab : a*b < N := by omega
  have hrq : r*q < N := by omega
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr ((Nat.le_mul_of_pos_right a pb.pos).trans_lt hab),
     mem_range.mpr ((Nat.le_mul_of_pos_left b pa.pos).trans_lt hab)⟩,
    mem_product.mpr ⟨mem_range.mpr ((Nat.le_mul_of_pos_right r pq.pos).trans_lt hrq),
     mem_range.mpr ((Nat.le_mul_of_pos_left q pr.pos).trans_lt hrq)⟩⟩,hf⟩

theorem unique (N : ℕ) : Set.InjOn left (quads N : Set Quad) := by
  rintro ⟨⟨a,b⟩,r,q⟩ hx ⟨⟨c,d⟩,s,t⟩ hy he
  have h : Four N a b r q := (mem_filter.mp hx).2
  have h' : Four N c d s t := (mem_filter.mp hy).2
  obtain ⟨pa,pb,pr,pq,hab,hrq,_,hs,_⟩ := h
  obtain ⟨pc,pd,ps,pt,hcd,hst,_,hs',_⟩ := h'
  change a*b = c*d at he
  have he' : r*q = s*t := by omega
  obtain ⟨rfl,rfl⟩ := (A92N01.same_product pa pb pc pd he).resolve_right (by rintro ⟨h,k⟩; omega)
  obtain ⟨rfl,rfl⟩ := (A92N01.same_product pr pq ps pt he').resolve_right (by rintro ⟨h,k⟩; omega)
  rfl

theorem of_four {a b r q : ℕ} (hf : Four N a b r q)
    (ho : a*b ∈ Distinct94.outputs N) : a*b ∈ good N := by
  obtain ⟨pa,pb,pr,pq,hab,hrq,hd,hs,_,_,hcut⟩ := hf
  have he : N-a*b = r*q := by omega
  have ha : a*b ∈ accepted N :=
    mem_filter.mpr ⟨ho,⟨r,q,pr,pq,hrq.le,he,hcut⟩⟩
  have hlist : [a,b].Perm (a*b).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp) (by
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact pa
      · exact pb)
  have h2 : (a*b).primeFactorsList.length = 2 := hlist.length_eq.symm
  have hsf : Squarefree (a*b) := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (Nat.mul_ne_zero pa.ne_zero pb.ne_zero)]
    exact hlist.nodup_iff.mp (by simp [hab.ne])
  have hnp : ¬ (a*b).Prime := by
    intro hp
    rw [Nat.primeFactorsList_prime hp] at h2
    simp at h2
  have hcop : (a*b).Coprime N := by
    by_contra h
    obtain ⟨p,pp,hm,hN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have ht := Nat.dvd_sub hN hm
    rw [he] at ht
    have h1 : p = a ∨ p = b := by
      simpa only [Nat.prime_dvd_prime_iff_eq pp pa,Nat.prime_dvd_prime_iff_eq pp pb] using
        (pp.dvd_mul.mp hm)
    have h2' : p = r ∨ p = q := by
      simpa only [Nat.prime_dvd_prime_iff_eq pp pr,Nat.prime_dvd_prime_iff_eq pp pq] using
        (pp.dvd_mul.mp ht)
    simp at hd
    rcases h1 with h|h <;> rcases h2' with k|k <;> omega
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hnp⟩,hsf⟩,h2⟩,hcop⟩

theorem image (hn : threshold ≤ N) :
    (actual N).image left = good N := by
  ext m
  constructor
  · intro hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,ho⟩ := mem_filter.mp hx
    exact of_four (mem_filter.mp hx).2 ho
  intro hm
  obtain ⟨a,b,r,q,h,e,_⟩ := shape hn hm
  have ha : m ∈ accepted N :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1
  refine mem_image.mpr ⟨((a,b),(r,q)),mem_filter.mpr ⟨mem_quads h,?_⟩,e.symm⟩
  change a*b ∈ Distinct94.outputs N
  rw [← e]
  exact (mem_filter.mp ha).1

theorem exact_count (hn : threshold ≤ N) :
    (part N 2).card = (actual N).card + (bad N).card := by
  have hs : actual N ⊆ quads N := filter_subset _ _
  rw [split hn,← image hn,card_image_of_injOn ((unique N).mono hs)]

#print axioms mem_quads
#print axioms unique
#print axioms of_four
#print axioms image
#print axioms exact_count

/-- Keep the part-three refund and both contributions to the composite credit.
The rounding below covers the sixth part and the shared-prime loss. -/
def limit (N : ℕ) : ℝ :=
  0.518576745760621185349799999999 * H N + Composite94.credit N / 2 + A95N10.refund N

private theorem before (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + limit N + H N / 10^150 <
      (D b170 N:ℝ) + (part N 2).card := by
  have h := A95N10.margin hn he
  rw [show (Icc 2 6 : Finset ℕ).erase 3 = {2,4,5,6} by decide] at h
  norm_num [Finset.sum_insert] at h
  unfold limit
  linarith only [h,High95.four hn he,High95.five hn he,High95.six hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + limit N < (D b170 N:ℝ) + (good N).card := by
  have h := before hn he
  rw [split hn,Nat.cast_add] at h
  linarith only [h,bad_tiny hn]

theorem actual_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + limit N < (D b170 N:ℝ) + (actual N).card := by
  have h := before hn he
  rw [exact_count hn,Nat.cast_add] at h
  linarith only [h,bad_tiny hn]

theorem four_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + limit N < (D b170 N:ℝ) + (quads N).card := by
  have hs : actual N ⊆ quads N := filter_subset _ _
  exact (actual_margin hn he).trans_le (add_le_add le_rfl (Nat.cast_le.mpr (card_le_card hs)))

theorem forced (hn : threshold ≤ N) (he : Even N) :
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
      limit N < ((actual N).card:ℝ) ∧ ((actual N).card:ℝ) ≤ (quads N).card := by
  intro hd
  have hs : actual N ⊆ quads N := filter_subset _ _
  exact ⟨by linarith only [hd,actual_margin hn he],Nat.cast_le.mpr (card_le_card hs)⟩

#print axioms shared_dvd
#print axioms bad_tiny
#print axioms margin
#print axioms actual_margin
#print axioms four_margin
#print axioms forced

/-- Directly reusable comparison with no debit for ordering either pair. -/
theorem localized (hn : threshold ≤ N) :
    ((actual N).card:ℝ) ≤ (part N 2).card ∧
    ((part N 2).card:ℝ) ≤ (actual N).card + H N / 10^150 / log N ∧
    ((part N 2).card:ℝ) ≤ (quads N).card + H N / 10^150 / log N := by
  have hs : actual N ⊆ quads N := filter_subset _ _
  rw [exact_count hn,Nat.cast_add]
  exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),add_le_add le_rfl (bad_log hn),
    add_le_add (Nat.cast_le.mpr (card_le_card hs)) (bad_log hn)⟩

/-- Each individual prime of either product avoids N. -/
theorem avoids (hn : threshold ≤ N) (hm : m ∈ good N) (hp : p.Prime)
    (hd : p ∣ m ∨ p ∣ N-m) : ¬p ∣ N := by
  rcases hd with h|h
  · exact hp.coprime_iff_not_dvd.mp ((mem_filter.mp hm).2.of_dvd_left h)
  · exact hp.coprime_iff_not_dvd.mp ((coprime_both hn hm).2.of_dvd_left h)

theorem point (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) ≤ limit N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  intro hu
  linarith only [actual_margin hn he,hu]

#print axioms union_bound
#print axioms localized
#print axioms avoids
#print axioms point
end Article169.B95N17
