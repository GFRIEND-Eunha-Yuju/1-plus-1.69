import High95
import A95N07
import A95N10

/-! A two-sided second moment for the two-prime part.
The two coordinates are the least prime factors of m and N-m.
The exceptional common factor divides N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.B95N16
open Real Finset
open Square94 (part)
open C86N05 (strip)
open A95N10 (d logpos)
open V04 (size)
variable {N m n p q : ℕ} {x : ℕ × ℕ}

def grid (N : ℕ) := strip N d 0.5 ×ˢ strip N d 0.411765
def key (N m : ℕ) := (m.minFac,(N-m).minFac)
def shared (N : ℕ) := (part N 2).filter fun m ↦ m.minFac = (N-m).minFac
def regular (N : ℕ) := part N 2 \ shared N

private theorem least (hp : p.Prime) (hq : q.Prime) (h : p ≤ q) :
    (p*q).minFac = p := by
  have ht := Nat.minFac_prime (show p*q ≠ 1 from
    (one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le).ne')
  rcases ht.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h'|h'
  · exact (Nat.prime_dvd_prime_iff_eq ht hp).mp h'
  exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
    (h.trans ((Nat.prime_dvd_prime_iff_eq ht hq).mp h').ge)

private theorem log_bound (hn : threshold ≤ N) {t : ℝ} (hp : p.Prime) (hq : q.Prime)
    (hu : p*q ≤ N) (hl : d * log N ≤ log p)
    (ht : log p ≤ t * log N) : p ∈ strip N d t := by
  have h : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (h.trans_le hu),hp⟩,
    (le_div_iff₀ (logpos hn)).mpr hl,(div_le_iff₀ (logpos hn)).mpr ht⟩

theorem locate (hn : threshold ≤ N) (hm : m ∈ part N 2) : key N m ∈ grid N := by
  obtain ⟨p,q,hp,hq,hlt,hmul,hcut⟩ := A95N07.two_factors hn hm
  obtain ⟨hu,⟨r,s,hr,hs,hrs,eq,hb⟩,_⟩ := A95N07.complement hn hm
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have prodLog {i j : ℕ} (hi : i.Prime) (hj : j.Prime) (h : i*j ≤ N) :
      log i + log j ≤ log N := by
    rw [← log_mul (Nat.cast_pos.mpr hi.pos).ne' (Nat.cast_pos.mpr hj.pos).ne',← Nat.cast_mul]
    exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hi.pos hj.pos)) (Nat.cast_le.mpr h)
  have hpq := hmul.ge.trans hu.le
  have hrs' := eq.ge.trans (Nat.sub_le N m)
  refine mem_product.mpr ⟨?_,?_⟩
  · change m.minFac ∈ strip N d 0.5
    rw [hmul,least hp hq hlt.le]
    have hv := log_le_log (rpow_pos_of_pos hn' _) hcut
    rw [log_rpow hn'] at hv
    apply log_bound hn hp hq hpq hv
    linarith only [prodLog hp hq hpq,log_le_log (Nat.cast_pos.mpr hp.pos)
      (Nat.cast_le (α:=ℝ) |>.mpr hlt.le)]
  · change (N-m).minFac ∈ strip N d 0.411765
    have low : d * log N ≤ log r := by
      have ha := A95N07.acc hm
      obtain ⟨y,hy,he⟩ := mem_image.mp (mem_filter.mp ha).1
      have hy' : y ∈ A88N05.region (Annulus94.support N) (Annulus94.support N) N := by
        rcases mem_union.mp hy with h|h
        · exact Composite94.wide_sub hn (Distinct94.W_sub N h)
        exact Composite94.shell_sub hn (Distinct94.T_sub N h)
      obtain ⟨ht,hz⟩ := mem_filter.mp hy'
      obtain ⟨ha,hb⟩ := mem_product.mp ht
      have ey : r*s = y.1*y.2 := by
        change N-y.1*y.2 = m at he
        omega
      have hr' : r ∈ Annulus94.support N := by
        have hv : r ∣ y.1*y.2 := ey ▸ dvd_mul_right r s
        rcases hr.dvd_mul.mp hv with h|h
        · rwa [(Nat.prime_dvd_prime_iff_eq hr (mem_filter.mp ha).2.1).mp h]
        rwa [(Nat.prime_dvd_prime_iff_eq hr (mem_filter.mp hb).2.1).mp h]
      have h := log_lt_log (rpow_pos_of_pos hn' _) (mem_filter.mp hr').2.2
      rw [log_rpow hn'] at h
      unfold d
      linarith only [h,logpos hn]
    rw [eq,least hr hs hrs]
    apply log_bound hn hr hs hrs' low
    have h := log_le_log (Nat.cast_pos.mpr hr.pos) hb
    rw [log_rpow (Nat.cast_pos.mpr hs.pos)] at h
    unfold b170 at h
    linarith only [h,prodLog hr hs hrs',logpos hn]

private theorem tiny (hn : threshold ≤ N) {u : ℝ} (hu : 0 < u)
    (h : log u ≤ 0.92 * log N) : u ≤ Sector.tiny N := by
  have ht : 0 < Sector.tiny N := by
    have hp : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
    have := logpos hn
    unfold Sector.tiny
    positivity
  rw [← log_le_log_iff hu ht]
  linarith only [h,D89N06.tiny_log_fine hn,logpos hn]

def common (N : ℕ) := N.primeFactors ∩ strip N d 0.5

private theorem common_le (hn : threshold ≤ N) : ((common N).card:ℝ) ≤ 6 := by
  have hp : 0 < N := Nat.zero_lt_of_lt (above hn)
  have hsub : common N ⊆ N.primeFactors := inter_subset_left
  have hdiv := Nat.prod_primeFactors_dvd N
  have h : (∏ p ∈ N.primeFactors, (p:ℝ)) ≤ N := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hp hdiv)
  have hl := log_le_log (prod_pos fun p hv ↦ Nat.cast_pos.mpr
    (Nat.prime_of_mem_primeFactors hv).pos) h
  rw [Real.log_prod (f:=fun p : ℕ ↦ (p:ℝ)) (s:=N.primeFactors) (fun p hv ↦
    (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hv).pos : (0:ℝ) < p).ne')] at hl
  have hl' : (∑ p ∈ common N, log (p:ℝ)) ≤ log N :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ log_natCast_nonneg p)).trans hl
  have hh := sum_le_sum (s:=common N) (f:=fun _ ↦ d * log N) (g:=fun p : ℕ ↦ log p)
    fun p hv ↦ (le_div_iff₀ (logpos hn)).mp (mem_filter.mp (mem_inter.mp hv).2).2.1
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hh
  have hx := (mul_le_mul_iff_left₀ (logpos hn)).mp ((hh.trans hl').trans_eq (one_mul _).symm)
  unfold d at hx
  by_contra! he
  have ht : (7:ℝ) ≤ (common N).card := by
    exact_mod_cast (show 7 ≤ (common N).card from Nat.succ_le_of_lt (by exact_mod_cast he))
  linarith

#print axioms locate
#print axioms common_le

theorem shared_le (hn : threshold ≤ N) : ((shared N).card:ℝ) ≤ 6 * (H N / 10^150) := by
  let g (m : ℕ) := (m.minFac, m / m.minFac)
  have hmap : Set.MapsTo g (↑(shared N)) (↑(common N ×ˢ Icc 1 ⌊Sector.tiny N⌋₊)) := by
    intro m hm
    obtain ⟨hm,hf⟩ := mem_filter.mp hm
    have hp := (mem_product.mp (locate hn hm)).1
    change m.minFac ∈ strip N d 0.5 at hp
    have hl := (A95N07.complement hn hm).1
    have hd : m.minFac ∣ N := by
      have h := Nat.dvd_add (Nat.minFac_dvd m)
        (show m.minFac ∣ N-m by rw [hf]; exact Nat.minFac_dvd _)
      rwa [Nat.add_sub_of_le hl.le] at h
    have pr := (mem_filter.mp (mem_filter.mp hp).1).2
    have hm0 : 0 < m := zero_lt_one.trans (Switch95.data (k:=1) hn hm).1
    have hq : 0 < m / m.minFac := Nat.div_pos
      (Nat.le_of_dvd hm0 (Nat.minFac_dvd _)) pr.pos
    refine mem_product.mpr ⟨mem_inter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,hd,by omega⟩,hp⟩,mem_Icc.mpr ⟨hq,Nat.le_floor ?_⟩⟩
    have he : ((m.minFac:ℝ) * ((m / m.minFac : ℕ):ℝ)) ≤ N := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.minFac_dvd m)).trans_le hl.le
    have h := log_le_log (mul_pos (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr hq)) he
    rw [log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr hq).ne'] at h
    have hlow := (le_div_iff₀ (logpos hn)).mp (mem_filter.mp hp).2.1
    unfold d at hlow
    exact tiny hn (Nat.cast_pos.mpr hq) (by linarith only [h,hlow,logpos hn])
  have h := card_le_card_of_injOn g hmap (fun a _ b _ eq ↦ by
    have h := congrArg (fun z : ℕ × ℕ ↦ z.1*z.2) eq
    simpa only [g,Nat.mul_div_cancel' (Nat.minFac_dvd _)] using h)
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at h
  have ht : 0 ≤ Sector.tiny N := by unfold Sector.tiny; positivity
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul] at hc
  exact hc.trans (mul_le_mul (common_le hn) ((Nat.floor_le ht).trans (Sector.tiny_bound hn))
    (by positivity) (by norm_num))

def weight (x : ℕ × ℕ) := (x.1:ℝ)*x.2
private theorem weight_pos (hx : x ∈ grid N) : 0 < weight x := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  exact mul_pos (Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hp).1).2.pos)
    (Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hq).1).2.pos)

theorem weight_le (hn : threshold ≤ N) (hx : x ∈ grid N) : weight x ≤ H N / 10^150 := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  refine (tiny hn (weight_pos hx) ?_).trans (Sector.tiny_bound hn)
  unfold weight
  rw [log_mul (Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hp).1).2.pos).ne'
    (Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hq).1).2.pos).ne']
  linarith only [(div_le_iff₀ (logpos hn)).mp (mem_filter.mp hp).2.2,
    (div_le_iff₀ (logpos hn)).mp (mem_filter.mp hq).2.2,logpos hn]

private theorem log1 : log (0.5 / d) ≤ 1.0986123 := by
  rw [Real.log_le_iff_le_exp (by norm_num [d])]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.0986123) 14)
  norm_num [sum_range_succ,Nat.factorial,d]

private theorem log2 : log (0.411765 / d) ≤ 0.904457 := by
  rw [Real.log_le_iff_le_exp (by norm_num [d])]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.904457) 14)
  norm_num [sum_range_succ,Nat.factorial,d]

theorem harmonic (hn : threshold ≤ N) : (∑ x ∈ grid N, 1 / weight x) ≤ 0.993648 := by
  have h1 : (∑ p ∈ strip N d 0.5, 1/(p:ℝ)) ≤ 1.09861231 := by
    linarith only [A95N10.reciprocal hn (by norm_num [d] : d ≤ 0.5),log1]
  have h2 : (∑ p ∈ strip N d 0.411765, 1/(p:ℝ)) ≤ 0.90445701 := by
    linarith only [A95N10.reciprocal hn (by norm_num [d] : d ≤ 0.411765),log2]
  have hh := mul_le_mul h1 h2 (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  unfold grid weight
  rw [sum_product]
  rw [sum_mul] at hh
  refine le_trans ?_ (hh.trans (by norm_num))
  refine sum_le_sum fun p _ ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q _ ↦ by simp [one_div,mul_comm]

#print axioms shared_le
#print axioms harmonic

/-- A prime correlation defined without the original sieve sets. For x = (p,r),
m = p q and N-m = r s with q,s prime and p,r distinct. -/
def line (N : ℕ) (x : ℕ × ℕ) := (Ioo 0 N).filter fun m ↦
  x.1 ≠ x.2 ∧ x.1 ∣ m ∧ x.2 ∣ N-m ∧ (m / x.1).Prime ∧ ((N-m) / x.2).Prime

def fiber (N : ℕ) (x : ℕ × ℕ) := (regular N).filter fun m ↦ key N m = x

/-- Count ordered distinct solutions at fixed small prime factors. -/
def energy (N : ℕ) : ℝ := ∑ x ∈ grid N, weight x * ((line N x).offDiag.card:ℝ)

theorem inside (hn : threshold ≤ N) (x : ℕ × ℕ) : fiber N x ⊆ line N x := by
  intro m hm
  obtain ⟨hreg,rfl⟩ := mem_filter.mp hm
  obtain ⟨hm,hs⟩ := mem_sdiff.mp hreg
  obtain ⟨p,q,hp,hq,hlt,eq,_⟩ := A95N07.two_factors hn hm
  obtain ⟨hu,⟨r,s,hr,hs',hrs,he,_⟩,_⟩ := A95N07.complement hn hm
  have hd : m.minFac ≠ (N-m).minFac := fun h ↦ hs (mem_filter.mpr ⟨hm,h⟩)
  refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨eq.symm ▸ Nat.mul_pos hp.pos hq.pos,hu⟩,hd,
    Nat.minFac_dvd _,Nat.minFac_dvd _,?_,?_⟩
  · change (m / m.minFac).Prime
    rw [eq,least hp hq hlt.le,Nat.mul_div_cancel_left _ hp.pos]
    exact hq
  · change ((N-m) / (N-m).minFac).Prime
    rw [he,least hr hs' hrs,Nat.mul_div_cancel_left _ hr.pos]
    exact hs'

theorem total (hn : threshold ≤ N) :
    (∑ x ∈ grid N, ((fiber N x).card:ℝ)) = ((regular N).card:ℝ) := by
  have hh : ∀ m ∈ regular N, key N m ∈ grid N := fun _ h ↦ locate hn (mem_sdiff.mp h).1
  simpa [fiber] using sum_fiberwise_of_maps_to hh (fun _ ↦ (1:ℝ))

private theorem square (hn : threshold ≤ N) (hx : x ∈ grid N) (t : ℝ) :
    2*t*((fiber N x).card:ℝ) ≤ weight x * ((line N x).offDiag.card:ℝ) +
      (H N / 10^150) * (fiber N x).card + t^2 * (1 / weight x) := by
  have hp := weight_pos hx
  have hs : (fiber N x).offDiag ⊆ (line N x).offDiag := by
    intro z hz
    obtain ⟨hl,hr,he⟩ := mem_offDiag.mp hz
    exact mem_offDiag.mpr ⟨inside hn x hl,inside hn x hr,he⟩
  have hh : ((fiber N x).card:ℝ)^2 ≤ ((line N x).offDiag.card:ℝ) + (fiber N x).card := by
    have hu := card_le_card hs
    rw [offDiag_card] at hu
    rw [sq]
    exact_mod_cast (Nat.sub_le_iff_le_add.mp hu)
  have ha : 2*t*((fiber N x).card:ℝ) ≤
      weight x * ((fiber N x).card:ℝ)^2 + t^2 * (1 / weight x) := by
    rw [← mul_le_mul_iff_right₀ hp, mul_add, ← mul_assoc _ (t^2),mul_one_div,
      mul_div_cancel_left₀ _ hp.ne']
    linarith only [sq_nonneg (weight x * ((fiber N x).card:ℝ) - t)]
  have h := mul_le_mul_of_nonneg_left hh hp.le
  rw [mul_add] at h
  exact ha.trans (add_le_add (h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (weight_le hn hx) (Nat.cast_nonneg _)))) le_rfl)

/-- Dual form of weighted Cauchy. Both the common-prime exception and
the self-pair term are paid outside the off-diagonal energy. -/
theorem cauchy (hn : threshold ≤ N) (t : ℝ) :
    2*t*((regular N).card:ℝ) ≤ energy N + (H N / 10^150) * (regular N).card +
      0.993648*t^2 := by
  have h := sum_le_sum (s:=grid N) fun _ hx ↦ square hn hx t
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,total hn] at h
  unfold energy
  linarith only [h,mul_le_mul_of_nonneg_left (harmonic hn) (sq_nonneg t)]

#print axioms inside
#print axioms cauchy

/-- Exact connection with the higher-part transfers. The tiny common-factor
exception fits inside the last decimal of the higher-part estimate. -/
def credit (N : ℕ) := Composite94.credit N / 2 + A95N10.refund N

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  add_nonneg (div_nonneg (Composite94.credit_nn hn he) (by norm_num)) (A95N10.refund_nn hn)

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5185767457606211852498 * H N + credit N <
      (D b170 N:ℝ) + (regular N).card := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,
      show Icc (2:ℕ) 6 = {2,3,4,5,6} by decide] at h
  norm_num only [sum_insert,mem_insert,mem_singleton,sum_singleton,not_false_eq_true,
    false_or] at h
  have e := card_sdiff_add_card_eq_card (show shared N ⊆ part N 2 from filter_subset _ _)
  have heq := congrArg (Nat.cast (R:=ℝ)) e
  rw [Nat.cast_add] at heq
  unfold Square94.limit at h
  unfold regular credit
  linarith only [h,heq,shared_le hn,A95N10.upper hn he,High95.four hn he,
    High95.five hn he,High95.six hn he,P13.hpos (above hn)]

/-- An unconditional lower count in terms of the shifted-prime energy. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.2706409525 * H N ^ 2 + 1.04378 * H N * credit N <
      energy N + 1.04378 * H N * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  have ht := mul_lt_mul_of_pos_left (transfer hn he) (show 0 < 1.04378 * H N by positivity)
  linarith only [ht,cauchy hn (0.52189000001 * H N),sq_pos_of_pos hp,
    mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) (regular N).card)]

theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      0.2706409525 * H N ^ 2 + 1.04378 * H N * credit N < energy N := by
  refine or_iff_not_imp_left.mpr fun hd ↦ ?_
  exact (margin hn he).trans_le (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)
      (sub_nonpos.mpr (le_of_not_gt hd))))

#print axioms transfer
#print axioms margin
#print axioms obstruction

/-- The off-diagonal term is a prime-shift problem. If m<n in a single cell,
the two large prime factors move by r*k and p*k in opposite directions. -/
theorem shift (hx : x ∈ grid N) (hm : m ∈ line N x) (hn' : n ∈ line N x) (hlt : m < n) :
    ∃ k : ℕ, 0 < k ∧ n = m + x.1*x.2*k ∧
      n / x.1 = m / x.1 + x.2*k ∧ (N-m) / x.2 = (N-n) / x.2 + x.1*k := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  have p := (mem_filter.mp (mem_filter.mp hp).1).2
  have q := (mem_filter.mp (mem_filter.mp hq).1).2
  obtain ⟨_,hne,hpm,hqm,_⟩ := mem_filter.mp hm
  obtain ⟨hN,_,hpn,hqn,_⟩ := mem_filter.mp hn'
  have hu := (mem_Ioo.mp hN).2
  have hd : x.2 ∣ n-m := by
    rw [show n-m = (N-m)-(N-n) by omega]
    exact Nat.dvd_sub hqm hqn
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes p q).mpr hne).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hpn hpm) hd
  have eq : n = m + x.1*x.2*k := by omega
  refine ⟨k,?_,eq,?_,?_⟩
  · by_contra! h
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  · apply Nat.eq_of_mul_eq_mul_left p.pos
    rw [Nat.mul_div_cancel' hpn,mul_add,Nat.mul_div_cancel' hpm,← mul_assoc]
    exact eq
  · apply Nat.eq_of_mul_eq_mul_left q.pos
    rw [Nat.mul_div_cancel' hqm,mul_add,Nat.mul_div_cancel' hqn,← mul_assoc,mul_comm x.2 x.1]
    omega

/-- Keep only collisions within one of K consecutive intervals. -/
def bin (N K m : ℕ) := K*m/N
def localPairs (N K : ℕ) (x : ℕ × ℕ) (i : ℕ) :=
  ((line N x).filter fun m ↦ bin N K m = i).offDiag
def shortEnergy (N K : ℕ) := ∑ x ∈ grid N, weight x *
  ∑ i ∈ range K, ((localPairs N K x i).card:ℝ)

variable {K i : ℕ}
theorem short_shift (hn : threshold ≤ N) (hx : x ∈ grid N)
    (h : (m,n) ∈ localPairs N K x i) (hlt : m < n) :
    ∃ k : ℕ, 0 < k ∧ K*(x.1*x.2*k) < N ∧
      n / x.1 = m / x.1 + x.2*k ∧ (N-m) / x.2 = (N-n) / x.2 + x.1*k := by
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp h
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨k,hk,eq,hq,hs⟩ := shift hx ha hb hlt
  refine ⟨k,hk,?_,hq,hs⟩
  have hp : 0 < N := Nat.zero_lt_of_lt (above hn)
  have e : K*n/N = K*m/N := eb.trans ea.symm
  have hh := (Nat.div_lt_iff_lt_mul hp).mp (show K*n/N < K*m/N + 1 by omega)
  change n = m + x.1*x.2*k at eq
  rw [eq,mul_add,add_mul,one_mul] at hh
  have hm := Nat.div_mul_le_self (K*m) N
  omega

private theorem local_bound (hn : threshold ≤ N) (hk : 0 < K) (x : ℕ × ℕ) :
    ((fiber N x).card:ℝ)^2 ≤ (K:ℝ) *
      ((∑ i ∈ range K, ((localPairs N K x i).card:ℝ)) + (fiber N x).card) := by
  let F := fun i ↦ (fiber N x).filter fun m ↦ bin N K m = i
  have hmap : ∀ m ∈ fiber N x, bin N K m ∈ range K := by
    intro m hm
    have hu := (mem_Ioo.mp (mem_filter.mp (inside hn x hm)).1).2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr
      (Nat.mul_lt_mul_of_pos_left hu hk))
  have hf : (∑ i ∈ range K, ((F i).card:ℝ)) = (fiber N x).card := by
    simpa [F] using sum_fiberwise_of_maps_to hmap (fun _ ↦ (1:ℝ))
  have hb : ∑ i ∈ range K, ((F i).card:ℝ)^2 ≤
      ∑ i ∈ range K, (((localPairs N K x i).card:ℝ) + (F i).card) := by
    refine sum_le_sum fun i _ ↦ ?_
    have hs : F i ⊆ (line N x).filter fun m ↦ bin N K m = i :=
      filter_subset_filter _ (inside hn x)
    have ho : (F i).offDiag ⊆ localPairs N K x i := by
      intro z hz
      obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hz
      exact mem_offDiag.mpr ⟨hs ha,hs hb,hne⟩
    have hh := card_le_card ho
    rw [offDiag_card] at hh
    rw [sq]
    exact_mod_cast (Nat.sub_le_iff_le_add.mp hh)
  rw [sum_add_distrib,hf] at hb
  have h := sum_mul_sq_le_sq_mul_sq (range K) (fun _ ↦ (1:ℝ)) (fun i ↦ ((F i).card:ℝ))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,hf] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb (by positivity))

#print axioms shift
#print axioms short_shift
#print axioms local_bound

private theorem short_cell (hn : threshold ≤ N) (hk : 0 < K) (hu : K ≤ 10^100)
    (hx : x ∈ grid N) (t : ℝ) :
    2*t*((fiber N x).card:ℝ) ≤
      (K:ℝ) * (weight x * ∑ i ∈ range K, ((localPairs N K x i).card:ℝ)) +
      (H N / 10^50) * (fiber N x).card + t^2 * (1 / weight x) := by
  have hp := weight_pos hx
  have ha : 2*t*((fiber N x).card:ℝ) ≤
      weight x * ((fiber N x).card:ℝ)^2 + t^2 * (1 / weight x) := by
    rw [← mul_le_mul_iff_right₀ hp, mul_add, ← mul_assoc _ (t^2),mul_one_div,
      mul_div_cancel_left₀ _ hp.ne']
    linarith only [sq_nonneg (weight x * ((fiber N x).card:ℝ) - t)]
  have hh := mul_le_mul_of_nonneg_left (local_bound hn hk x) hp.le
  have hK : (K:ℝ) ≤ 10^100 := by exact_mod_cast hu
  have hw : weight x * K ≤ H N / 10^50 := by
    have h := mul_le_mul (weight_le hn hx) hK (by positivity)
      (div_nonneg (P13.hpos (above hn)).le (by positivity))
    linarith only [h]
  linarith only [ha,hh,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) (fiber N x).card)]

theorem short_cauchy (hn : threshold ≤ N) (hk : 0 < K) (hu : K ≤ 10^100) (t : ℝ) :
    2*t*((regular N).card:ℝ) ≤ (K:ℝ) * shortEnergy N K +
      (H N / 10^50) * (regular N).card + 0.993648*t^2 := by
  have h := sum_le_sum (s:=grid N) fun _ hx ↦ short_cell hn hk hu hx t
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,total hn] at h
  unfold shortEnergy
  linarith only [h,mul_le_mul_of_nonneg_left (harmonic hn) (sq_nonneg t)]

/-- A bound at any single allowed resolution suffices. The energy here
counts only ordered distinct pairs lying in the same short interval. -/
theorem short_margin (hn : threshold ≤ N) (he : Even N) (hk : 0 < K) (hu : K ≤ 10^100) :
    0.2706409525 * H N ^ 2 + 1.04378 * H N * credit N <
      (K:ℝ) * shortEnergy N K +
        1.04378 * H N * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  have ht := mul_lt_mul_of_pos_left (transfer hn he) (show 0 < 1.04378 * H N by positivity)
  linarith only [ht,short_cauchy hn hk hu (0.52189000001 * H N),sq_pos_of_pos hp,
    mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) (regular N).card)]

theorem all_scales (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      ∀ K : ℕ, 0 < K → K ≤ 10^100 →
        0.2706409525 * H N ^ 2 + 1.04378 * H N * credit N < (K:ℝ) * shortEnergy N K := by
  refine or_iff_not_imp_left.mpr fun hd K hk hu ↦ ?_
  exact (short_margin hn he hk hu).trans_le (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)
      (sub_nonpos.mpr (le_of_not_gt hd))))

#print axioms short_cauchy
#print axioms short_margin
#print axioms all_scales
end Article169.B95N16
