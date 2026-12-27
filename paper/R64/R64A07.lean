import Route60.Pool60

/-! Switch rank three onto the two non-anchor primes. The remaining
logarithmic interval detects the anchor without a quotient primality test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.R64A07
open Finset Sift V04 Base59 Anchor57 Real
variable {N p s q : ℕ}

def err : ℝ := 45 / 10^15
def lower : ℝ := 1 - err - shifted
def upper : ℝ := 1 - ordinary

/-- Tangent bound at 2^53 for the actual twelve-power cutoff. -/
theorem clean_cut (hn : threshold ≤ N) (hc : p ∈ Base57.clean N) :
    1 - err < size N (N-p) := by
  have hL := Sector.at_tower hn
  have hpos : 0 < log N := by linarith only [hL]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have h := log_le_sub_one_of_pos
    (div_pos (show 0 < 1 + log N by positivity) (by norm_num : (0:ℝ) < 2^53))
  rw [log_div (by positivity) (by norm_num), log_pow, Nat.cast_ofNat] at h
  have loss : 12 * log (1 + log N) < err * log N := by
    unfold err
    linarith only [h, hL, log_two_lt_d9]
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  have ht := (Exceptions.conditions he (mem_filter.mp hv).2).2.2.2.1
  unfold Sector.tiny at ht
  have hl := log_lt_log (by positivity) ht
  rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat] at hl
  exact (lt_div_iff₀ hpos).mpr (by linarith only [hl,loss])

/-- Ordered side primes. The diagonal strip cuts both corners of the box. -/
def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (band N shifted (upper / 2) ×ˢ band N (lower / 2) (upper - shifted)).filter fun t =>
    t.1 < t.2 ∧ lower < size N t.1 + size N t.2 ∧ size N t.1 + size N t.2 < upper

def hit (N : ℕ) (t : ℕ × ℕ) (p : ℕ) : Prop :=
  t.1 * t.2 ∣ N-p ∧ size N (N-p) < size N t.1 + size N t.2 + shifted

/-- Necessary side-pair restriction, including the strict upper corner. -/
theorem select_pair (hn : threshold ≤ N) (hp : p ∈ active N 3) :
    p ∈ Base57.clean N ∧ ∃ t ∈ pairs N, hit N t p := by
  obtain ⟨ho,ht⟩ := mem_filter.mp hp
  have hc := (mem_filter.mp (mem_filter.mp (mem_filter.mp ho).1).1).1
  have hs : p ∈ single N := mem_filter.mpr ⟨hc,(mem_filter.mp ho).2⟩
  obtain ⟨r,s,q,h,_,hslo,_⟩ := Single58.triple hn ho ht
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (above hn : 1 < N))
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pr.pos
  have s0 : (0:ℝ) < s := by exact_mod_cast h.ps.pos
  have q0 : (0:ℝ) < q := by exact_mod_cast h.pq.pos
  have he : size N (N-p) = size N r + size N s + size N q := by
    unfold size
    rw [h.prod,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) q0.ne',
      log_mul r0.ne' s0.ne',add_div,add_div]
  have hsq : size N s < size N q :=
    div_lt_div_of_pos_right (log_lt_log s0 (by exact_mod_cast h.order)) hl
  obtain ⟨hr,hr'⟩ := BM19.start_size h.anchor
  have hrhi : size N r < shifted := by unfold shifted; linarith only [hr']
  have hlo : lower < size N s + size N q := by
    unfold lower
    linarith only [clean_cut hn hc, he, hrhi]
  have hhi : size N s + size N q < upper := by
    unfold upper
    linarith only [BP19.size_lt_one hs, he, hr]
  have hd : s*q ∣ N-p := by rw [h.prod,mul_assoc]; exact dvd_mul_left _ _
  obtain ⟨hpool,hrough⟩ := mem_filter.mp (mem_inter.mp hc).1
  have hqN : q < N := by
    have hpr := (mem_filter.mp (mem_filter.mp hpool).1).2
    exact (Nat.le_of_dvd (zero_lt_one.trans hrough.1) (dvd_of_mul_left_dvd hd)).trans_lt
      (Nat.sub_lt (zero_lt_one.trans (above hn)) hpr.pos)
  refine ⟨hc,(s,q),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,h.order,hlo,hhi⟩,
    hd,show size N (N-p) < size N s + size N q + shifted by linarith only [he,hrhi]⟩
  · exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (h.order.trans hqN),h.ps⟩,
      F11.not_dvd_of_hit hpool h.ps (dvd_of_mul_right_dvd hd),hslo,
      show size N s < upper / 2 by linarith only [hsq,hhi]⟩
  · exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN,h.pq⟩,
      F11.not_dvd_of_hit hpool h.pq (dvd_of_mul_left_dvd hd),
      show lower / 2 ≤ size N q by linarith only [hsq,hlo],
      show size N q < upper - shifted by linarith only [hslo,hhi]⟩

#print axioms clean_cut
#print axioms select_pair

/-- The leftover has strictly positive exponent below 0.105. Roughness
forces exactly one prime there, and both marked primes lie outside start. -/
theorem recover (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : (s,q) ∈ pairs N) (hh : hit N (s,q) p) :
    p ∈ active N 3 ∧ rest N p = {s,q} := by
  obtain ⟨hb,hsq,_,hhi⟩ := mem_filter.mp ht
  change s < q at hsq
  change size N s + size N q < upper at hhi
  obtain ⟨hs,hq⟩ := mem_product.mp hb
  obtain ⟨hs',_,hslo,_⟩ := mem_band.mp hs
  obtain ⟨hq',_,hqlo,_⟩ := mem_band.mp hq
  change shifted ≤ size N s at hslo
  change lower / 2 ≤ size N q at hqlo
  have hshift : shifted ≤ size N q :=
    le_trans (by norm_num [lower,err,shifted]) hqlo
  obtain ⟨hpool,hrough⟩ := mem_filter.mp (mem_inter.mp hc).1
  have h0 := (zero_lt_one.trans hrough.1).ne'
  obtain ⟨hd,hcut⟩ := hh
  change s*q ∣ N-p at hd
  change size N (N-p) < size N s + size N q + shifted at hcut
  have hsub : ({s,q} : Finset ℕ) ⊆ (N-p).primeFactors :=
    insert_subset (Nat.mem_primeFactors.mpr
      ⟨(mem_filter.mp hs').2,dvd_of_mul_right_dvd hd,h0⟩)
      (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr
        ⟨(mem_filter.mp hq').2,dvd_of_mul_left_dvd hd,h0⟩))
  let u := (N-p).primeFactors \ {s,q}
  obtain ⟨hk,hlog⟩ := BG19.clean_sizes hc
  have hu : ∑ a ∈ u, size N a = size N (N-p) - (size N s + size N q) := by
    unfold u
    rw [sum_sdiff_eq_sub hsub,hlog,sum_pair hsq.ne]
  have hu0 : 0 < ∑ a ∈ u, size N a := by
    have hl := clean_cut hn hc
    unfold upper ordinary at hhi
    unfold err at hl
    linarith only [hu,hhi,hl]
  have hu1 : ∑ a ∈ u, size N a < shifted := by linarith only [hu,hcut]
  have hbase (a : ℕ) (ha : a ∈ u) : ordinary ≤ size N a :=
    hrough.2 a (mem_sdiff.mp ha).1
  have hsum := sum_le_sum hbase
  rw [sum_const,nsmul_eq_mul] at hsum
  have hone : u.card = 1 := by
    have hpos := card_pos.mpr (nonempty_of_sum_ne_zero hu0.ne')
    have hlt : u.card < 2 := by
      have hr : (u.card:ℝ) < 2 := by
        unfold shifted at hu1
        unfold ordinary at hsum
        linarith only [hsum,hu1]
      exact_mod_cast hr
    omega
  have ha : start N p = u := by
    have e : start N p = (N-p).primeFactors.filter fun a => Tables.level N a = 0 :=
      (J12a.band_hits (by decide) hpool hrough).symm
    ext a
    rw [e,mem_filter,Q01.level_zero_iff]
    change (_ ∧ size N a < shifted) ↔ a ∈ u
    constructor
    · rintro ⟨hm,hl⟩
      refine mem_sdiff.mpr ⟨hm,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact hl.not_ge hslo
      · exact hl.not_ge hshift
    · intro hm
      exact ⟨(mem_sdiff.mp hm).1,lt_of_le_of_lt
        (single_le_sum (f := size N) (fun b hb =>
          le_trans (by norm_num [ordinary]) (hbase b hb)) hm) hu1⟩
  have hlen : (N-p).primeFactorsList.length = 3 := by
    have he : u.card = (N-p).primeFactors.card - ({s,q} : Finset ℕ).card :=
      card_sdiff_of_subset hsub
    rw [card_pair hsq.ne,hk] at he
    omega
  have hk' : (start N p).card = 1 := ha ▸ hone
  have hcost := BN11.cost_three hn hc hlen
  unfold Base57.y ordinary at hcost
  have hboost : 0 < BM19.boosted N p := by
    rw [BM19.boosted,hk',Nat.cast_one,one_mul]
    linarith only [hcost]
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨hc,hboost⟩,hlen.ge⟩,hk'⟩,hlen⟩,?_⟩
  rw [rest,ha]
  ext a
  simp only [u,mem_sdiff]
  exact ⟨fun h => by_contra fun h' => h.2 ⟨h.1,h'⟩,
    fun h => ⟨hsub h,fun h' => h'.2 h⟩⟩

#print axioms recover

/-- Filter clean primes directly, with neither rank nor boost in the test. -/
def filtered (N : ℕ) : Finset ℕ :=
  (Base57.clean N).filter fun p => ∃ t ∈ pairs N, hit N t p

theorem active_eq (hn : threshold ≤ N) : active N 3 = filtered N := by
  ext p
  rw [filtered,mem_filter]
  refine ⟨select_pair hn,?_⟩
  rintro ⟨hc,⟨s,q⟩,ht,hh⟩
  exact (recover hn hc ht hh).1

theorem unique_pair (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    {t u : ℕ × ℕ} (ht : t ∈ pairs N) (hu : u ∈ pairs N)
    (h : hit N t p) (g : hit N u p) : t = u := by
  rcases t with ⟨a,b⟩
  rcases u with ⟨c,d⟩
  have hab : a < b := (mem_filter.mp ht).2.1
  have hcd : c < d := (mem_filter.mp hu).2.1
  have e := (recover hn hc ht h).2.symm.trans (recover hn hc hu g).2
  have ha : a ∈ ({c,d} : Finset ℕ) := e ▸ mem_insert_self _ _
  have hb : b ∈ ({c,d} : Finset ℕ) := by rw [← e]; simp
  have hd : d ∈ ({a,b} : Finset ℕ) := by rw [e]; simp
  simp only [mem_insert,mem_singleton] at ha hb hd
  exact Prod.ext (show a = c by omega) (show b = d by omega)

/-- Exact transposition onto ordinary divisibility with an endpoint test.
The ordered pairs contribute with multiplicity one. -/
theorem count_eq (hn : threshold ≤ N) :
    ((active N 3).card : ℝ) =
      ∑ t ∈ pairs N, (((Base57.clean N).filter (hit N t)).card : ℝ) := by
  rw [active_eq hn,filtered]
  simp only [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  by_cases hex : ∃ t ∈ pairs N, hit N t p
  · rw [ite_eq_left hex]
    obtain ⟨t,ht,hh⟩ := hex
    rw [sum_eq_single_of_mem t ht, ite_eq_left hh]
    intro u hu hne
    exact ite_eq_right (fun g => hne (unique_pair hn hp hu ht g hh))
  · rw [ite_eq_right hex]
    exact (sum_eq_zero fun t ht => ite_eq_right (fun h => hex ⟨t,ht,h⟩)).symm

/-- Only the bound on this sum and rank four is required on the count route. -/
theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : (∑ t ∈ pairs N, (((Base57.clean N).filter (hit N t)).card : ℝ)) +
      ((active N 4).card : ℝ) ≤ 0.58584621191 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rw [← count_eq hn] at h
  exact Pool60.combine hn he hb (Or.inr (Or.inr h))

#print axioms active_eq
#print axioms unique_pair
#print axioms count_eq
#print axioms count

/-- The sieve already implies squarefreeness in this window. Every prime
factor of the quotient costs at least ordinary, so it is a unit or a prime. -/
theorem automatic_squarefree (hn : threshold ≤ N) (hv : p ∈ V20.survivors N)
    (ht : (s,q) ∈ pairs N) (hh : hit N (s,q) p) : Squarefree (N-p) := by
  obtain ⟨hb,hsq,_⟩ := mem_filter.mp ht
  change s < q at hsq
  obtain ⟨hs,hq⟩ := mem_product.mp hb
  obtain ⟨hs',_,hslo,_⟩ := mem_band.mp hs
  obtain ⟨hq',_,hqlo,_⟩ := mem_band.mp hq
  have ps : s.Prime := (mem_filter.mp hs').2
  have pq : q.Prime := (mem_filter.mp hq').2
  change shifted ≤ size N s at hslo
  have hqhi : shifted ≤ size N q := le_trans (by norm_num [lower,err,shifted]) hqlo
  have hrough := (mem_filter.mp hv).2
  have h0 := zero_lt_one.trans hrough.1
  have hlog := log_pos (show (1:ℝ) < N by exact_mod_cast (above hn : 1 < N))
  have hsf : Squarefree (s*q) :=
    (Nat.squarefree_mul ((Nat.coprime_primes ps pq).mpr hsq.ne)).mpr
      ⟨ps.squarefree,pq.squarefree⟩
  obtain ⟨⟨k,hk⟩,hcut⟩ := hh
  change N-p = s*q*k at hk
  change size N (N-p) < size N s + size N q + shifted at hcut
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => h0.ne' (by simp [hk,h])
  have hkhi : size N k < shifted := by
    have s0 : (0:ℝ) < s := by exact_mod_cast ps.pos
    have q0 : (0:ℝ) < q := by exact_mod_cast pq.pos
    have k0 : (0:ℝ) < k := by exact_mod_cast hkpos
    unfold size at hcut ⊢
    rw [hk,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) k0.ne',
      log_mul s0.ne' q0.ne',add_div,add_div] at hcut
    exact lt_of_add_lt_add_left hcut
  rw [hk]
  by_cases h1 : k = 1
  · simpa [h1] using hsf
  have pk : k.Prime := by
    by_contra h
    have pm := Nat.minFac_prime h1
    have hd : k.minFac ∣ N-p := hk.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd k) (s*q)
    have hlo : ordinary ≤ size N k.minFac :=
      hrough.2 _ (Nat.mem_primeFactors.mpr ⟨pm,hd,h0.ne'⟩)
    have hmin := Nat.minFac_sq_le_self hkpos h
    have hm : ((k.minFac:ℝ)^2) ≤ (k:ℝ) := by exact_mod_cast hmin
    have hm0 : (0:ℝ) < k.minFac := by exact_mod_cast pm.pos
    have hl := log_le_log (by positivity) hm
    rw [log_pow,Nat.cast_ofNat] at hl
    have hle : 2 * size N k.minFac ≤ size N k := by
      rw [size,size,← mul_div_assoc]
      exact div_le_div_of_nonneg_right hl hlog.le
    unfold ordinary at hlo
    unfold shifted at hkhi
    linarith only [hlo,hkhi,hle]
  have hcop : Nat.Coprime (s*q) k := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes ps pk).mpr (fun e => hkhi.not_ge (e ▸ hslo)),
      (Nat.coprime_primes pq pk).mpr (fun e => hkhi.not_ge (e ▸ hqhi))⟩
  exact (Nat.squarefree_mul hcop).mpr ⟨hsf,pk.squarefree⟩

/-- Only two interval endpoints remain as a weight in the progression. -/
def window (N : ℕ) (t : ℕ × ℕ) (p : ℕ) : ℝ :=
  if Sector.tiny N < ((N-p:ℕ):ℝ) ∧ size N (N-p) < size N t.1 + size N t.2 + shifted
    then 1 else 0

theorem row_eq (hn : threshold ≤ N) {t : ℕ × ℕ} (ht : t ∈ pairs N) :
    (((Base57.clean N).filter (hit N t)).card : ℝ) =
      restricted N ordinary (window N t) (t.1*t.2) := by
  have e : (Base57.clean N).filter (hit N t) =
      (V20.survivors N).filter fun p => hit N t p ∧ Sector.tiny N < ((N-p:ℕ):ℝ) := by
    ext p
    rw [mem_filter,Base57.clean,mem_inter,mem_filter]
    constructor
    · rintro ⟨⟨hv,hc⟩,hh⟩
      exact ⟨hv,hh,(Exceptions.conditions hc (mem_filter.mp hv).2).2.2.2.1⟩
    · rintro ⟨hv,hh,hl⟩
      have hpool := (mem_filter.mp hv).1
      refine ⟨⟨hv,mem_sdiff.mpr ⟨(mem_filter.mp hpool).1,?_⟩⟩,hh⟩
      intro hm
      rcases mem_union.mp hm with hu|hd
      · rcases mem_union.mp hu with hx|hx
        · exact hl.not_ge (mem_filter.mp hx).2
        · exact (mem_filter.mp hx).2.2 (automatic_squarefree hn hv ht hh)
      · exact (mem_filter.mp hpool).2.2 (Nat.dvd_of_mem_primeFactors hd)
  rw [e,← sum_boole,restricted,ap,V20.survivors,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : Tables.rough N (N-p) ↔ ∀ a ∈ small N ordinary, ¬a ∣ N-p :=
    Sift.root_iff hp ordinary
  have hle := (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1).le
  simp only [indicator,← h,← Q10.dvd_sub_iff_modEq hle,hit,window]
  by_cases hr : Tables.rough N (N-p) <;> by_cases hd : t.1*t.2 ∣ N-p <;>
    simp [hr,hd,and_comm]

#print axioms automatic_squarefree
#print axioms row_eq

/-- The whole rank-three count as a sieve sum with no factorization tests. -/
theorem sieve_eq (hn : threshold ≤ N) :
    ((active N 3).card : ℝ) =
      ∑ t ∈ pairs N, restricted N ordinary (window N t) (t.1*t.2) := by
  rw [count_eq hn]
  exact sum_congr rfl fun _ ht => row_eq hn ht

theorem count_sieve (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : (∑ t ∈ pairs N, restricted N ordinary (window N t) (t.1*t.2)) +
      ((active N 4).card : ℝ) ≤ 0.58584621191 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rw [← sieve_eq hn] at h
  exact Pool60.combine hn he hb (Or.inr (Or.inr h))

#print axioms sieve_eq
#print axioms count_sieve
end Article169.R64A07
