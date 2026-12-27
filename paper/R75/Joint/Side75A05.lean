import Panel74

/-! Switch the high part of the rank-three panel to ordered prime pairs (s,q).
The inner variable is the first-band prime r. Both r and N-r*s*q must be prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
open scoped Classical
namespace Article169.Side75A05
open Finset Sift R70A01
variable {N r s q p : ℕ} {u : ℝ} {x : ℕ × ℕ}

def rows (N : ℕ) := (panel N).filter fun x => ¬ V04.size N x.2 < 0.1165
def high (N : ℕ) (u : ℝ) := (rows N).filter fun x => ¬ level N x < u
def highTail (N : ℕ) (u : ℝ) :=
  ∑ x ∈ high N u, Panel74.residue N x * BP03.orderedActual N x

def sides (N : ℕ) (u : ℝ) :=
  (V04.band N shifted 0.45649 ×ˢ primes N).filter fun y =>
    y.1 < y.2 ∧ u - 0.105 < V04.size N y.1 ∧
    V04.size N y.2 < 1-u ∧ V04.size N y.1 + V04.size N y.2 < 1-ordinary ∧
    (y.1*y.2).Coprime N

def anchors (N : ℕ) (u : ℝ) (y : ℕ × ℕ) :=
  (J12a.band N 0).filter fun r =>
    u ≤ V04.size N r + V04.size N y.1 ∧ r*y.1*y.2 < N ∧
    (N-r*y.1*y.2).Prime ∧ ¬ (N-r*y.1*y.2) ∣ N

theorem residue_one (hu : 1493/3000 ≤ u) (hx : x ∈ high N u) :
    Panel74.residue N x = 1 := by
  have hm := (mem_filter.mp (mem_filter.mp hx).1).1
  have hl := le_of_not_gt (mem_filter.mp hx).2
  have hf : R70A01.fee N x = 1 := (fee_bounds hm).2.eq_or_lt.resolve_right fun h =>
    (not_lt.mpr (hu.trans hl)) (((modulus_iff hm _).mp (small_modulus hm h)).trans
      (by norm_num))
  have hr := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).2
  unfold level at hl
  have hz : 0.2945 / 3 - R66A12.high N x.2 ≤ 0 := by
    unfold R66A12.high
    linarith only [hu,hl,hr,le_max_right (0:ℝ) (V04.size N x.2 - 0.2945)]
  rw [Panel74.residue,hf,R70A04.price,R70A04.share,max_eq_left hz,zero_div,sub_zero,
    max_eq_right zero_le_one]

private theorem prime_r (hr : r ∈ J12a.band N 0) : r.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1

private theorem forward (hx : (r,s) ∈ high N u) (hp : p ∈ BP03.orderedHits N (r,s)) :
    let q := (N-p)/(r*s)
    (s,q) ∈ sides N u ∧ r ∈ anchors N u (s,q) ∧ N-r*s*q = p := by
  intro q
  have hl : u ≤ V04.size N r + V04.size N s := le_of_not_gt (mem_filter.mp hx).2
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := prime_r hr
  have ps := (mem_filter.mp (V04.mem_band.mp hs).1).2
  obtain ⟨ha,ho⟩ := mem_filter.mp hp
  obtain ⟨hb,pq⟩ := mem_filter.mp ha
  obtain ⟨hv,hd⟩ := mem_filter.mp hb
  obtain ⟨hp',_,hnd⟩ := mem_filter.mp (mem_filter.mp hv).1
  obtain ⟨hpn,pp⟩ := mem_filter.mp hp'
  change q.Prime at pq
  change s < q at ho
  rw [modulus,prod_pair hne] at hd
  have he : r*s*q = N-p := Nat.mul_div_cancel' hd
  have hi : r*s*q < N := he.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt (mem_range.mp hpn)) pp.pos)
  have ep : N-r*s*q = p := he ▸ Nat.sub_sub_self (mem_range.mp hpn).le
  have hq : q < N := (Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos ps.pos)).trans_lt hi
  have hN : (1:ℝ) < N := by exact_mod_cast pq.one_lt.trans hq
  have hr' : (0:ℝ) < r := by exact_mod_cast pr.pos
  have hs' : (0:ℝ) < s := by exact_mod_cast ps.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast pq.pos
  have hsum : V04.size N r + V04.size N s + V04.size N q < 1 := by
    unfold V04.size
    rw [← add_div,← add_div,div_lt_one (Real.log_pos hN),
        ← Real.log_mul hr'.ne' hs'.ne',← Real.log_mul (mul_pos hr' hs').ne' hq'.ne']
    exact Real.log_lt_log (by positivity) (by exact_mod_cast hi)
  have ht := BM19.band_size hr
  have hcp : (s*q).Coprime N := by
    refine Nat.coprime_mul_iff_left.mpr ⟨ps.coprime_iff_not_dvd.mpr (V04.mem_band.mp hs).2.1,
      pq.coprime_iff_not_dvd.mpr ?_⟩
    intro hdq
    have hdqp : q ∣ N-p := he ▸ dvd_mul_left q (r*s)
    have hdqpp : q ∣ p := by
      have h := Nat.dvd_sub hdq hdqp
      rwa [Nat.sub_sub_self (mem_range.mp hpn).le] at h
    exact hnd (((Nat.prime_dvd_prime_iff_eq pq pp).mp hdqpp) ▸ hdq)
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_filter.mpr ⟨mem_range.mpr hq,pq⟩⟩,
    ho,?_,?_,?_,hcp⟩,mem_filter.mpr ⟨hr,hl,hi,?_,?_⟩,ep⟩
  · exact show u - 0.105 < V04.size N s by linarith only [hl,ht.2]
  · exact show V04.size N q < 1-u by linarith only [hl,hsum]
  · exact show V04.size N s + V04.size N q < 1-ordinary by linarith only [ht.1,hsum]
  · change (N-r*s*q).Prime
    rwa [ep]
  · change ¬ (N-r*s*q) ∣ N
    rwa [ep]

private theorem backward (hu : 1493/3000 ≤ u) (hy : (s,q) ∈ sides N u)
    (ha : r ∈ anchors N u (s,q)) :
    let p := N-r*s*q
    (r,s) ∈ high N u ∧ p ∈ BP03.orderedHits N (r,s) ∧ (N-p)/(r*s) = q := by
  intro p
  obtain ⟨hm,ho,hl,_⟩ := mem_filter.mp hy
  obtain ⟨hs,hq⟩ := mem_product.mp hm
  obtain ⟨hr,hlev,hi,pp,hnd⟩ := mem_filter.mp ha
  change p.Prime at pp
  change r*s*q < N at hi
  change s < q at ho
  change u - 0.105 < V04.size N s at hl
  have pr := prime_r hr
  have ps := (mem_filter.mp (V04.mem_band.mp hs).1).2
  have pq := (mem_filter.mp hq).2
  have hprod := Nat.mul_pos pr.pos ps.pos
  have e : N-p = r*s*q := Nat.sub_sub_self hi.le
  have eq : (N-p)/(r*s) = q := by rw [e,Nat.mul_div_cancel_left _ hprod]
  have hm1 : 1 < N-p := by
    rw [e]
    exact pq.one_lt.trans_le (Nat.le_mul_of_pos_left q hprod)
  have hpool : p ∈ pool N :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩,hm1,hnd⟩
  have hs0 : 0.1165 ≤ V04.size N s := by linarith only [hu,hl]
  have hrs : r ≠ s := by
    have hlt := (BM19.band_size hr).2
    rintro rfl
    linarith only [hlt,hs0]
  have hv : p ∈ V20.survivors N := by
    refine mem_filter.mpr ⟨hpool,hm1,?_⟩
    intro a hat
    obtain ⟨pa,hd,_⟩ := Nat.mem_primeFactors.mp hat
    rw [e] at hd
    have hs1 : ordinary ≤ V04.size N s := by unfold ordinary; linarith only [hs0]
    change ordinary ≤ V04.size N a
    rcases pa.dvd_mul.mp hd with h|h
    · rcases pa.dvd_mul.mp h with h|h
      · rw [(Nat.prime_dvd_prime_iff_eq pa pr).mp h]
        exact (BM19.band_size hr).1
      · rw [(Nat.prime_dvd_prime_iff_eq pa ps).mp h]
        exact hs1
    · rw [(Nat.prime_dvd_prime_iff_eq pa pq).mp h]
      exact hs1.trans (div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast ps.pos) (by exact_mod_cast ho.le))
        (Real.log_natCast_nonneg N))
  have hp : p ∈ BP03.orderedHits N (r,s) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,?_⟩,?_⟩,?_⟩
    · rw [modulus,prod_pair hrs,e]
      exact dvd_mul_right _ _
    · change ((N-p)/(r*s)).Prime
      rwa [eq]
    · change s < (N-p)/(r*s)
      rwa [eq]
  have hx : (r,s) ∈ BM11.region N shifted 0.45649 :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,hrs⟩
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ordered_support hx hp,not_lt.mpr hs0⟩,
    not_lt.mpr hlev⟩,hp,eq⟩

theorem switch_card (N : ℕ) {u : ℝ} (hu : 1493/3000 ≤ u) :
    ∑ x ∈ high N u, (BP03.orderedHits N x).card =
    ∑ y ∈ sides N u, (anchors N u y).card := by
  rw [← card_sigma,← card_sigma]
  refine card_bij'
    (fun a _ => ⟨(a.1.2,(N-a.2)/(a.1.1*a.1.2)),a.1.1⟩)
    (fun b _ => ⟨(b.2,b.1.1),N-b.2*b.1.1*b.1.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨r,s⟩,p⟩ ha
    obtain ⟨hx,hp⟩ := mem_sigma.mp ha
    obtain ⟨hy,hr,_⟩ := forward hx hp
    exact mem_sigma.mpr ⟨hy,hr⟩
  · rintro ⟨⟨s,q⟩,r⟩ hb
    obtain ⟨hy,hr⟩ := mem_sigma.mp hb
    obtain ⟨hx,hp,_⟩ := backward hu hy hr
    exact mem_sigma.mpr ⟨hx,hp⟩
  · rintro ⟨⟨r,s⟩,p⟩ ha
    obtain ⟨hx,hp⟩ := mem_sigma.mp ha
    exact congrArg (fun t : ℕ => (⟨(r,s),t⟩ : Σ _ : ℕ × ℕ, ℕ)) (forward hx hp).2.2
  · rintro ⟨⟨s,q⟩,r⟩ hb
    obtain ⟨hy,hr⟩ := mem_sigma.mp hb
    exact congrArg (fun t : ℕ => (⟨(s,t),r⟩ : Σ _ : ℕ × ℕ, ℕ)) (backward hu hy hr).2.2

/-- An exact identity. The nondivisibility test excludes the primes dividing N. -/
theorem high_eq (N : ℕ) {u : ℝ} (hu : 1493/3000 ≤ u) :
    highTail N u = ∑ y ∈ sides N u, ((anchors N u y).card : ℝ) := by
  calc
    highTail N u = ∑ x ∈ high N u, ((BP03.orderedHits N x).card : ℝ) := by
      refine sum_congr rfl fun x hx => ?_
      rw [residue_one hu hx,one_mul,BP03.orderedActual]
    _ = _ := by
      simpa only [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) (switch_card N hu)

/-- A prime-pair count in the short anchor interval with coefficients s*q and N.
The bound N-1 prevents truncated subtraction at the endpoint. -/
def primePairs (N : ℕ) (u : ℝ) (y : ℕ × ℕ) :=
  (Icc 2 ((N-1)/(y.1*y.2))).filter fun r =>
    max ordinary (u - V04.size N y.1) ≤ V04.size N r ∧ V04.size N r < 0.105 ∧
    r.Prime ∧ (N-(y.1*y.2)*r).Prime

theorem anchors_subset {y : ℕ × ℕ} (hy : y ∈ sides N u) :
    anchors N u y ⊆ primePairs N u y := by
  obtain ⟨hs,hq⟩ := mem_product.mp (mem_filter.mp hy).1
  have hpos := Nat.mul_pos (mem_filter.mp (V04.mem_band.mp hs).1).2.pos
    (mem_filter.mp hq).2.pos
  intro r ha
  obtain ⟨hr,hl,hi,pp,_⟩ := mem_filter.mp ha
  have hb := BM19.band_size hr
  have he : r*y.1*y.2 = y.1*y.2*r := by rw [mul_assoc,mul_comm r]
  rw [he] at pp
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(prime_r hr).two_le,
    (Nat.le_div_iff_mul_le hpos).mpr ?_⟩,max_le hb.1 ?_,hb.2,prime_r hr,pp⟩
  · rw [← mul_assoc]
    omega
  · linarith only [hl]

theorem high_le (N : ℕ) {u : ℝ} (hu : 1493/3000 ≤ u) :
    highTail N u ≤ ∑ y ∈ sides N u, ((primePairs N u y).card : ℝ) := by
  rw [high_eq N hu]
  exact sum_le_sum fun _ hy => Nat.cast_le.mpr (card_le_card (anchors_subset hy))

theorem tail_le (N : ℕ) {u : ℝ} (hu : 1493/3000 ≤ u) :
    Panel74.tail N ≤
      (∑ x ∈ rows N with level N x < u, Panel74.residue N x * BP03.orderedActual N x) +
      ∑ y ∈ sides N u, ((primePairs N u y).card : ℝ) := by
  change (∑ x ∈ rows N, Panel74.residue N x * BP03.orderedActual N x) ≤ _
  rw [← sum_filter_add_sum_filter_not (rows N) (fun x => level N x < u)]
  exact add_le_add le_rfl (high_le N hu)

/-- The BV slice uses a floor. Only the implication from exclusion is needed,
so a possible integer endpoint is covered without assuming strict inequality. -/
theorem outside_slice_le (N : ℕ) :
    (∑ x ∈ rows N with modulus {x.1,x.2} ∉ Wider51.slice N,
        Panel74.residue N x * BP03.orderedActual N x) ≤
      ∑ y ∈ sides N 0.4999, ((primePairs N 0.4999 y).card : ℝ) := by
  refine le_trans ?_ (high_le N (u := 0.4999) (by norm_num))
  unfold highTail
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    obtain ⟨hm,hout⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,fun hl => hout (R70A01.slice (mem_filter.mp hm).1 hl)⟩
  · intro x _ _
    exact mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

theorem tail_slice (N : ℕ) :
    Panel74.tail N ≤
      (∑ x ∈ rows N with modulus {x.1,x.2} ∈ Wider51.slice N,
        Panel74.residue N x * BP03.orderedActual N x) +
      ∑ y ∈ sides N 0.4999, ((primePairs N 0.4999 y).card : ℝ) := by
  change (∑ x ∈ rows N, Panel74.residue N x * BP03.orderedActual N x) ≤ _
  rw [← sum_filter_add_sum_filter_not (rows N)
    (fun x => modulus {x.1,x.2} ∈ Wider51.slice N)]
  exact add_le_add le_rfl (outside_slice_le N)

#print axioms switch_card
#print axioms high_eq
#print axioms high_le
#print axioms tail_le
#print axioms outside_slice_le
#print axioms tail_slice
end Article169.Side75A05
