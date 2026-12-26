import Route57.Base57
import Route56.E07

/-! Binomial moments of distinct early prime factors. The third moment uses
the full available sieve level at each modulus and all six orderings. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.BG17
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
variable {N p q r i j k : ℕ} {t : Finset ℕ}

/-- The hit set counts prime divisors without multiplicity at every order. -/
theorem divisors (N m d : ℕ) :
    ((early N).powersetCard d).filter (fun t => modulus t ∣ m) =
      ((early N).filter fun q => q ∣ m).powersetCard d := by
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t m (fun q hq => BD05.early_prime N q (hs hq))).mpr hd
    exact ⟨fun q hq => mem_filter.mpr ⟨hs hq, h q hq⟩,hc⟩
  · rintro ⟨hs,hc⟩
    have h : t ⊆ early N := hs.trans (filter_subset _ _)
    exact ⟨⟨h,hc⟩,(Q10.forall_dvd_iff_prod_dvd t m (fun q hq => BD05.early_prime N q (h hq))).mp
      (fun _ hq => (mem_filter.mp (hs hq)).2)⟩

theorem binomial_moment (hn : threshold ≤ N) (d : ℕ) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose d : ℝ)) =
    ∑ t ∈ (early N).powersetCard d, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  simp only [← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := (early N).powersetCard d)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_boole, divisors, card_powersetCard, BD03.hits_eq hn hp]

/-- Exact third moment over unordered triples of distinct early primes. -/
theorem moments_eq (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) =
    ∑ t ∈ (Duo55.early N).powersetCard 3,
      V04.restricted N Sift.ordinary (fun _ => 1) (Sift.modulus t) :=
  binomial_moment hn 3

/-- The largest possible product still leaves room for the ordinary cutoff. -/
theorem modulus_le (hn : threshold ≤ N) (ht : t ∈ (early N).powersetCard 3) :
    (modulus t:ℝ) ≤ (N:ℝ)^(0.4035:ℝ) := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have h : (0.4035:ℝ) = 0.1345 * (t.card:ℝ) := by rw [hc]; norm_num
  rw [modulus, Nat.cast_prod, h, rpow_mul_natCast (Nat.cast_nonneg N), ← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ hp => (BD06.label hn (hs hp)).le

theorem support (hn : threshold ≤ N) (ht : t ∈ (early N).powersetCard 3) :
    (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : 0 < (modulus t:ℝ) := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h =>
      (BD05.early_prime N p ((mem_powersetCard.mp ht).1 h)).pos)
  rw [mul_comm, ← le_div_iff₀ hp]
  refine max_le ?_ le_rfl
  rw [le_div_iff₀ hp, mul_comm, Core53.z]
  refine (mul_le_mul_of_nonneg_right (modulus_le hn ht) (by positivity)).trans ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  exact rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])

open Tables Core53 in
private theorem early_facts (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Duo55.early N) :
    p ∈ primes N ∧ ordinary ≤ V04.size N p ∧ N.Coprime p := by
  obtain ⟨hl, hnd⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hpr, hlo, hhi⟩ := F18.mem_late.mp hl
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hu : Thin.highStart N ≤ N := by
    rw [Thin.highStart, Cut.z, Nat.ceil_le]
    exact (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num : (0.2945 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (hhi.trans_le hu), hpr⟩, ?_,
    (hpr.coprime_iff_not_dvd.mpr hnd).symm⟩
  rw [V04.size, le_div_iff₀ (Real.log_pos hN), ← Real.log_rpow (zero_lt_one.trans hN)]
  exact Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _) (Nat.ceil_le.mp hlo)

private def keys : Finset (List ℕ) :=
  [[0,0,0],[0,0,1],[0,0,2],[0,1,1],[0,1,2],[0,2,2],[1,1,1],[1,1,2],[1,2,2],[2,2,2]].toFinset

private theorem fits (hn : threshold ≤ N) (ht : t ∈ (early N).powersetCard 3) :
    ∃ l ∈ keys, t ∈ Scheme53.eligible N l := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  let l := Core53.labels (Tables.level N) t
  have hl : ∀ i ∈ l, i < 3 := by
    intro i hi
    simp only [l, Core53.labels, List.mem_insertionSort, List.mem_map, mem_toList] at hi
    obtain ⟨p,hp,rfl⟩ := hi
    exact (mem_filter.mp (hs hp)).2
  have hlen : l.length = 3 := by simp [l, Core53.labels, hc]
  have hsort : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have aux : ∀ m : List ℕ, m.length = 3 → m.Pairwise (· ≤ ·) → (∀ i ∈ m, i < 3) →
      m.headD 0 < 100 ∧ m ∈ keys := by
    rintro (_ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e,u⟩⟩⟩⟩) h <;> simp at h
    intro hs hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hd := hm d (by simp)
    have htab : ∀ x ∈ range 3, ∀ y ∈ range 3, ∀ z ∈ range 3,
        x ≤ y → y ≤ z → [x,y,z] ∈ keys := by decide +kernel
    exact ⟨show a < 100 by omega, htab a (mem_range.mpr ha) b (mem_range.mpr hb)
      d (mem_range.mpr hd) ((List.pairwise_cons.mp hs).1 b (by simp))
        ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 d (by simp))⟩
  obtain ⟨hhead,hkey⟩ := aux l hlen hsort hl
  have he : Core53.tag N l = Tables.level N := by
    funext p
    exact ite_eq_right (not_le_of_gt hhead)
  refine ⟨l,hkey,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro p hp
    exact mem_filter.mpr ⟨(early_facts hn (hs hp)).1,
      ((mem_filter.mp (hs hp)).2).trans (by decide : 3 < 16)⟩
  · exact congrArg (fun f => Core53.labels f t) he
  · exact fun p hp => (early_facts hn (hs hp)).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun p hp => (early_facts hn (hs hp)).2.2

def main (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)

def err (N : ℕ) (t : Finset ℕ) :=
  |Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) - main N t|

/-- Ten unordered classes suffice, even when all three labels agree. -/
theorem error (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, err N t) ≤ 30 * totalErr N := by
  have h : (∑ _l ∈ keys, ((1:ℝ) + 2) * totalErr N) = 30 * totalErr N := by
    rw [sum_const, show keys.card = 10 by decide, nsmul_eq_mul]
    norm_num
    ring
  rw [← h]
  refine le_trans (b := ∑ l ∈ keys,
    ∑ t ∈ (early N).powersetCard 3 with t ∈ Scheme53.eligible N l, err N t) ?_ (sum_le_sum ?_)
  · simp only [sum_filter]
    rw [sum_comm (s := keys)]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨l,hl,hk⟩ := fits hn ht
    have hh := single_le_sum (f := fun j => if t ∈ Scheme53.eligible N j then err N t else 0)
      (fun j _ => by split <;> [exact abs_nonneg _; exact le_rfl]) hl
    rwa [ite_eq_left hk] at hh
  · intro l _
    exact BL17.marks_abs_sum (D := BE07.radius N) (k := l) hn
      (fun _ ht => (mem_filter.mp ht).2)
      (fun _ ht => support hn (mem_filter.mp ht).1) true (by norm_num)
      (fun _ _ => BL04.beta hn he _)

private theorem edge_le (hn : threshold ≤ N) (hp : p ∈ J12a.band N i) (hi : i < 3) :
    (p:ℝ) ≤ (N:ℝ)^(Range52.edge (i+1)) := by
  rw [BD11.band_eq hn (by omega : i < 16)] at hp
  have hh : p < Cut.z N (Range52.edge (i+1)) :=
    mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1
  exact (Nat.lt_ceil.mp hh).le

private theorem local_nonneg (hp : p ∈ early N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (BD05.early_prime N p hp).one_le))

private def anchor (i j k : ℕ) : ℚ :=
  (0.499899 - Tables.edges.getD (i+1) 0 - Tables.edges.getD (j+1) 0 -
    Tables.edges.getD (k+1) 0) * 1149 / 100

def cap (i j k : ℕ) : ℚ := 3.562588 / anchor i j k + 1/10^6

private theorem table : ∀ i ∈ range 3, ∀ j ∈ range 3, ∀ k ∈ range 3,
    0 < anchor i j k ∧ anchor i j k ≤ 3 ∧ 0 ≤ cap i j k := by decide +kernel

private theorem cap_nonneg (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    0 ≤ (cap i j k : ℝ) := by
  exact_mod_cast (table i (mem_range.mpr hi) j (mem_range.mpr hj) k (mem_range.mpr hk)).2.2

/-- Three early labels put the lower endpoint of the sieve parameter below three. -/
theorem factor (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hr : r ∈ J12a.band N k)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q,r}) ≤ (cap i j k : ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hd : (N:ℝ)^(BD15.power i - Range52.edge (j+1) - Range52.edge (k+1)) ≤
      BE07.radius N {p,q,r} := by
    have pp := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.pos
    have pq := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1.pos
    have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1.pos
    rw [BE07.radius, modulus, prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      prod_pair hqr, Nat.cast_mul, Nat.cast_mul, le_div_iff₀ (by positivity)]
    have hqr' := mul_le_mul (edge_le hn hq hj) (edge_le hn hr hk)
      (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (edge_le hn hp hi) hqr'
      (by positivity) (by positivity)) (by positivity)).trans_eq ?_
    rw [← rpow_add h0, ← rpow_add h0, ← rpow_add h0, BD15.power]
    congr 1
    ring
  obtain ⟨ha,hb,_⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj) k (mem_range.mpr hk)
  have ha' : (0:ℝ) < anchor i j k := by exact_mod_cast ha
  rw [cap, Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  refine BL07.ordinary_le hn hd ha' ?_ ?_
  · unfold anchor BD15.power Range52.edge ordinary
    push_cast
    exact le_of_eq (by ring)
  · rw [buchstabF_on_zero_three _ ha' (by exact_mod_cast hb)]
    refine div_le_div_of_nonneg_right ?_ ha'.le
    simpa using BD07.constant_upper

theorem sieve_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      (∑ t ∈ (early N).powersetCard 3, main N t) + 30 * totalErr N := by
  rw [moments_eq hn]
  refine le_trans ?_ (add_le_add le_rfl (error hn he))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_abs_self _

/-- Unordered triples cost at most a sixth of the cube of the prime mass. -/
theorem reciprocal (hn : threshold ≤ N) :
    (∑ t ∈ (early N).powersetCard 3, 1 / ((modulus t).totient : ℝ)) ≤ 0.013745891 := by
  have h := pow_le_pow_left₀ (Z10.mass_nonneg _ (BD05.early_prime N)) (BD05.early_mass hn) 3
  refine (Z10.layer_le _ (BD05.early_prime N) 3).trans ?_
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (by norm_num [Nat.factorial])

abbrev Triple := ℕ × ℕ × ℕ

/-- All six orderings occur in one fiber. Only the majorant counts repeated primes. -/
theorem ordered (S : Finset ℕ) (m : Finset ℕ → ℝ) (f : Triple → ℝ)
    (hf : ∀ x ∈ S ×ˢ S ×ˢ S, 0 ≤ f x)
    (h : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → m {p,q,r} ≤ f (p,q,r)) :
    6 * (∑ t ∈ S.powersetCard 3, m t) ≤ ∑ x ∈ S ×ˢ S ×ˢ S, f x := by
  let g (x : Triple) := ({x.1,x.2.1,x.2.2} : Finset ℕ)
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ S.powersetCard 3,
    ∑ x ∈ S ×ˢ S ×ˢ S with g x = t, f x) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < t.card by omega)
    obtain ⟨q,r,hqr,hrest⟩ := card_eq_two.mp
      (show (t.erase p).card = 2 by rw [card_erase_of_mem hp,hc])
    have hp' := notMem_erase p t
    rw [hrest, mem_insert, mem_singleton] at hp'
    obtain ⟨hpq,hpr⟩ := not_or.mp hp'
    have ht' : t = {p,q,r} := by rw [← hrest, insert_erase hp]
    rw [ht'] at hs ⊢
    have hpS := hs (mem_insert_self _ _)
    have hqS := hs (mem_insert_of_mem (mem_insert_self _ _))
    have hrS := hs (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    let A : Finset Triple := {(p,q,r),(p,r,q),(q,p,r),(q,r,p),(r,p,q),(r,q,p)}
    have ca : A.card = 6 := by
      simp [A, card_insert_of_notMem, hpq,hpr,hqr,Ne.symm hpq,Ne.symm hpr,hqr.symm]
    have sub : A ⊆ (S ×ˢ S ×ˢ S).filter (fun x => g x = {p,q,r}) := by
      intro x hx
      simp only [A, mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [g,hpS,hqS,hrS] <;> ext z <;> simp [or_comm,or_left_comm]
    refine le_trans (b := ∑ _x ∈ A, m {p,q,r}) (by rw [sum_const, ca, nsmul_eq_mul]; norm_num) ?_
    refine le_trans (sum_le_sum (s := A) (g := f) ?_)
      (sum_le_sum_of_subset_of_nonneg sub fun x hx _ => hf x (mem_filter.mp hx).1)
    rintro ⟨a,b,c⟩ hx
    obtain ⟨habc,he⟩ := mem_filter.mp (sub hx)
    simp only [mem_product] at habc
    rw [← he]
    apply h _ habc.1 _ habc.2.1 _ habc.2.2
    all_goals
      simp only [A, mem_insert, mem_singleton, Prod.mk.injEq] at hx
      grind
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hf x hx

private def weight (N : ℕ) (x : Triple) : ℝ :=
  (cap (Tables.level N x.1) (Tables.level N x.2.1) (Tables.level N x.2.2) : ℝ) *
    Z13.a x.1 * Z13.a x.2.1 * Z13.a x.2.2

/-- The arithmetic part of the price separates over three distinct primes. -/
theorem price_le (he : Even N) (hp : p ∈ early N)
    (hq : q ∈ early N) (hr : r ∈ early N) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {u : ℝ} (hu : Kernel53.factor true N ordinary (BE07.radius N {p,q,r}) ≤ u) :
    main N {p,q,r} ≤ (T09.X N * Q11.density (small N ordinary)) *
      (u * Z13.a p * Z13.a q * Z13.a r) := by
  have h : ∀ x ∈ ({p,q,r} : Finset ℕ), x.Prime := by
    intro x hx
    apply BD05.early_prime N
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hv : (1:ℝ) / (modulus {p,q,r}).totient = Z13.a p * (Z13.a q * Z13.a r) := by
    rw [← Z13.rho_eq h,Y05.rho,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),prod_pair hqr]
  have hprice := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have ha := mul_le_mul_of_nonneg_right hprice (mul_nonneg (local_nonneg hp)
    (mul_nonneg (local_nonneg hq) (local_nonneg hr)))
  refine le_trans ?_ (ha.trans_eq (by ring))
  rw [← hv]
  unfold main Ideal53.price
  exact le_of_eq (by ring)

private theorem numeric :
    (∑ i ∈ range 3, ∑ j ∈ range 3, ∑ k ∈ range 3,
      cap i j k * BL09.width i * BL09.width j * BL09.width k) ≤
        6 * (0.029441841 : ℚ) := by decide +kernel

private theorem mass (hn : threshold ≤ N) :
    (∑ x ∈ early N ×ˢ early N ×ˢ early N, weight N x) ≤ 6 * 0.029441841 := by
  have hn' := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at hn'
  have hm : ∀ p ∈ early N, Tables.level N p ∈ range 3 :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hb (i : ℕ) (hi : i ∈ range 3) :
      (early N).filter (fun p => Tables.level N p = i) = J12a.band N i := by
    ext p
    simp only [early, J12a.band, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt (mem_range.mp hi)⟩,h.2⟩⟩
  have h0 (i : ℕ) : 0 ≤ Z10.mass (J12a.band N i) :=
    Z10.mass_nonneg _ fun _ h => (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h1 (i : ℕ) (hi : i ∈ range 3) :
      Z10.mass (J12a.band N i) ≤ (BL09.width i:ℝ) :=
    BL09.band_numeric hn ((mem_range.mp hi).trans (by decide : 3 < 16))
  norm_num only [Rat.cast_ofScientific] at hn' ⊢
  refine le_trans ?_ hn'
  simp only [sum_product]
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm, ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun j hj => ?_
  rw [hb i hi, hb j hj]
  simp_rw [sum_comm (s := J12a.band N i) (t := early N)]
  rw [sum_comm, ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun k hk => ?_
  have hc := cap_nonneg (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk)
  have ha := mul_nonneg hc ((h0 i).trans (h1 i hi))
  refine le_trans ?_ (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (h1 i hi) hc)
    (h1 j hj) (h0 j) ha) (h1 k hk) (h0 k) (mul_nonneg ha ((h0 j).trans (h1 j hj))))
  rw [hb k hk]
  simp only [Z10.mass,mul_sum,sum_mul]
  refine sum_le_sum fun r hr => sum_le_sum fun q hq => sum_le_sum fun p hp => ?_
  simp only [weight,Z13.a,(mem_filter.mp hp).2,(mem_filter.mp hq).2,(mem_filter.mp hr).2,le_refl]

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, main N t) ≤
      0.029441841 * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h : 6 * (∑ t ∈ (early N).powersetCard 3, main N t) ≤
      X * (∑ x ∈ early N ×ˢ early N ×ˢ early N, weight N x) := by
    conv_rhs => rw [mul_sum]
    refine ordered _ _ _ ?_ ?_
    · rintro ⟨p,q,r⟩ hx
      simp only [mem_product] at hx
      obtain ⟨hp,hq,hr⟩ := hx
      have hc := cap_nonneg (mem_filter.mp hp).2 (mem_filter.mp hq).2 (mem_filter.mp hr).2
      exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg hc
        (local_nonneg hp)) (local_nonneg hq)) (local_nonneg hr))
    · intro p hp q hq r hr hpq hpr hqr
      exact price_le he hp hq hr hpq hpr hqr (factor hn (mem_filter.mp hp).2
        (mem_filter.mp hq).2 (mem_filter.mp hr).2 (mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩)
        (mem_filter.mpr ⟨(mem_filter.mp hq).1,rfl⟩) (mem_filter.mpr ⟨(mem_filter.mp hr).1,rfl⟩)
        hpq hpr hqr)
  change _ ≤ 0.029441841 * X
  linarith only [h, mul_le_mul_of_nonneg_left (mass hn) hX]

theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.379869023 * H N + 30 * totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left (BD10.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (sieve_bound hn he).trans (add_le_add ((main_bound hn he).trans ?_) le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.029441841)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (0.029441841:ℝ) * 1.000001 * 12.90234 ≤ 0.379869023) (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤ 0.379869024 * H N := by
  linarith only [explicit_error hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤ 0.379869024 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact bound hn he hb

end Article169.BG17
