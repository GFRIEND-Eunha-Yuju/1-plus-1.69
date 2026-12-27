import Cut70
import Route59.P05

/-! The fourth binomial moment of first-band hits. Use a smaller sifting
cutoff to keep all quadruples. The level varies with their product. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.Quartic70
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BM17.in_early from Route57.M17
open private Article169.BG17.early_facts from Route57.G17
open private Article169.BP05.moment Article169.BP05.gap from Route59.P05
attribute [local irreducible] Mertens52.eps
variable {N p : ℕ} {t : Finset ℕ}
local notation "z" => (0.079899:ℝ)
local notation "A" => (1.8752826:ℝ)
local notation "B" => (23.470651:ℝ)

def window (N : ℕ) := (J12a.band N 0).powersetCard 4
def fourth (N : ℕ) := ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 4 : ℝ)
def excess (N : ℕ) (t : Finset ℕ) := ∑ p ∈ t, (V04.size N p - ordinary)

/-- The anchor set selects exactly the hitting primes in the first band. -/
theorem anchor_eq (N : ℕ) :
    (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 4 : ℝ)) =
    ∑ t ∈ (J12a.band N 0).powersetCard 4, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  simp only [← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := (J12a.band N 0).powersetCard 4)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole,← card_powersetCard]
  have hpr (q : ℕ) (hq : q ∈ J12a.band N 0) := BD05.early_prime N q (Article169.BM17.in_early hq)
  congr 2
  ext t
  rw [mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    have h : t ⊆ J12a.band N 0 := hs.trans (filter_subset _ _)
    exact ⟨⟨h,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => hpr q (h hq))).mp
      (fun _ hq => (mem_filter.mp (hs hq)).2)⟩
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => hpr q (hs hq))).mpr hd
    exact ⟨fun q hq => mem_filter.mpr ⟨hs hq,h q hq⟩,hc⟩


theorem eligible (hn : threshold ≤ N) (ht : t ∈ window N) :
    ∃ l, t ∈ Scheme53.eligible N l := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have he (p : ℕ) (hp : p ∈ t) := Article169.BM17.in_early (hs hp)
  let l := Core53.labels (Tables.level N) t
  have hh : l.headD 0 < 100 := by
    have hu : ∀ i ∈ l, i < 3 := by
      intro i hi
      simp only [l,Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hi
      obtain ⟨p,hp,rfl⟩ := hi
      exact (mem_filter.mp (he p hp)).2
    generalize l = w at hu ⊢
    cases w with
    | nil => decide
    | cons a b => exact (hu a (by simp)).trans (by decide : 3 < 100)
  have htag : Core53.tag N l = Tables.level N :=
    funext fun _ ↦ ite_eq_right (not_le_of_gt hh)
  refine ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩,?_⟩⟩
  · exact fun p hp ↦ mem_filter.mpr ⟨(Article169.BG17.early_facts hn (he p hp)).1,
      ((mem_filter.mp (he p hp)).2).trans (by decide : 3 < 16)⟩
  · exact congrArg (fun f ↦ Core53.labels f t) htag
  · exact fun p hp ↦ (Article169.BG17.early_facts hn (he p hp)).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun p hp ↦
      (Article169.BG17.early_facts hn (he p hp)).2.2

theorem size_sum (ht : t ∈ window N) :
    0 ≤ excess N t ∧ excess N t ≤ 0.42 - 4 * ordinary := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  refine ⟨sum_nonneg fun p hp ↦ sub_nonneg.mpr (BM19.band_size (hs hp)).1,?_⟩
  have h := sum_le_sum (s := t) fun p hp ↦
    sub_le_sub_right (BM19.band_size (hs hp)).2.le ordinary
  rw [sum_const,nsmul_eq_mul,hc] at h
  unfold excess
  refine h.trans ?_
  norm_num; linarith

theorem power (hn : threshold ≤ N) (ht : t ∈ window N) :
    (modulus t:ℝ) = (N:ℝ)^(4 * ordinary + excess N t) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have hp (p : ℕ) (h : p ∈ t) : (0:ℝ) < p := by
    exact_mod_cast (BD05.early_prime N p (Article169.BM17.in_early (hs h))).pos
  rw [modulus,Nat.cast_prod,excess,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat,
    add_sub_cancel,Real.rpow_sum_of_pos h0]
  refine prod_congr rfl fun p h ↦ ?_
  rw [V04.size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',exp_log (hp p h)]

theorem level_eq (hn : threshold ≤ N) (ht : t ∈ window N) :
    Kernel53.level N z (BE07.radius N t) =
      (N:ℝ)^(0.499899 - (4 * ordinary + excess N t)) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Kernel53.level,BE07.radius,power hn ht,← rpow_sub (zero_lt_one.trans hN)]
  exact max_eq_right (rpow_le_rpow_of_exponent_le hN.le (by linarith only [(size_sum ht).2]))

theorem support (hn : threshold ≤ N) (ht : t ∈ window N) :
    (modulus t:ℝ) * Kernel53.level N z (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [level_eq hn ht,power hn ht,← rpow_add (zero_lt_one.trans hN),add_sub_cancel]

theorem factor (hn : threshold ≤ N) (ht : t ∈ window N) :
    Kernel53.factor true N z (BE07.radius N t) ≤ A + B * excess N t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hl,hu⟩ := size_sum ht
  let s := (0.499899 - (4 * ordinary + excess N t)) / z
  have hs : log (Kernel53.level N z (BE07.radius N t)) / log (Core53.z N z) = s := by
    rw [level_eq hn ht,Core53.z,log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 0 < s := div_pos (by linarith only [hu]) (by norm_num)
  have ht' : s ≤ 3 := by
    unfold s ordinary
    rw [div_le_iff₀ (by norm_num : 0 < z)]
    linarith only [hl]
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hp ht',← le_sub_iff_add_le,div_le_iff₀ hp]
  refine le_trans BP15.constant_upper ?_
  have h := mul_nonneg hl (sub_nonneg.mpr hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left Positive54.eps_small (A+B*excess N t)) hp.le)
  unfold s ordinary
  unfold ordinary at h hu
  norm_num at h hu ⊢
  linarith only [h,hl,hu]

/-- Mark one of the four primes. Deleting it gives a triple without that
prime, whose unsigned reciprocal mass is bounded by the full third layer. -/
theorem weighted_layer (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p) :
    (∑ t ∈ S.powersetCard 4, (∑ p ∈ t, g p) * (1 / ((modulus t).totient:ℝ))) ≤
    (∑ p ∈ S, g p * Z13.a p) * Z10.layer S 3 := by
  have e (t : Finset ℕ) (ht : t ∈ S.powersetCard 4) :
      (∑ p ∈ t, g p) * (1 / ((modulus t).totient:ℝ)) =
        ∑ p ∈ S, g p * (if p ∈ t then 1 / ((modulus t).totient:ℝ) else 0) := by
    rw [sum_mul]
    simp only [mul_ite,mul_zero,← sum_filter]
    have h : S.filter (fun p ↦ p ∈ t) = t := by
      ext p
      exact mem_filter.trans ⟨fun hp ↦ hp.2, fun hp ↦ ⟨(mem_powersetCard.mp ht).1 hp,hp⟩⟩
    rw [h]
  rw [sum_congr rfl e,sum_comm,sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hg p hp)
  have hf : (S.powersetCard 4).filter (fun t ↦ p ∉ t) = (S.erase p).powersetCard 4 := by
    ext t
    simp only [mem_filter,mem_powersetCard]
    constructor
    · exact fun h ↦ ⟨fun q hq ↦ mem_erase.mpr ⟨by rintro rfl; exact h.2 hq,h.1.1 hq⟩, h.1.2⟩
    · exact fun h ↦ ⟨⟨h.1.trans (erase_subset _ _),h.2⟩,fun hv ↦ notMem_erase _ _ (h.1 hv)⟩
  have hsum := sum_filter_add_sum_filter_not (S.powersetCard 4)
    (fun t ↦ p ∈ t) (fun t ↦ 1 / ((modulus t).totient:ℝ))
  rw [hf] at hsum
  have h' := Z10.layer_insert (hS p hp) (notMem_erase p S)
    (fun q hq ↦ hS q (mem_of_mem_erase hq)) 3
  rw [insert_erase hp] at h'
  have hsub : (S.erase p).powersetCard 3 ⊆ S.powersetCard 3 := by
    exact fun t ht ↦ mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp ht).1.trans (erase_subset _ _),(mem_powersetCard.mp ht).2⟩
  have hl : Z10.layer (S.erase p) 3 ≤ Z10.layer S 3 :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ Z13.a p from div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast (hS p hp).one_le))))
  rw [← sum_filter]
  change _ + Z10.layer (S.erase p) 4 = Z10.layer S 4 at hsum
  unfold Z13.a
  linarith only [hsum,h']

theorem integrated (hn : threshold ≤ N) :
    (∑ t ∈ window N, (A + B * excess N t) * (1 / ((modulus t).totient:ℝ))) ≤
      0.000139191212 := by
  have pr (p : ℕ) (hp : p ∈ J12a.band N 0) := BD05.early_prime N p (Article169.BM17.in_early hp)
  have hu : Z10.mass (J12a.band N 0) ≤ 0.187682164 := by
    refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
    norm_num [BL09.width,List.getD]
  have ht (k : ℕ) : Z10.layer (J12a.band N 0) k ≤ 0.187682164^k / (k.factorial:ℝ) :=
    (Z10.layer_le _ pr k).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Z10.mass_nonneg _ pr) hu k) (Nat.cast_nonneg _))
  have hh := weighted_layer _ pr (fun p ↦ V04.size N p - ordinary)
    (fun p hp ↦ sub_nonneg.mpr (BM19.band_size hp).1)
  have hz : 0 ≤ Z10.layer (J12a.band N 0) 3 := sum_nonneg fun _ _ ↦ by positivity
  have h := hh.trans (mul_le_mul (Article169.BP05.moment hn) (ht 3) hz (by norm_num))
  have h4 := ht 4
  norm_num [Nat.factorial] at h h4
  unfold window excess
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  unfold Z10.layer at h4
  norm_num at h4 ⊢
  linarith only [h,h4]

theorem scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N z) ≤ 14.05423121693 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd : Q11.density (small N z) ≤ 14.054231216912 * CN N / log N := by
    rw [le_div_iff₀ hl]
    exact (BD10.density_upper hn he (by norm_num : 0.01 ≤ z)
      (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) hc.le)
  refine ((mul_le_mul_of_nonneg_left hd (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A10.mass_le hn) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (1.000000000001:ℝ) * 14.054231216912 ≤ 14.05423121693)
    (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

theorem main (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ window N, Ideal53.price true N (modulus t) z (BE07.radius N t) (T09.X N)) ≤
    0.001956225477 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z).le
  have h := mul_le_mul (integrated hn) (scale hn he) hx (by norm_num)
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (factor hn ht)
      (by positivity : (0:ℝ) ≤ 1 / ((modulus t).totient:ℝ))) hx
    unfold Ideal53.price
    convert hw using 1; ring
  · linarith only [P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) :
    fourth N ≤ 0.001956225477 * H N + 3.9 * totalErr N := by
  rw [fourth,anchor_eq]
  exact (Cut70.upper (s := window N) (D := BE07.radius N) hn he (by norm_num : 0 < z)
    (by norm_num [ordinary]) (fun _ ht ↦ eligible hn ht) (fun _ ht ↦ support hn ht)).trans
      (add_le_add (main hn he) le_rfl)

end Article169.Quartic70
#print axioms Article169.Quartic70.anchor_eq
#print axioms Article169.Quartic70.eligible
#print axioms Article169.Quartic70.size_sum
#print axioms Article169.Quartic70.power
#print axioms Article169.Quartic70.level_eq
#print axioms Article169.Quartic70.support
#print axioms Article169.Quartic70.factor
#print axioms Article169.Quartic70.weighted_layer
#print axioms Article169.Quartic70.integrated
#print axioms Article169.Quartic70.scale
#print axioms Article169.Quartic70.main
#print axioms Article169.Quartic70.bound
