import Side75A15
import Moment75

/-! Two anchors and two primes in band 1. Products are taken over unordered
pairs in each band. The price keeps the first size moment of both pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Next75A15
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Anchor57 Base59
open BQ16 (countAt)
open R74Quartic (wt)
open private Article169.BG17.early_facts from Route57.G17
open private Article169.BQ13.bands_disjoint Article169.BQ13.off_split from Route60.Q13
open private Article169.BQ04.pair_cover from Route60.Q04
attribute [local irreducible] Mertens52.eps
variable {N p i : ℕ} {u v t : Finset ℕ}
local notation "z" => (0.050899:ℝ)

def quad (N : ℕ) := ∑ p ∈ V20.survivors N,
  ((countAt N p 0).choose 2:ℝ) * ((countAt N p 1).choose 2:ℝ)

def singlePairs (N : ℕ) := ∑ p ∈ single N, ((countAt N p 1).choose 2:ℝ)

private def pairs (N i : ℕ) := (J12a.band N i).powersetCard 2
private def box (N : ℕ) := pairs N 0 ×ˢ pairs N 1
private def join (x : Finset ℕ × Finset ℕ) := x.1 ∪ x.2
private def window (N : ℕ) := (box N).image join

private theorem earlyMem (hi : i ≤ 1) (hp : p ∈ J12a.band N i) : p ∈ early N := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨ha,by omega⟩

private theorem pr (hi : i ≤ 1) (p : ℕ) (hp : p ∈ J12a.band N i) : p.Prime :=
  BD05.early_prime N p (earlyMem hi hp)

private theorem apart (hu : u ∈ pairs N 0) (hv : v ∈ pairs N 1) : Disjoint u v :=
  (Article169.BQ13.bands_disjoint (N:=N) (by decide : 0 ≠ 1)).mono
    (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1

private theorem sub (hu : u ∈ pairs N 0) (hv : v ∈ pairs N 1) : u ∪ v ⊆ early N :=
  union_subset (fun _ h ↦ earlyMem (by decide : 0 ≤ 1) ((mem_powersetCard.mp hu).1 h))
    (fun _ h ↦ earlyMem le_rfl ((mem_powersetCard.mp hv).1 h))

private theorem inj (N : ℕ) : Set.InjOn join ↑(box N) := by
  rintro ⟨u,v⟩ h ⟨a,b⟩ h' he
  obtain ⟨hu,hv⟩ := mem_product.mp (show (u,v) ∈ box N from h)
  obtain ⟨ha,hb⟩ := mem_product.mp (show (a,b) ∈ box N from h')
  change u ∪ v = a ∪ b at he
  have hx := disjoint_left.mp (apart hu hb)
  have hy := disjoint_left.mp (apart ha hv)
  have e (p : ℕ) : p ∈ u ∨ p ∈ v ↔ p ∈ a ∨ p ∈ b := by
    rw [← mem_union,he,mem_union]
  apply Prod.ext <;> dsimp <;> ext p
  · exact ⟨fun h ↦ ((e p).mp (.inl h)).resolve_right (hx h),
      fun h ↦ ((e p).mpr (.inl h)).resolve_right (hy h)⟩
  · exact ⟨fun h ↦ ((e p).mp (.inr h)).resolve_left (fun z' ↦ hy z' h),
      fun h ↦ ((e p).mpr (.inr h)).resolve_left (fun z' ↦ hx z' h)⟩

private theorem transpose (N : ℕ) : quad N =
    ∑ t ∈ window N, V04.restricted N ordinary (fun _ ↦ 1) (modulus t) := by
  rw [window,sum_image (inj N)]
  simp only [quad,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := box N)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_boole, countAt, countAt, ← card_powersetCard, ← card_powersetCard,
    ← Nat.cast_mul, ← card_product]
  congr 2
  ext ⟨u,v⟩
  rw [mem_product,mem_filter]
  constructor
  · rintro ⟨hu,hv⟩
    obtain ⟨su,cu⟩ := mem_powersetCard.mp hu
    obtain ⟨sv,cv⟩ := mem_powersetCard.mp hv
    have ha : u ∈ pairs N 0 := mem_powersetCard.mpr ⟨su.trans (filter_subset _ _),cu⟩
    have hb : v ∈ pairs N 1 := mem_powersetCard.mpr ⟨sv.trans (filter_subset _ _),cv⟩
    refine ⟨mem_product.mpr ⟨ha,hb⟩,(Q10.forall_dvd_iff_prod_dvd (u ∪ v) (N-p)
      (fun q hq ↦ BD05.early_prime N q (sub ha hb hq))).mp ?_⟩
    exact fun q hq ↦ (mem_union.mp hq).elim (fun h ↦ (mem_filter.mp (su h)).2)
      (fun h ↦ (mem_filter.mp (sv h)).2)
  · rintro ⟨h,hd⟩
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have hh := (Q10.forall_dvd_iff_prod_dvd (u ∪ v) (N-p)
      (fun q hq ↦ BD05.early_prime N q (sub ha hb hq))).mpr hd
    obtain ⟨su,cu⟩ := mem_powersetCard.mp ha
    obtain ⟨sv,cv⟩ := mem_powersetCard.mp hb
    exact ⟨mem_powersetCard.mpr ⟨fun q hq ↦ mem_filter.mpr
      ⟨su hq,hh q (mem_union_left _ hq)⟩,cu⟩,mem_powersetCard.mpr ⟨fun q hq ↦
        mem_filter.mpr ⟨sv hq,hh q (mem_union_right _ hq)⟩,cv⟩⟩

private theorem eligible (hn : threshold ≤ N) (ht : t ∈ window N) :
    ∃ l, t ∈ Scheme53.eligible N l := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have he (p : ℕ) (hp : p ∈ join (a,b)) := sub ha hb hp
  let l := Core53.labels (Tables.level N) (join (a,b))
  have hh : l.headD 0 < 100 := by
    have hu : ∀ i ∈ l, i < 3 := by
      intro i hi
      simp only [l,Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hi
      obtain ⟨p,hp,rfl⟩ := hi
      exact (mem_filter.mp (he p hp)).2
    generalize l = w at hu ⊢
    cases w with
    | nil => decide
    | cons r s => exact (hu r (by simp)).trans (by decide : 3 < 100)
  have htag : Core53.tag N l = Tables.level N :=
    funext fun _ ↦ ite_eq_right (not_le_of_gt hh)
  refine ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩,?_⟩⟩
  · exact fun p hp ↦ mem_filter.mpr ⟨(Article169.BG17.early_facts hn (he p hp)).1,
      ((mem_filter.mp (he p hp)).2).trans (by decide : 3 < 16)⟩
  · exact congrArg (fun f ↦ Core53.labels f (join (a,b))) htag
  · exact fun p hp ↦ (Article169.BG17.early_facts hn (he p hp)).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun p hp ↦
      (Article169.BG17.early_facts hn (he p hp)).2.2

private theorem weight (hu : u ∈ pairs N 0) (hv : v ∈ pairs N 1) :
    wt (u ∪ v) = wt u * wt v := by
  have hd := apart hu hv
  have hc : Nat.Coprime (modulus u) (modulus v) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes (pr (by decide : 0 ≤ 1) p ((mem_powersetCard.mp hu).1 hp))
      (pr le_rfl q ((mem_powersetCard.mp hv).1 hq))).mpr
        (fun e ↦ disjoint_left.mp hd hp (e.symm ▸ hq))
  rw [wt,wt,wt,show modulus (u ∪ v) = modulus u * modulus v from prod_union hd,
    Nat.totient_mul hc,Nat.cast_mul]
  simp only [one_div,mul_inv]

private def g (N : ℕ) (x : ℝ) (p : ℕ) := V04.size N p - x
private def ex (N : ℕ) (x : ℝ) (u : Finset ℕ) := ∑ p ∈ u, g N x p
private def delta (N : ℕ) (t : Finset ℕ) :=
  (∑ p ∈ t, V04.size N p) - (2 * ordinary + 0.21)
private def tariff (N : ℕ) (t : Finset ℕ) := 1.566 + 30.76 * delta N t

private theorem band1 (hp : p ∈ J12a.band N 1) :
    0.105 ≤ V04.size N p ∧ V04.size N p ≤ 0.1195 := by
  have hl := (mem_filter.mp hp).2
  have h1 := (V18.le_level_iff (N:=N) (q:=p) (j:=1) (by decide) (by decide)).mp hl.ge
  have h2 := lt_of_not_ge (fun h ↦ (show Tables.level N p < 2 by omega).not_ge
    ((V18.le_level_iff (by decide : 1 ≤ 2) (by decide)).mpr h))
  change (((21/200:ℚ):ℝ)) ≤ V04.size N p at h1
  change V04.size N p < ((239/2000:ℚ):ℝ) at h2
  norm_num at h1 h2
  constructor <;> linarith only [h1,h2]

private theorem split_delta (hu : u ∈ pairs N 0) (hv : v ∈ pairs N 1) :
    delta N (u ∪ v) = ex N ordinary u + ex N 0.105 v := by
  unfold delta ex g
  rw [sum_union (apart hu hv),sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,(mem_powersetCard.mp hu).2,(mem_powersetCard.mp hv).2]
  push_cast
  ring

private theorem bounds (ht : t ∈ window N) :
    0 ≤ delta N t ∧ delta N t ≤ 0.449 - (2 * ordinary + 0.21) := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have h0 := sum_le_sum (s:=a) fun _ h ↦ (BM19.band_size ((mem_powersetCard.mp ha).1 h)).2.le
  have h1 := sum_le_sum (s:=b) fun _ h ↦ (band1 ((mem_powersetCard.mp hb).1 h)).2
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ha).2] at h0
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hb).2] at h1
  rw [join]
  constructor
  · rw [split_delta ha hb]
    exact add_nonneg (sum_nonneg fun _ h ↦ sub_nonneg.mpr
      (BM19.band_size ((mem_powersetCard.mp ha).1 h)).1) (sum_nonneg fun _ h ↦
        sub_nonneg.mpr (band1 ((mem_powersetCard.mp hb).1 h)).1)
  · rw [delta,sum_union (apart ha hb)]
    push_cast at h0 h1
    linarith only [h0,h1]

private theorem level (hn : threshold ≤ N) (ht : t ∈ window N) :
    Kernel53.level N z (BE07.radius N t) =
      (N:ℝ)^(0.499899 - (2 * ordinary + 0.21 + delta N t)) ∧
    (modulus t:ℝ) * Kernel53.level N z (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have ht' : t ⊆ early N := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
    exact sub (mem_product.mp hab).1 (mem_product.mp hab).2
  have hpow : (modulus t:ℝ) = (N:ℝ)^(2 * ordinary + 0.21 + delta N t) := by
    rw [modulus,Nat.cast_prod,delta,add_sub_cancel,Real.rpow_sum_of_pos h0]
    refine prod_congr rfl fun p h ↦ ?_
    have hp : (0:ℝ) < p := by exact_mod_cast (BD05.early_prime N p (ht' h)).pos
    rw [V04.size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',exp_log hp]
  rw [Kernel53.level,Core53.z,BE07.radius,hpow,← rpow_sub h0,max_eq_right
    (rpow_le_rpow_of_exponent_le hN.le (by linarith only [(bounds ht).2]))]
  rw [← rpow_add h0,add_sub_cancel]
  exact ⟨rfl,le_rfl⟩

private theorem factor (hn : threshold ≤ N) (ht : t ∈ window N) :
    Kernel53.factor true N z (BE07.radius N t) ≤ tariff N t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hl,hu⟩ := bounds ht
  let s := (0.499899 - (2 * ordinary + 0.21 + delta N t)) / z
  have hs : log (Kernel53.level N z (BE07.radius N t)) / log (Core53.z N z) = s := by
    rw [(level hn ht).1,Core53.z,log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 0 < s := div_pos (by linarith only [hu]) (by norm_num)
  have ht' : s ≤ 3 := by
    unfold s ordinary
    rw [div_le_iff₀ (by norm_num : 0 < z)]
    linarith only [hl]
  simp only [Kernel53.factor,ite_true,hs,tariff]
  rw [buchstabF_on_zero_three _ hp ht',← le_sub_iff_add_le,div_le_iff₀ hp]
  refine le_trans BP15.constant_upper ?_
  have h := mul_nonneg hl (sub_nonneg.mpr hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left Positive54.eps_small (1.566+30.76*delta N t)) hp.le)
  unfold s ordinary
  unfold ordinary at h hu
  norm_num at h hu ⊢
  linarith only [h,hl,hu]

private theorem scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N z) ≤ 22.063 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd : Q11.density (small N z) ≤ 22.062 * CN N / log N := by
    rw [le_div_iff₀ hl]
    exact (BD10.density_upper hn he (by norm_num : 0.01 ≤ z)
      (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) hc.le)
  refine ((mul_le_mul_of_nonneg_left hd (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A10.mass_le hn) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (1.000000000001:ℝ) * 22.062 ≤ 22.063) (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

private theorem moment1 (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 1, g N 0.105 p * Z13.a p) ≤ 0.000917618 := by
  have hm := BE15.moment hn (by decide : 1 < 16)
  rw [show Range52.edge 1 = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (1+1) = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD]] at hm
  have hl : 0.129356020 ≤ ∑ p ∈ J12a.band N 1, Z13.a p := BD11.band1 hn
  have hu : (∑ p ∈ J12a.band N 1, V04.size N p * Z13.a p) ≤ 0.1195 - 0.105 + 1/10^12 := by
    simpa only [V04.size, Z13.a, mul_one_div] using hm
  simp only [g,sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [hl,hu]

private theorem moments {x L M : ℝ} (hi : i ≤ 1)
    (hg : ∀ p ∈ J12a.band N i, x ≤ V04.size N p)
    (hm : Z10.mass (J12a.band N i) ≤ M)
    (hl : (∑ p ∈ J12a.band N i, g N x p * Z13.a p) ≤ L) (hl0 : 0 ≤ L) :
    (∑ t ∈ pairs N i, wt t) ≤ M^2/2 ∧
    (∑ t ∈ pairs N i, ex N x t * wt t) ≤ L * M := by
  have layer (k : ℕ) : (∑ t ∈ (J12a.band N i).powersetCard k, wt t) ≤
      M^k / (k.factorial:ℝ) :=
    (Z10.layer_le _ (pr hi) k).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Z10.mass_nonneg _ (pr hi)) hm k) (Nat.cast_nonneg _))
  constructor
  · simpa [Nat.factorial,pairs] using layer 2
  have hx := R74Marked.mark (pr hi) (g := g N x) (fun p hp ↦ sub_nonneg.mpr
    (hg p hp)) 1 (fun _ ↦ (1:ℝ)) (fun _ _ ↦ zero_le_one)
  have h1 := layer 1
  simp only [one_mul,mul_one] at hx
  simp [Nat.factorial] at h1
  exact hx.trans (mul_le_mul hl h1 (sum_nonneg fun _ _ ↦ by positivity) hl0)

private theorem integrated (hn : threshold ≤ N) :
    (∑ t ∈ window N, tariff N t * wt t) ≤ 0.000374 := by
  have h0 : Z10.mass (J12a.band N 0) ≤ 0.187682164 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have h1 : Z10.mass (J12a.band N 1) ≤ 0.129356022 :=
    (BL09.band_numeric hn (by decide : 1 < 16)).trans (by norm_num [BL09.width,List.getD])
  obtain ⟨a,b⟩ := moments (by decide : 0 ≤ 1) (fun _ hp ↦ (BM19.band_size hp).1) h0
    (R71A14.moment_refined hn) (by norm_num)
  obtain ⟨c,d⟩ := moments le_rfl (fun _ hp ↦ (band1 hp).1) h1 (moment1 hn) (by norm_num)
  have hw (i : ℕ) : 0 ≤ ∑ t ∈ pairs N i, wt t := sum_nonneg fun _ _ ↦ by unfold wt; positivity
  have h := mul_le_mul a c (hw 1) (by norm_num)
  have k := mul_le_mul b c (hw 1) (by norm_num)
  have l := mul_le_mul d a (hw 0) (by norm_num)
  rw [window,sum_image (inj N),box,sum_product]
  have eq : (∑ u ∈ pairs N 0, ∑ v ∈ pairs N 1, tariff N (u ∪ v) * wt (u ∪ v)) =
      1.566 * ((∑ u ∈ pairs N 0, wt u) * ∑ v ∈ pairs N 1, wt v) +
      30.76 * (((∑ u ∈ pairs N 0, ex N ordinary u * wt u) * ∑ v ∈ pairs N 1, wt v) +
        ((∑ u ∈ pairs N 0, wt u) * ∑ v ∈ pairs N 1, ex N 0.105 v * wt v)) := by
    simp only [sum_mul]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
    rw [tariff,split_delta hu hv,weight hu hv]
    ring
  change (∑ u ∈ pairs N 0, ∑ v ∈ pairs N 1, tariff N (u ∪ v) * wt (u ∪ v)) ≤ _
  rw [eq]
  linarith only [h,k,l]

theorem upper0011 (hn : threshold ≤ N) (he : Even N) :
    quad N ≤ 0.008252 * H N + 3.9 * totalErr N := by
  rw [transpose]
  refine (Cut70.upper (s := window N) (D := BE07.radius N)
    hn he (by norm_num : 0 < z) (by norm_num [ordinary])
    (fun _ ht ↦ eligible hn ht) (fun _ ht ↦ (level hn ht).2)).trans (add_le_add ?_ le_rfl)
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z).le
  have h := mul_le_mul (integrated hn) (scale hn he) hx (by norm_num)
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold Ideal53.price
    unfold wt at hw ⊢
    convert hw using 1
    ring
  · linarith only [P13.hpos (above hn)]

theorem one_le_side (hp : p ∈ V20.survivors N) : countAt N p 1 ≤ Base60.b N p := by
  rw [BQ01.card hp,Article169.BQ13.off_split]
  exact Nat.le_add_right _ _

private theorem cap (hp : p ∈ V20.survivors N) (ha : countAt N p 0 = 1) :
    (countAt N p 1).choose 2 ≤ 28 :=
  Nat.choose_le_choose 2 ((one_le_side hp).trans (BQ04.side_cap hp ha) : countAt N p 1 ≤ 8)

/-- Only non-singletons cost two copies of the mixed fourth moment.
Single exceptional points cost at most 28 pairs each. -/
theorem isolate (hn : threshold ≤ N) :
    Fine66.tri N 0 1 - 2 * quad N - 56 * (H N / 10^150) ≤ singlePairs N := by
  let f (p : ℕ) := if countAt N p 0 = 1 then ((countAt N p 1).choose 2:ℝ) else 0
  have h : Fine66.tri N 0 1 ≤ (∑ p ∈ V20.survivors N, f p) + 2 * quad N := by
    rw [Fine66.tri,quad,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    by_cases ha : countAt N p 0 = 1
    · simp [f,ha]
    unfold f
    rw [ite_eq_right ha,zero_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Article169.BQ04.pair_cover ha) (Nat.cast_nonneg _)
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hx := sum_le_sum (s := V20.survivors N \ Base57.clean N) (g := fun _ ↦ (28:ℝ))
    (f := f) fun p hp ↦ by
      unfold f
      split
      · next ha => exact_mod_cast cap (mem_sdiff.mp hp).1 ha
      · norm_num
  rw [sum_sdiff_eq_sub hc,sum_const,nsmul_eq_mul] at hx
  have he : singlePairs N = ∑ p ∈ Base57.clean N, f p := by
    rw [singlePairs,single,sum_filter]
    rfl
  linarith only [h,hx,he,BN09.exceptional_card hn]

theorem single_lower (hn : threshold ≤ N) (he : Even N) :
    Fine66.tri N 0 1 - 0.016504 * H N - 7.8 * totalErr N - 56 * (H N / 10^150)
      ≤ singlePairs N := by
  linarith only [isolate hn,upper0011 hn he]

theorem collision_lower (hn : threshold ≤ N) (he : Even N) :
    Fine66.tri N 0 1 - 0.016504 * H N - 7.8 * totalErr N - 56 * (H N / 10^150)
      ≤ 28 * ((Side75A15.collisions N).card:ℝ) := by
  refine (single_lower hn he).trans ?_
  rw [singlePairs,Side75A15.collisions,← sum_boole,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  split
  · rw [mul_one]
    exact_mod_cast cap hv (mem_filter.mp hp).2
  · next h =>
    rw [Nat.choose_eq_zero_of_lt ((one_le_side hv).trans_lt (lt_of_not_ge h))]
    simp

open private Article169.Side75A15.on_single Article169.Side75A15.pos
  Article169.Side75A15.clean Article169.Side75A15.sub from Side75A15

private theorem gain_point (hn : threshold ≤ N) (hp : p ∈ single N) :
    0.2249 * ((countAt N p 1).choose 2:ℝ) ≤
      Recovery67.extra N p + (589/1698) * Base60.b N p := by
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  have hk := (one_le_side hv).trans (BQ04.side_cap hv (mem_filter.mp hp).2)
  by_cases h : countAt N p 1 < 2
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]
    exact add_nonneg (Recovery67.nonnegative hn (mem_filter.mp hp).1) (by positivity)
  have hi := Article169.Side75A15.on_single hn hp
  have hl : -1 + 0.56537 * Base60.b N p ≤ Recovery67.extra N p := by
    split at hi <;> linarith only [hi]
  have hb : (countAt N p 1:ℝ) ≤ Base60.b N p := by exact_mod_cast one_le_side hv
  have le : 2 ≤ countAt N p 1 := by omega
  generalize countAt N p 1 = k at hk hb le ⊢
  interval_cases k <;> norm_num [Nat.choose] <;> push_cast at hb <;> linarith only [hl,hb]

theorem gain (hn : threshold ≤ N) :
    0.2249 * singlePairs N + R70A15.outside N ≤
      Finish67.spill N + (589/1698) * Side75A15.unusedHits N := by
  have hs := Article169.Side75A15.sub N
  have hc := Article169.Side75A15.clean N
  have hz : (∑ p ∈ R66A13.both N, ((countAt N p 1).choose 2:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    have hv := (mem_inter.mp (hc (hs hp))).1
    have ht := (one_le_side hv).trans (Side75A15.positive_at_most_one hn
      (Article169.Side75A15.pos hp))
    rw [Nat.choose_eq_zero_of_lt (show countAt N p 1 < 2 by omega),Nat.cast_zero]
  have h := sum_le_sum (s:=single N \ R66A13.both N) fun p hp ↦ gain_point hn (mem_sdiff.mp hp).1
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_sdiff_eq_sub hs,hz,sub_zero,
    sum_sdiff_eq_sub hs,← Side75A15.unusedHits] at h
  rw [Finish67.spill,R70A15.outside,← R66A13.both,sum_sdiff_eq_sub (hs.trans hc),
    sum_sdiff_eq_sub hc,singlePairs]
  linarith only [h]

theorem floor011 (hn : threshold ≤ N) (he : Even N) :
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N +
      0.2249 * (Fine66.tri N 0 1 - 2 * quad N - 56 * (H N / 10^150)) <
      ((Band59.short N).card:ℝ) := by
  have ht := Sieve74.rank_floor hn he
  unfold Rank70.debit Finish67.charge at ht
  unfold Reduction74.cost
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  linarith only [ht,gain hn,isolate hn,Side75A15.unused_refund N,R71A12.mixed_lower hn he,
    Panel74.priced hn he,hs,P13.hpos (above hn)]

/-- Interface for any lower sieve on 011.  No sign assumption on the
input bound is required.  The maximum protects the original panel floor. -/
theorem of_lower011 (hn : threshold ≤ N) (he : Even N) {L : ℝ}
    (hl : L ≤ Fine66.tri N 0 1) :
    let credit := max 0 (L - 0.016504 * H N - 7.8 * totalErr N - 56 * (H N / 10^150))
    credit ≤ singlePairs N ∧
    credit ≤ 28 * ((Side75A15.collisions N).card:ℝ) ∧
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N +
      0.2249 * credit < (D b170 N:ℝ) := by
  dsimp only
  refine ⟨max_le (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (by linarith only [hl,single_lower hn he]),max_le (by positivity)
    (by linarith only [hl,collision_lower hn he]),?_⟩
  rcases le_total (L - 0.016504 * H N - 7.8 * totalErr N - 56 * (H N / 10^150)) 0 with h|h
  · rw [max_eq_left h,mul_zero,add_zero]
    exact Sieve74.floor_count hn he (by norm_num [Band59.index,b170])
  · rw [max_eq_right h]
    refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
      (by norm_num [Band59.index,b170])))
    linarith only [hl,upper0011 hn he,floor011 hn he]

#print axioms upper0011
#print axioms isolate
#print axioms collision_lower
#print axioms gain
#print axioms floor011
#print axioms of_lower011
end Article169.Next75A15
