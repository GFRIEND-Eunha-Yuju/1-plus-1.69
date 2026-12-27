import Fine66

/-! Quadrature for the mixed triple moments used by Fine66. The unordered
pair in a mixed moment costs a factor two, a pure triple costs six. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Fine66
open Finset Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ11.slots Article169.BQ11.early Article169.BQ11.partition from Route60.Q11
open private Article169.BQ14.Cover Article169.BQ14.value Article169.BQ14.scaled
  Article169.BQ14.transpose Article169.BQ14.support Article169.BQ14.moment
  Article169.BQ14.integrated Article169.BQ14.mainSum from Route60.Q14
open private Article169.BP17.major Article169.BP17.axis Article169.BP17.factor
  Article169.BP17.size_bounds Article169.BP17.f_nonneg from Route59.P17
open private Article169.BN17.actual Article169.BN17.ap_nonneg from Route58.N17
variable {N i j : ℕ} {S I : Finset ℕ}
local notation "sl" => Article169.BQ11.slots

private theorem cover (hn : threshold ≤ N) (hi : i < 3) :
    Article169.BQ14.Cover N (J12a.band N i) (sl i) := by
  refine ⟨filter_subset _ _, fun _ h ↦ Article169.BQ11.early hi h,fun p hp ↦ ?_⟩
  rw [Article169.BQ11.partition hn hi] at hp
  exact mem_biUnion.mp hp

private theorem mixed (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3)
    (hne : i ≠ j) {v : ℚ} {c : ℝ}
    (hv : Article169.BQ14.value (sl i) (sl j) ≤ v)
    (hv0 : 0 ≤ (v : ℝ)) (hc : 12.902353 * (v : ℝ) ≤ 2 * c) :
    tri N i j ≤ c * H N + 3 * totalErr N := by
  have hs := cover hn hi
  have ht := cover hn hj
  have hd : Disjoint (J12a.band N i) (J12a.band N j) :=
    disjoint_left.mpr fun _ hp hq ↦ hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  change Article169.BQ14.moment N (J12a.band N i) (J12a.band N j) ≤ _
  rw [Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  exact (BM17.sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)).trans
    (add_le_add (Article169.BQ14.scaled hn he hs ht hd hv hv0 hc) le_rfl)

theorem tri01 (hn : threshold ≤ N) (he : Even N) :
    tri N 0 1 ≤ 0.0349854523319 * H N + 3 * totalErr N :=
  mixed hn he (by decide) (by decide) (by decide) (v := 0.005423111944294)
    (by decide +kernel) (by norm_num) (by norm_num)

theorem tri10 (hn : threshold ≤ N) (he : Even N) :
    tri N 1 0 ≤ 0.0465273609829 * H N + 3 * totalErr N :=
  mixed hn he (by decide) (by decide) (by decide) (v := 0.007212228805523)
    (by decide +kernel) (by norm_num) (by norm_num)

theorem tri12 (hn : threshold ≤ N) (he : Even N) :
    tri N 1 2 ≤ 0.0270810607887 * H N + 3 * totalErr N :=
  mixed hn he (by decide) (by decide) (by decide) (v := 0.004197848375194)
    (by decide +kernel) (by norm_num) (by norm_num)

theorem tri20 (hn : threshold ≤ N) (he : Even N) :
    tri N 2 0 ≤ 0.0460088184801 * H N + 3 * totalErr N :=
  mixed hn he (by decide) (by decide) (by decide) (v := 0.007131849280519)
    (by decide +kernel) (by norm_num) (by norm_num)

theorem tri21 (hn : threshold ≤ N) (he : Even N) :
    tri N 2 1 ≤ 0.0266669821713 * H N + 3 * totalErr N :=
  mixed hn he (by decide) (by decide) (by decide) (v := 0.004133661847760)
    (by decide +kernel) (by norm_num) (by norm_num)

private theorem main_le (hn : threshold ≤ N) (he : Even N) (hs : Article169.BQ14.Cover N S I)
    {K : ℝ} (hk : (Article169.BQ14.value I I:ℝ) ≤ 6*K) :
    (∑ t ∈ S.powersetCard 3, BG17.main N t) ≤
      K * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hw : ∀ z ∈ S ×ˢ S ×ˢ S, 0 ≤ X * Article169.BP17.major N z := by
    rintro ⟨p,q,r⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hp,hq,hr⟩ := hz
    have h (t : ℕ) (ht : t ∈ S) := (Article169.BP17.size_bounds hn (hs.2.1 ht)).2
    have a (t : ℕ) (ht : t ∈ S) := Article169.BN17.ap_nonneg (hs.2.1 ht)
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg
      (Article169.BP17.f_nonneg (h p hp) (h q hq) (h r hr)) (a p hp)) (a q hq)) (a r hr))
  have h := BG17.ordered S (BG17.main N) (fun z ↦ X * Article169.BP17.major N z) hw
    (fun _ hp _ hq _ hr hpq hpr hqr ↦ BG17.price_le he (hs.2.1 hp) (hs.2.1 hq)
      (hs.2.1 hr) hpq hpr hqr (Article169.BP17.factor hn (hs.2.1 hp) (hs.2.1 hq) (hs.2.1 hr) hpq hpr hqr))
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.BP17.major N z) ≤ 6*K := by
    refine le_trans (le_of_eq ?_) ((Article169.BQ14.integrated hn hs hs).trans hk)
    simp only [sum_product,Article169.BP17.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.BP17.major]
    ring
  rw [← mul_sum] at h
  change _ ≤ K * X
  linarith only [h,mul_le_mul_of_nonneg_left hi hX]

private theorem divisors (hS : S ⊆ early N) (m d : ℕ) :
    (S.powersetCard d).filter (fun t => modulus t ∣ m) =
      (S.filter fun q => q ∣ m).powersetCard d := by
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t m (fun q hq => BD05.early_prime N q (hS (hs hq)))).mpr hd
    exact ⟨fun q hq => mem_filter.mpr ⟨hs hq, h q hq⟩,hc⟩
  · rintro ⟨hs,hc⟩
    have h : t ⊆ S := hs.trans (filter_subset _ _)
    exact ⟨⟨h,hc⟩,(Q10.forall_dvd_iff_prod_dvd t m (fun q hq => BD05.early_prime N q (hS (h hq)))).mp
      (fun _ hq => (mem_filter.mp (hs hq)).2)⟩

theorem cube1 (hn : threshold ≤ N) (he : Even N) :
    cube N 1 ≤ 0.0088418311907 * H N + 3 * totalErr N := by
  have hs := cover hn (by decide : 1 < 3)
  have heq : cube N 1 = ∑ t ∈ (J12a.band N 1).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 1).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,divisors hs.2.1,card_powersetCard]
  rw [heq]
  refine Article169.BN17.actual hn he hs.2.1 (K := 0.004111729631321/6)
    (by norm_num) (main_le hn he hs ?_) (by norm_num)
  have hv : Article169.BQ14.value (sl 1) (sl 1) ≤ 0.004111729631321 := by decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr hv
  norm_num at h ⊢
  exact h

#print axioms tri01
#print axioms cube1
end Article169.Fine66
