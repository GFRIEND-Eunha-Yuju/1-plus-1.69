import Next75A15
import Next75A19
import Rank75

/-! Keep exactly one anchor in a narrow strip and at most one outside it.
The same reciprocal mass is used on both sides. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical
namespace Article169.A76N15
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Anchor57 Base59
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.first Article169.BQ14.side_sub Article169.BQ14.support
  Article169.BQ14.moment Article169.BQ14.transpose from Route60.Q14
open private Article169.Next75A19.strip Article169.Next75A19.mass
  Article169.Next75A19.strip_mass Article169.Next75A19.marked
  Article169.Next75A19.level_range Article169.Next75A19.sub Article169.Next75A19.dis
  Article169.Next75A19.subset Article169.Next75A19.chord from Next75A19
open private Article169.Next75A15.window Article169.Next75A15.join
  Article169.Next75A15.eligible from Next75A15
open private Article169.BD11.inside from Route55.D11
open private Article169.BG17.fits from Route57.G17
open private Article169.R66A01.constant_lower from R66A01
attribute [local irreducible] Mertens52.eps
variable {N p r : ℕ} {t : Finset ℕ} {S : Finset ℕ}
local notation "anchors" => J12a.band
local notation "X" => (0.0885:ℝ)
local notation "Y" => (0.1065:ℝ)
private def scale (N : ℕ) := T09.X N * Q11.density (small N ordinary)
local notation "strip" => Article169.Next75A19.strip
local notation "rows" => Article169.BQ14.rows
local notation "pack" => Article169.BQ14.pack

def low (N : ℕ) := strip N ordinary X
def side (N : ℕ) := strip N 0.105 Y
def triples (N : ℕ) := (rows (low N) (side N)).image pack
def mass3 (N : ℕ) := ∑ t ∈ triples N, 1 / ((modulus t).totient:ℝ)
def actual (N : ℕ) (t : Finset ℕ) := V04.restricted N ordinary (fun _ ↦ 1) (modulus t)
def raw (N : ℕ) := ∑ t ∈ triples N, actual N t

private theorem stripSub {a b : ℝ} {i : ℕ} (hn : threshold ≤ N) (hi : i < 16)
    (ha : Range52.edge i = a) (hb : b ≤ Range52.edge (i+1)) :
    strip N a b ⊆ anchors N i := by
  rw [BD11.band_eq hn hi,ha]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N b ≤ Cut.z N (Range52.edge (i+1)) :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hb)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  obtain ⟨hu,hp'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp'⟩,g⟩,hd⟩

theorem low_sub (hn : threshold ≤ N) : low N ⊆ anchors N 0 :=
  stripSub hn (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])
    (by norm_num [Range52.edge,Tables.edges,List.getD])
theorem side_sub (hn : threshold ≤ N) : side N ⊆ anchors N 1 :=
  stripSub hn (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD])

private theorem incl (hn : threshold ≤ N) : triples N ⊆ Article169.Next75A19.marked N := by
  apply image_mono
  refine product_subset_product (low_sub hn) ?_
  exact fun _ h ↦ mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp h).1.trans (side_sub hn),(mem_powersetCard.mp h).2⟩

private theorem support (hn : threshold ≤ N) : triples N ⊆ (early N).powersetCard 3 :=
  (incl hn).trans (Article169.Next75A19.subset N)

private theorem prime0 (hq : r ∈ anchors N 0) : r.Prime :=
  BD05.early_prime N r (Article169.BQ14.first N hq)

theorem mass_lower (hn : threshold ≤ N) : 0.0000016823 ≤ mass3 N := by
  have hd := (Article169.Next75A19.dis N).mono (low_sub hn) (side_sub hn)
  have hx : 0.016723 ≤ Z10.mass (low N) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num))
    norm_num [Article169.Next75A19.mass,ordinary]
  have hy : 0.01418439 ≤ Z10.mass (side N) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num) (by norm_num) (by norm_num))
    norm_num [Article169.Next75A19.mass]
  have hp := BD11.pair_lower hn ((side_sub hn).trans (filter_subset _ _)) (by norm_num) hy
  refine le_trans (by norm_num :
    (0.0000016823:ℝ) ≤ 0.016723 * (0.01418439 * (0.01418439 - 1/10^20) / 2))
    ((mul_le_mul hx hp (by norm_num) (by linarith only [hx])).trans_eq ?_)
  rw [mass3,triples,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := prime0 (low_sub hn hq)
  have su := (mem_powersetCard.mp hu).1
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (su h)
  have co : Nat.Coprime q (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pq (BD05.early_prime N a
      (Article169.BQ14.side_sub N (Article169.Next75A19.sub N (side_sub hn (su ha)))))).mpr
        (fun h ↦ nq (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert q u)).totient : ℝ)
  rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
    Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

private theorem prod_le (hn : threshold ≤ N) (ht : t ∈ triples N) :
    (modulus t:ℝ) ≤ (N:ℝ)^(0.3015:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hd := (Article169.Next75A19.dis N).mono (low_sub hn) (side_sub hn)
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (hs h)
  have ql : (q:ℝ) < (N:ℝ)^X := Nat.lt_ceil.mp
    (Article169.BD11.inside (mem_filter.mp hq).1).2.2
  change (modulus (insert q u):ℝ) ≤ _
  rw [modulus,prod_insert nq,Nat.cast_mul,show (0.3015:ℝ) = X + Y * u.card by rw [hc]; norm_num,
    rpow_add (zero_lt_one.trans hN),Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
  refine mul_le_mul ql.le ?_ (by positivity) (by positivity)
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ h ↦
    (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hs h)).1).2.2).le

private theorem lower_factor (hn : threshold ≤ N) (ht : t ∈ triples N) :
    0.376 ≤ Kernel53.factor false N ordinary (BE07.radius N t) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
  obtain ⟨hs,hu⟩ := Article169.Next75A19.level_range hn (incl hn ht)
  change 0 < s at hs
  change s ≤ 2.33093951 at hu
  have hm : (0:ℝ) < modulus t := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
      (BD05.early_prime N p ((mem_powersetCard.mp (support hn ht)).1 h)).pos)
  have hr : (N:ℝ)^(0.198399:ℝ) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left (prod_le hn ht) (by positivity)).trans ?_
    rw [← rpow_add h0]
    norm_num
  have hl : 2.2796 ≤ s := by
    have h := log_le_log (by positivity) hr
    rw [log_rpow h0] at h
    unfold s Core53.z
    rw [log_rpow h0,le_div_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
    unfold ordinary at h ⊢
    linarith only [h,log_pos hN]
  have ht2 : 2 ≤ s := by linarith only [hl]
  have hk : 0.376001 * s ≤ cBuchstab * log (s-1) := by
    have hh := Article169.Next75A19.chord ht2 hu
    linarith only [hl,mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower
      (show 0 ≤ log (s-1) by linarith only [hh,hl]),hh]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  rw [buchstabf_eq_on_2_4 _ ht2 (by linarith only [hu])]
  linarith only [(le_div_iff₀ hs).mpr hk,Positive54.eps_small]

theorem raw_lower (hn : threshold ≤ N) (he : Even N) :
    0.376 * scale N * mass3 N - 3 * totalErr N ≤ raw N := by
  have herr : (∑ t ∈ triples N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (support hn ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (support hn ht)
    exact ⟨l,hl⟩
  have hl : 0.376 * scale N * mass3 N ≤ ∑ t ∈ triples N, Dual69.lowerPrice N t := by
    rw [mass3,mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    unfold Dual69.lowerPrice Ideal53.price scale
    convert mul_le_mul_of_nonneg_left (lower_factor hn ht) hc using 1 <;> ring
  refine (sub_le_sub hl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem root (hn : threshold ≤ N) (ht : t ∈ triples N) :
    ∃ q ∈ low N, q ∈ t ∧ ∀ r ∈ t, r ∈ anchors N 0 → r = q := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  refine ⟨q,hq,mem_insert_self _ _,fun r hr ha ↦ ?_⟩
  exact (mem_insert.mp hr).resolve_right fun h ↦ disjoint_left.mp
    (Article169.Next75A19.dis N) ha (side_sub hn ((mem_powersetCard.mp hu).1 h))

private theorem eligible4 (hn : threshold ≤ N) (ht : t ∈ triples N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) :
    ∃ l, insert r t ∈ Scheme53.eligible N l := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  have hne : r ≠ q := fun h ↦ ho (h.symm ▸ mem_insert_self q u)
  apply Article169.Next75A15.eligible hn
  refine mem_image.mpr ⟨({r,q},u),mem_product.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset hr (singleton_subset_iff.mpr (low_sub hn hq)),by simp [hne]⟩,
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hu).1.trans (side_sub hn),
      (mem_powersetCard.mp hu).2⟩⟩,?_⟩
  change ({r,q} : Finset ℕ) ∪ u = insert r (insert q u)
  simp

private theorem level4 (hn : threshold ≤ N) (ht : t ∈ triples N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) :
    (modulus (insert r t):ℝ) * Kernel53.level N ordinary (BE07.radius N (insert r t)) ≤
        (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N (insert r t)) ≤ 3.32 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (prime0 hr).pos
  have hp : (r:ℝ) ≤ (N:ℝ)^(0.105:ℝ) := by
    rw [← log_le_log_iff hr0 (by positivity),log_rpow h0]
    exact (div_le_iff₀ hlog).mp (BM19.band_size hr).2.le
  let u := insert r t
  have hm : (0:ℝ) < modulus u := by
    exact_mod_cast (show 0 < modulus u from prod_pos fun p h ↦
      (BD05.early_prime N p ((insert_subset (Article169.BQ14.first N hr)
        (mem_powersetCard.mp (support hn ht)).1) h)).pos)
  have hprod : (modulus u:ℝ) ≤ (N:ℝ)^(0.4065:ℝ) := by
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    refine (mul_le_mul hp (prod_le hn ht) (by positivity) (by positivity)).trans ?_
    rw [← rpow_add h0]
    norm_num
  have hradius : (N:ℝ)^(0.093399:ℝ) ≤ BE07.radius N u := by
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    rw [← rpow_add h0]
    norm_num
  have eq : Kernel53.level N ordinary (BE07.radius N u) = BE07.radius N u :=
    max_eq_right ((rpow_le_rpow_of_exponent_le hN.le
      (by norm_num [ordinary] : ordinary ≤ 0.093399)).trans hradius)
  constructor
  · rw [eq,BE07.radius,mul_div_cancel₀ _ hm.ne']
  have hsmall : BE07.radius N u ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    have ht0 : (0:ℝ) < modulus t := by
      exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
        (BD05.early_prime N p ((mem_powersetCard.mp (support hn ht)).1 h)).pos)
    refine div_le_div_of_nonneg_left (by positivity) ht0 ?_
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    exact le_mul_of_one_le_left ht0.le (by exact_mod_cast (prime0 hr).one_le)
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z,log_rpow h0]
    exact mul_pos (by norm_num [ordinary]) hlog
  let s := log (Kernel53.level N ordinary (BE07.radius N u)) / log (Core53.z N ordinary)
  have hl : 1.07315 ≤ s := by
    have h := log_le_log (by positivity) hradius
    rw [log_rpow h0] at h
    unfold s
    rw [eq,le_div_iff₀ hz,Core53.z,log_rpow h0]
    unfold ordinary
    linarith only [h,hlog]
  have hs : 0 < s := by linarith only [hl]
  have hu : s ≤ 3 := by
    have hv := (Article169.Next75A19.level_range hn (incl hn ht)).2
    unfold s
    rw [eq]
    exact (div_le_div_of_nonneg_right (log_le_log (lt_of_lt_of_le (by positivity) hradius)
      hsmall) hz.le).trans (hv.trans (by norm_num))
  simp only [Kernel53.factor,ite_true]
  rw [buchstabF_on_zero_three _ hs hu]
  have ht' : cBuchstab / s ≤ 3.319999 :=
    (div_le_iff₀ hs).mpr (by linarith only [hl,BP15.constant_upper])
  linarith only [ht',Positive54.eps_small]

private def links (N : ℕ) (S : Finset ℕ) :=
  (triples N ×ˢ S).filter (fun x ↦ x.2 ∉ x.1)
private def extend (x : Finset ℕ × ℕ) := insert x.2 x.1
private def asc (N : ℕ) (x : Finset ℕ × ℕ) :=
  ∀ a ∈ x.1, a ∈ anchors N 0 → a < x.2
def extra (N : ℕ) (S : Finset ℕ) := ∑ x ∈ links N S, actual N (extend x)
def balance (N : ℕ) := raw N - (extra N (anchors N 0) + extra N (low N)) / 2

private theorem ordered (hn : threshold ≤ N) (he : Even N) (hS : S ⊆ anchors N 0)
    {U : Finset (Finset ℕ × ℕ)} (hU : U ⊆ links N S)
    (same : ∀ x ∈ U, ∀ y ∈ U, asc N x ↔ asc N y) :
    (∑ x ∈ U, actual N (extend x)) ≤
      (∑ x ∈ U, BG17.main N (extend x)) + 3.9 * totalErr N := by
  have hi : Set.InjOn extend ↑U := by
    rintro ⟨t,r⟩ hx ⟨u,s⟩ hy e
    obtain ⟨ht,hro⟩ := mem_filter.mp (hU hx)
    obtain ⟨hu,hso⟩ := mem_filter.mp (hU hy)
    obtain ⟨ht,hr⟩ := mem_product.mp ht
    obtain ⟨hu,hs⟩ := mem_product.mp hu
    change insert r t = insert s u at e
    have he : r = s := by
      by_contra ne
      have rt : r ∈ u := (mem_insert.mp (e ▸ mem_insert_self r t : r ∈ insert s u)).resolve_left ne
      have st : s ∈ t := (mem_insert.mp (e.symm ▸ mem_insert_self s u : s ∈ insert r t)).resolve_left (Ne.symm ne)
      have eq := same _ hx _ hy
      by_cases a : asc N (t,r)
      · exact (a s st (hS hs)).asymm ((eq.mp a) r rt (hS hr))
      have b := mt eq.mpr a
      obtain ⟨q,_,_,hq⟩ := root hn ht
      obtain ⟨w,_,_,hw⟩ := root hn hu
      rcases lt_or_gt_of_ne ne with hl|hl
      · exact b fun j hj ha ↦ ((hw j hj ha).trans (hw r rt (hS hr)).symm).trans_lt hl
      · exact a fun j hj ha ↦ ((hq j hj ha).trans (hq s st (hS hs)).symm).trans_lt hl
    subst s
    have h1 : r ∉ t := hro
    have h2 : r ∉ u := hso
    have hu' := congrArg (fun w : Finset ℕ ↦ w.erase r) e
    simp only [erase_insert h1,erase_insert h2] at hu'
    exact Prod.ext hu' rfl
  have h := Cut70.upper (s:=U.image extend) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0 < ordinary) le_rfl
    (by
      rintro _ ht
      obtain ⟨⟨t,r⟩,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨h,o⟩ := mem_filter.mp (hU hx)
      exact eligible4 hn (mem_product.mp h).1 (hS (mem_product.mp h).2) o)
    (by
      rintro _ ht
      obtain ⟨⟨t,r⟩,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨h,o⟩ := mem_filter.mp (hU hx)
      exact (level4 hn (mem_product.mp h).1 (hS (mem_product.mp h).2) o).1)
  rw [sum_image hi,sum_image hi] at h
  exact h

private theorem scale_pos (hn : threshold ≤ N) (he : Even N) : 0 ≤ scale N :=
  (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (BG08.base_lower hn he)

theorem extra_upper (hn : threshold ≤ N) (he : Even N) (hS : S ⊆ anchors N 0) :
    extra N S ≤ 3.32 * scale N * mass3 N * Z10.mass S + 7.8 * totalErr N := by
  have hh : extra N S ≤ (∑ x ∈ links N S, BG17.main N (extend x)) + 7.8 * totalErr N := by
    have h1 := ordered hn he hS (filter_subset (asc N) (links N S)) (fun _ h _ g ↦
      iff_of_true (mem_filter.mp h).2 (mem_filter.mp g).2)
    have h2 := ordered hn he hS (filter_subset (fun x ↦ ¬ asc N x) (links N S)) (fun _ h _ g ↦
      iff_of_false (mem_filter.mp h).2 (mem_filter.mp g).2)
    rw [extra,← sum_filter_add_sum_filter_not (links N S) (asc N),
      ← sum_filter_add_sum_filter_not (links N S) (asc N) (fun x ↦ BG17.main N (extend x))]
    linarith only [h1,h2]
  refine hh.trans (add_le_add ?_ le_rfl)
  rw [mass3,Z10.mass,links,sum_filter,sum_product,mul_sum (a:=3.32 * scale N),sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hpr := prime0 (hS hr)
  have h0 : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
  have hx := scale_pos hn he
  by_cases ho : r ∈ t
  · rw [ite_eq_right (not_not.mpr ho)]
    positivity
  rw [ite_eq_left ho]
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes hpr (BD05.early_prime N q
      ((mem_powersetCard.mp (support hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have h := mul_le_mul_of_nonneg_left (level4 hn ht (hS hr) ho).2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,scale]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem low_upper (hn : threshold ≤ N) : Z10.mass (low N) ≤ 0.016866 := by
  refine le_trans ?_ ((BL09.interval_sharp hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by norm_num [ordinary] : ordinary ≤ X)).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro q hq _
    have hp := (Article169.BD11.inside hq).1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  · linarith only [log_le_sub_one_of_pos (by norm_num [ordinary] : 0 < X / ordinary),
      show X / ordinary ≤ 1.016865 by norm_num [ordinary]]

theorem positive_box (hn : threshold ≤ N) (he : Even N) :
    0.00000079 * H N - 10.8 * totalErr N < balance N := by
  have hp := P13.hpos (above hn)
  have hm := mass_lower hn
  have hs := (mul_le_mul (BG08.base_lower hn he) hm (by norm_num)
    (scale_pos hn he))
  change 12.9023388 * H N * 0.0000016823 ≤ scale N * mass3 N at hs
  have ha : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hk : 0 ≤ 3.32 * scale N * mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (scale_pos hn he)) (by linarith only [hm])
  unfold balance
  linarith only [hp,hs,raw_lower hn he,extra_upper hn he (Subset.refl (anchors N 0)),
    extra_upper hn he (low_sub hn),mul_le_mul_of_nonneg_left ha hk,
    mul_le_mul_of_nonneg_left (low_upper hn) hk]

open private Article169.BQ14.row_hits from Route60.Q14
def num (N p : ℕ) (S : Finset ℕ) := (S.filter fun r ↦ r ∣ N-p).card
def smallCount (N p : ℕ) := num N p (low N)
def sideCount (N p : ℕ) := num N p (side N)
def inside (N p : ℕ) : Prop :=
  smallCount N p = 1 ∧ (start N p).card ≤ 2 ∧ 2 ≤ sideCount N p
def good (N : ℕ) := (Base57.clean N).filter (inside N)
private def localCount (N p : ℕ) :=
  ((triples N).filter fun t ↦ modulus t ∣ N-p).card

private theorem local_eq (hn : threshold ≤ N) (p : ℕ) :
    localCount N p = smallCount N p * (sideCount N p).choose 2 := by
  have hd := (Article169.Next75A19.dis N).mono (low_sub hn) (side_sub hn)
  rw [localCount,triples,filter_image,card_image_of_injOn
    ((Article169.BQ14.unique hd).mono (by exact_mod_cast (filter_subset _ _)))]
  rw [Article169.BQ14.row_hits ((low_sub hn).trans (Article169.BQ14.first N))
    ((side_sub hn).trans ((Article169.Next75A19.sub N).trans (Article169.BQ14.side_sub N)))
    hd,card_product,card_powersetCard]
  rfl

private theorem extra_eq (hn : threshold ≤ N) (hs : low N ⊆ S) (ha : S ⊆ anchors N 0) :
    extra N S = ∑ p ∈ V20.survivors N, ((num N p S:ℝ) - 1) * localCount N p := by
  simp only [extra,actual,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := links N S)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [links,sum_filter,sum_product,localCount,← sum_boole,mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨q,hq,hqt,uniq⟩ := root hn ht
  have prt : ∀ a ∈ t, Nat.Prime a :=
    fun a h ↦ BD05.early_prime N a ((mem_powersetCard.mp (support hn ht)).1 h)
  have eq (r : ℕ) (hr : r ∈ S) (ho : r ∉ t) :
      modulus (insert r t) ∣ N-p ↔ r ∣ N-p ∧ modulus t ∣ N-p := by
    have hc : r.Coprime (modulus t) := Nat.coprime_prod_right_iff.mpr fun a h ↦
      (Nat.coprime_primes (prime0 (ha hr)) (prt a h)).mpr (fun e ↦ ho (e.symm ▸ h))
    rw [show modulus (insert r t) = r * modulus t from prod_insert ho]
    exact ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h ↦ hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hh : modulus t ∣ N-p
  · have hqd := (Q10.forall_dvd_iff_prod_dvd t (N-p) prt).mpr hh q hqt
    have hm : q ∈ S.filter (fun r ↦ r ∣ N-p) := mem_filter.mpr ⟨hs hq,hqd⟩
    rw [ite_eq_left hh,mul_one,num,← Nat.cast_one (R:=ℝ),
      ← Nat.cast_sub (card_pos.mpr ⟨q,hm⟩),← card_erase_of_mem hm]
    rw [show ((S.filter (fun r ↦ r ∣ N-p)).erase q) =
        S.filter (fun r ↦ r ∉ t ∧ r ∣ N-p) by
      ext r
      rw [mem_erase,mem_filter,mem_filter]
      exact ⟨fun h ↦ ⟨h.2.1,fun he ↦ h.1 (uniq r he (ha h.2.1)),h.2.2⟩,
        fun h ↦ ⟨fun e ↦ h.2.1 (e.symm ▸ hqt),h.1,h.2.2⟩⟩,← sum_boole]
    refine sum_congr rfl fun r hr ↦ ?_
    by_cases ho : r ∈ t
    · simp [ho]
    · simp [extend,ho,eq r hr ho,hh]
  · rw [ite_eq_right hh,mul_zero]
    refine sum_eq_zero fun r hr ↦ ?_
    by_cases ho : r ∈ t
    · simp [ho]
    · simp [extend,ho,eq r hr ho,hh]

private def value (N p : ℕ) : ℝ :=
  (1 - (((start N p).card:ℝ) - 1 + ((smallCount N p:ℝ) - 1)) / 2) * localCount N p

theorem balance_eq (hn : threshold ≤ N) : balance N = ∑ p ∈ V20.survivors N, value N p := by
  have h : raw N = ∑ p ∈ V20.survivors N, (localCount N p:ℝ) := by
    simp only [raw,actual,← Prime55.count_eq,S14.count,localCount,← sum_boole]
    rw [sum_comm]
  rw [balance,h,extra_eq hn (low_sub hn) (Subset.refl _),extra_eq hn (Subset.refl _) (low_sub hn),
    ← sum_add_distrib,Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold value smallCount num start
  ring

theorem side_le (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    sideCount N p ≤ Base60.b N p :=
  le_trans (card_le_card (filter_subset_filter _ (side_sub hn))) (Next75A15.one_le_side hp)

open private Article169.R70A15.budget from R70A15

private theorem value_pos (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (h : 0 < value N p) : inside N p ∧ value N p ≤ 28 := by
  have sub : smallCount N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (low_sub hn))
  rw [value,local_eq hn] at h
  have hc : 0 < 1 - (((start N p).card:ℝ) - 1 + ((smallCount N p:ℝ) - 1)) / 2 :=
    pos_of_mul_pos_left h (Nat.cast_nonneg _)
  have ht : smallCount N p + (start N p).card < 4 := by
    exact_mod_cast (show (smallCount N p:ℝ) + (start N p).card < 4 by linarith only [hc])
  have hs : smallCount N p ≠ 0 := by intro he; simp [he] at h
  have hj : 2 ≤ sideCount N p := by
    by_contra! he
    simp [Nat.choose_eq_zero_of_lt he] at h
  have h1 : smallCount N p = 1 := by omega
  have hu := Article169.R70A15.budget hp
  have h2 := side_le hn hp
  have h3 : (sideCount N p).choose 2 ≤ 28 :=
    Nat.choose_le_choose 2 (by omega : sideCount N p ≤ 8)
  refine ⟨⟨h1,by omega,hj⟩,?_⟩
  rw [value,local_eq hn,h1,one_mul,Nat.cast_one]
  have hk : (1:ℝ) ≤ (start N p).card := by exact_mod_cast (show 1 ≤ (start N p).card by omega)
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [hk])).trans
    (by exact_mod_cast h3)

theorem good_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000000282 * H N - 0.386 * totalErr N < ((good N).card:ℝ) := by
  have h := positive_box hn he
  rw [balance_eq hn] at h
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hx := sum_le_sum (s:=V20.survivors N \ Base57.clean N) (f:=value N)
    (g:=fun _ ↦ (28:ℝ)) fun p hp ↦ by
      by_cases hv : 0 < value N p
      · exact (value_pos hn (mem_sdiff.mp hp).1 hv).2
      · exact (le_of_not_gt hv).trans (by norm_num)
  rw [sum_sdiff_eq_sub hc,sum_const,nsmul_eq_mul] at hx
  have hy : (∑ p ∈ Base57.clean N, value N p) ≤ 28 * ((good N).card:ℝ) := by
    rw [good,← sum_boole,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    by_cases hv : 0 < value N p
    · obtain ⟨ha,hb⟩ := value_pos hn (hc hp) hv
      rw [ite_eq_left ha,mul_one]
      exact hb
    · exact (le_of_not_gt hv).trans (by split <;> norm_num)
  have herr : 0 ≤ totalErr N := by unfold totalErr; positivity
  linarith only [h,hx,hy,herr,BN09.exceptional_card hn,P13.hpos (above hn)]

#print axioms positive_box
#print axioms good_lower
open R70A15 (outside)
open Base60 (b missed)
open BQ16 (countAt)
open private Article169.Incidence75.point Article169.Incidence75.core
  Article169.Incidence75.item Article169.Incidence75.price Article169.Incidence75.cap
  Article169.Incidence75.bound Article169.Incidence75.kept Article169.Incidence75.separate
  Article169.Incidence75.paid_rows from Incidence75
open private Article169.Refund74.incidence from Refund74
open private Article169.R66A11.spent from R66A11
open private Article169.Side75A15.pos from Side75A15
private def bonus (N p : ℕ) : ℝ := if inside N p then 0.82 else 0
def extraDouble (N : ℕ) := ∑ p ∈ Base57.clean N \ single N, bonus N p

private theorem bonus_point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    (9773/16224) * Article169.Incidence75.core N p +
      0.00529 * Article169.Incidence75.item N p 1 + (607/5660) * Article169.Incidence75.item N p 3 +
      (571/5660) * Article169.Incidence75.item N p 4 +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) + bonus N p ≤
      Recovery67.extra N p + Article169.Incidence75.price N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  by_cases hi : inside N p
  · have hv := (mem_inter.mp hc).1
    have ha : smallCount N p ≤ (start N p).card := card_le_card (filter_subset_filter _ (low_sub hn))
    have hh : (start N p).card ≠ 1 := fun h ↦ hs (mem_filter.mpr ⟨hc,h⟩)
    have hk : (start N p).card = 2 := by unfold inside at hi; omega
    have hb : (2:ℝ) ≤ b N p := by exact_mod_cast hi.2.2.trans (side_le hn hv)
    have h := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (Article169.Incidence75.paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul] at h
    have ht := Article169.Refund74.incidence hv
    have h0 : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [bonus,ite_eq_left hi,Recovery67.extra,R66A11.slack]
    unfold Article169.Incidence75.core Article169.Incidence75.item Article169.Incidence75.price
    norm_num [hk,Nat.choose] at h ht ⊢
    linarith only [h,ht,h0,hb,Nat.cast_nonneg (α:=ℝ) (countAt N p 1),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 3),Nat.cast_nonneg (α:=ℝ) (countAt N p 4)]
  · rw [bonus,ite_eq_right hi,add_zero]
    exact Article169.Incidence75.point hn hc

theorem aggregate (hn : threshold ≤ N) :
    (9773/16224) * (missed N - 1210 * (H N / 10^150)) +
      (0.00529) * (Fine66.tri N 1 0 - 1210 * (H N / 10^150)) +
      (607/5660) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (571/5660) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + extraDouble N ≤ outside N + Panel74.unused N - (589/1698) * Side75A15.unusedHits N := by
  have hw : missed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, Article169.Incidence75.core N p := by
    refine Article169.Incidence75.kept hn (Article169.Incidence75.core N) (fun p hp ↦ Article169.Incidence75.bound hp ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      omega
    · simp [Article169.Incidence75.core,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ Article169.Incidence75.item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h1 := hi 1 (by decide)
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  change Next75A02.missed004 N - _ ≤ _ at h04
  have h01 : (∑ p ∈ V20.survivors N, Article169.Incidence75.item N p 1) = Fine66.tri N 1 0 :=
    sum_congr rfl (fun p _ ↦ mul_comm _ _)
  rw [h01] at h1
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := Article169.Incidence75.separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    bonus_point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold outside extraDouble
  linarith only [hw,h1,h3,h04,ht,h4,hp,hv]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.6059433661382107 * H N + 0.605954250457760 * (H N / Real.log N) +
      3 * Base58.triples N - (32426499581/1195675000) * totalErr N -
      Reduction74.cost N + Rank75.credit N + extraDouble N < ((Band59.short N).card:ℝ) := by
  have hd := Side75A15.collision_refund hn
  have ha := Next75A14.short_raw hn he
  unfold Finish67.charge at ha
  unfold Rank75.credit
  linarith only [ha,aggregate hn,R71A12.mixed_lower hn he,
    Moment75.mixed_lower hn he,Next75A13.mixed_lower hn he,Next75A02.lower004 hn he,
    QuarticEnvelope74.bound hn he,hd,Rank75.priced hn he,P13.hpos (above hn)]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.6284429378743807 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9) * totalErr N - Reduction74.cost N + Rank75.credit N + extraDouble N <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]


#print axioms floor_count

theorem paid_box (hn : threshold ≤ N) :
    0.82 * ((good N).card:ℝ) ≤ Rank75.credit N + extraDouble N := by
  have hs : single N ⊆ Base57.clean N := filter_subset _ _
  have h0 : 0.82 * ((good N).card:ℝ) = ∑ p ∈ Base57.clean N, bonus N p := by
    rw [good,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    rfl
  have hx : (∑ p ∈ single N, bonus N p) ≤
      0.13074 * ((Side75A15.collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N := by
    have ht : single N \ R66A13.both N =
        (single N).filter (fun p ↦ p ∉ R66A13.both N) := by ext; simp
    rw [Side75A15.unusedHits,ht,sum_filter,Side75A15.collisions,← sum_boole,
      mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    by_cases h : inside N p
    · have hb := h.2.2.trans (side_le hn (mem_inter.mp (hs hp)).1)
      have hn' : p ∉ R66A13.both N := fun ha ↦ (not_le.mpr hb)
        (Side75A15.positive_at_most_one hn (Article169.Side75A15.pos ha))
      rw [bonus,ite_eq_left h,ite_eq_left hb,ite_eq_left hn']
      have hb' : (2:ℝ) ≤ b N p := by exact_mod_cast hb
      linarith only [hb']
    · rw [bonus,ite_eq_right h]
      split_ifs <;> positivity
  have hv : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  rw [h0,extraDouble,sum_sdiff_eq_sub hs,Rank75.credit]
  linarith only [hx,hv]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.6284429609983807 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9.31652) * totalErr N - Reduction74.cost N <
      (D b170 N:ℝ) := by
  linarith only [floor_count hn he,paid_box hn,good_lower hn he]

open Filter
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.6284429609983806 * H N - Reduction74.cost N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  linarith only [improved hn he, Band55.small_error hn hb,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms paid_box
#print axioms improved
#print axioms eventual
end Article169.A76N15
