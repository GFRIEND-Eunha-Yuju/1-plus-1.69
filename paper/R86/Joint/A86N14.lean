import Close85
import A85N14

/-!
Split the corrected fourth layer by its recovered large-prime set.
The four-anchor test uses the smaller cutoff, the 0011 test uses
ordinary. Each response error is included at its own cutoff.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A86N14
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open A79N16 (layer)
open A85N12 (Account)
variable {N k p : ℕ} {c : ℝ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}
variable (a : Account N)

def block (N k : ℕ) (S : Finset (Finset ℕ)) :=
  (layer N k).filter fun m => A79N18.key N m ∈ S

def part (a : Account N) (k : ℕ) (S : Finset (Finset ℕ)) :=
  ∑ m ∈ block N k S, |Bias79.rest N (modulus a.B) a.Y m|

def pad (N : ℕ) := 0.000000000006032 * H N

def spare (a : Account N) := A85N12.net a 4 - part a 4 (Quartic70.window N)

theorem spare_nn : 0 ≤ spare a := sub_nonneg.mpr
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)

theorem outside (hd : Disjoint s (Quartic70.window N)) : part a 4 s ≤ spare a := by
  have hh : Disjoint (block N 4 s) (block N 4 (Quartic70.window N)) :=
    disjoint_left.mpr fun _ ht hu =>
      disjoint_left.mp hd (mem_filter.mp ht).2 (mem_filter.mp hu).2
  rw [spare,le_sub_iff_add_le,part,part,← sum_union hh]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    fun _ _ _ => abs_nonneg _

section Sieve
open Kernel53 Ideal53 Scheme53 Ux17 Moment79
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open private Article169.A79N16.beta_bound Article169.A79N16.extends_dvd from A79N16
open private Article169.A85N12.base_le from A85N12
open Bias79 (bias rest)
open A85N12 (change estimate)
attribute [local irreducible] Mertens52.start Mertens52.eps

private theorem mixed_tail (hc : c ≤ ordinary) (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ Scheme53.eligible N l)
    (hk : ∀ t ∈ s, t.card = k)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N c (D t) ≤
      (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |change a c (up t) (D t) (modulus t)|) ≤ part a k s := by
  let P := (modulus (small N c)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff (up x.1) N c (D x.1) x.2
  let F := fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2
  let R := (s ×ˢ P).filter fun x => w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    rintro ⟨t,q⟩ hx ⟨u,r⟩ hy h
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show (t,q) ∈ R from hx)).1
    obtain ⟨hu',hr⟩ := mem_product.mp (mem_filter.mp (show (u,r) ∈ R from hy)).1
    obtain ⟨_,hm⟩ := hs t ht
    obtain ⟨_,hn'⟩ := hs u hu'
    have hd := Article169.A79N16.extends_dvd hc (Nat.mem_divisors.mp hq).1
    have hd' := Article169.A79N16.extends_dvd hc (Nat.mem_divisors.mp hr).1
    change Nat.lcm (modulus t) q = Nat.lcm (modulus u) r at h
    rw [(T02.coprime_of_dvd hm hd).lcm_eq_mul,(T02.coprime_of_dvd hn' hd').lcm_eq_mul] at h
    obtain ⟨rfl,rfl⟩ := (T02.modulus_mul_eq_iff hm hn' hd hd').mp h
    rfl
  have hsub : R.image F ⊆ block N k s := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := Article169.A79N16.extends_dvd hc (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    have hkey : A79N18.key N (modulus t * q) = t := T02.recover hte hq'
    refine mem_filter.mpr ⟨?_, by rw [hkey]; exact ht⟩
    refine mem_filter.mpr ⟨?_,((congrArg Finset.card (T02.recover hte hq')).trans (hk t ht))⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (width_le hn (hu t ht))
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * rest N (modulus a.B) a.Y (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * rest N (modulus a.B) a.Y (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |rest N (modulus a.B) a.Y m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho (up x.1)
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _



private theorem mixed_base (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ Scheme53.eligible N l)
    (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, |rest N (modulus a.B) a.Y (modulus t)|) ≤ part a k s := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hsub : s.image modulus ⊆ block N k s := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    have hr := T02.recover he (one_dvd (modulus (small N ordinary)))
    rw [mul_one] at hr
    have hkey : A79N18.key N (modulus t) = t := hr
    refine mem_filter.mpr ⟨?_, by rw [hkey]; exact ht⟩
    refine mem_filter.mpr ⟨?_,(congrArg Finset.card hr).trans (hk t ht)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    have hl : 1 ≤ level N c (D t) :=
      (one_le_rpow hN ho.le).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((hu t ht).trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |rest N (modulus a.B) a.Y m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _



theorem flagged (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ Scheme53.eligible N l) (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) c (D t) (realAP N) -
      price (up t) N (modulus t) c (D t) (T09.X N)|) ≤ 1.00000000000001 * (part a k s + pad N) := by
  have ho : 0 < c := lt_of_lt_of_le (by norm_num) hl
  have hb := mixed_base a ho hn hs hk hu
  have ht := mixed_tail a hc ho hn hs hk D hu up
  let K := 29/10^15 * (T09.X N * Q11.density (small N c))
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he c).le)
  have hx : (∑ t ∈ s, K * (1 / (modulus t).totient)) ≤ 0.000000000006032 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Marks79.sum hn hs) hK).trans ?_
    unfold K
    linarith only [Article169.A85N12.base_le hn he hl hc]
  refine le_trans ?_ (le_trans (add_le_add (add_le_add ht hx)
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.00000000000001))) ?_)
  · rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t ht' => ?_
    obtain ⟨_,hte⟩ := hs t ht'
    refine (abs_sub_le _ (Ux17.center (up t) N (modulus t) c (D t)) _).trans (add_le_add
      (estimate a hn he hl hc (T02.eligible_separated hte) (up t) _) ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    have hz : rest N (modulus a.B) a.Y (modulus t) = Ux17.E N (modulus t) := by
      rcases a.spec with h|⟨h,hbig⟩
      · simp [rest,bias,h]
      exact Bias79.zero_base h (T02.eligible_separated hte)
    rw [hz]
    exact mul_le_mul_of_nonneg_right (Article169.A79N16.beta_bound hn he hl hc (up t) _) (abs_nonneg _)
  unfold pad
  linarith only [P13.hpos (above hn)]

theorem localized (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ Scheme53.eligible N l) (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) (up : Bool) :
    (∑ t ∈ s, |test up N (modulus t) c (D t) (realAP N) -
      price up N (modulus t) c (D t) (T09.X N)|) ≤ 1.00000000000001 * (part a k s + pad N) := by
  exact flagged a hn he hl hc hs hk hu (fun _ => up)

end Sieve

#print axioms localized

theorem quartic (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0018127252336441469372391 * H N +
      1.00000000000001 * (A85N12.fee a 4 - spare a) := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have h := localized a (s := Quartic70.window N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn ht)
    (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht ↦ Quartic70.support hn ht) true
  rw [show A85N12.fee a 4 - spare a = part a 4 (Quartic70.window N) + pad N by
        unfold A85N12.fee spare pad; ring]
  refine le_trans ?_ (add_le_add (QuarticEnvelope74.price hn he) h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
    ((Test53.tests hn he (by norm_num : (0:ℝ) < 0.079899) _ (BE07.radius N t)).2.trans ?_)
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _


#print axioms quartic


section Low
open Anchor57
open private Article169.A81N18.Reserve.atMostOne Article169.A81N18.Reserve.narrow_lower from A81N18
open private Article169.A85N14.cover Article169.A85N14.direct_cover from A85N14
open A85N14 (needed)
open private Article169.A76N15.root Article169.A76N15.support
  Article169.A76N15.eligible4 Article169.A76N15.level4 Article169.A76N15.lower_factor
  Article169.A76N15.scale_pos Article169.A76N15.scale Article169.A76N15.extend
  Article169.A76N15.asc Article169.A76N15.links Article169.A76N15.prime0
  Article169.A76N15.localCount Article169.A76N15.extra_eq from A76N15
open A76N15 (triples mass3 raw actual extra low_sub)
variable {t : Finset ℕ} {S : Finset ℕ}
local notation "anchors" => J12a.band
local notation "support3" => Article169.A76N15.support
local notation "root3" => Article169.A76N15.root
local notation "smallX" => Article169.A76N15.scale
local notation "links" => Article169.A76N15.links
local notation "extend" => Article169.A76N15.extend
local notation "asc" => Article169.A76N15.asc
local notation "level4" => Article169.A76N15.level4
private theorem ordered (hn : threshold ≤ N) (he : Even N) (hS : S ⊆ anchors N 0)
    {U : Finset (Finset ℕ × ℕ)} (hU : U ⊆ links N S)
    (same : ∀ x ∈ U, ∀ y ∈ U, asc N x ↔ asc N y) :
    (∑ x ∈ U, A76N15.actual N (extend x)) ≤
      (∑ x ∈ U, BG17.main N (extend x)) + 1.00000000000001 * (spare a + pad N) := by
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
      obtain ⟨q,_,_,hq⟩ := root3 hn ht
      obtain ⟨w,_,_,hw⟩ := root3 hn hu
      rcases lt_or_gt_of_ne ne with hl|hl
      · exact b fun j hj ha ↦ ((hw j hj ha).trans (hw r rt (hS hr)).symm).trans_lt hl
      · exact a fun j hj ha ↦ ((hq j hj ha).trans (hq s st (hS hs)).symm).trans_lt hl
    subst s
    have h1 : r ∉ t := hro
    have h2 : r ∉ u := hso
    have hu' := congrArg (fun w : Finset ℕ ↦ w.erase r) e
    simp only [erase_insert h1,erase_insert h2] at hu'
    exact Prod.ext hu' rfl
  have ht (t : Finset ℕ) (ht : t ∈ U.image extend) :
      t.card = 4 ∧ t ∉ Quartic70.window N ∧
      (∃ l, t ∈ Scheme53.eligible N l) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
        (N:ℝ)^(0.499899:ℝ) := by
    obtain ⟨⟨u,r⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨h,o⟩ := mem_filter.mp (hU hx)
    obtain ⟨hu,hr⟩ := mem_product.mp h
    have hc : u.card = 3 := (mem_powersetCard.mp (support3 hn hu)).2
    have hn' : r ∉ u := o
    have hc4 : (insert r u).card = 4 := by rw [card_insert_of_notMem hn',hc]
    refine ⟨hc4,fun ha => ?_,?_⟩
    · have sub : u ⊆ anchors N 0 :=
        (subset_insert r u).trans (mem_powersetCard.mp ha).1
      have hb := Article169.A81N18.Reserve.atMostOne hn hu sub (Subset.refl _)
      omega

    exact ⟨Article169.A76N15.eligible4 hn hu (hS hr) hn', (level4 hn hu (hS hr) hn').1⟩
  have hd : Disjoint (U.image extend) (Quartic70.window N) :=
    disjoint_left.mpr fun t hx => (ht t hx).2.1
  have hb := localized a (s:=U.image extend) (k:=4) (c:=ordinary) (D:=BE07.radius N)
    hn he (by norm_num [ordinary]) le_rfl (fun t h => (ht t h).2.2.1)
    (fun t h => (ht t h).1) (fun t h => (ht t h).2.2.2) true
  rw [← sum_image hi,← sum_image hi]
  refine le_trans ?_ (add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (outside a hd) le_rfl) (by norm_num))))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

theorem extra_upper (hn : threshold ≤ N) (he : Even N) (hS : S ⊆ anchors N 0) :
    extra N S ≤ 3.32 * smallX N * mass3 N * Z10.mass S + 2.00000000000002 * (spare a + pad N) := by
  have hh : extra N S ≤ (∑ x ∈ links N S, BG17.main N (extend x)) + 2.00000000000002 * (spare a + pad N) := by
    have h1 := ordered a hn he hS (filter_subset (asc N) (links N S)) (fun _ h _ g ↦
      iff_of_true (mem_filter.mp h).2 (mem_filter.mp g).2)
    have h2 := ordered a hn he hS (filter_subset (fun x ↦ ¬ asc N x) (links N S)) (fun _ h _ g ↦
      iff_of_false (mem_filter.mp h).2 (mem_filter.mp g).2)
    rw [extra,← sum_filter_add_sum_filter_not (links N S) (asc N),
      ← sum_filter_add_sum_filter_not (links N S) (asc N) (fun x ↦ BG17.main N (extend x))]
    linarith only [h1,h2]
  refine hh.trans (add_le_add ?_ le_rfl)
  rw [mass3,Z10.mass,Article169.A76N15.links,sum_filter,sum_product,mul_sum (a:=3.32 * smallX N),sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hpr := Article169.A76N15.prime0 (hS hr)
  have h0 : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
  have hx := Article169.A76N15.scale_pos hn he
  by_cases ho : r ∈ t
  · rw [ite_eq_right (not_not.mpr ho)]
    positivity
  rw [ite_eq_left ho]
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes hpr (BD05.early_prime N q
      ((mem_powersetCard.mp (support3 hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have h := mul_le_mul_of_nonneg_left (level4 hn ht (hS hr) ho).2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,Article169.A76N15.scale]
  simp only [div_eq_mul_inv,mul_inv]
  ring
#print axioms extra_upper

/-- The 0011 error is outside the four-anchor window. Pay the two
possible orders only on that complement, with a fresh response pad. -/
theorem joint_price (hn : threshold ≤ N) (he : Even N) :
    0.000002326041185686667 * H N + 0.00000232604295547314 * (H N / log N) ≤
      0.106 * Next75A15.singlePairs N + B81N14.excess true N + needed N +
      0.52812 * A81N18.Reserve.third N + 0.293400000000003 * spare a := by
  have hm := A76N15.mass_lower hn
  have hs := mul_le_mul (R71A08.base_tight hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) * 0.0000016823 ≤
    smallX N * A76N15.mass3 N at hs
  have ha : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hp := P13.hpos (above hn)
  have hk : 0 ≤ 3.32 * smallX N * A76N15.mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  have hu := extra_upper a hn he (Subset.refl (J12a.band N 0))
  unfold pad at hu
  linarith only [hs,Article169.A81N18.Reserve.narrow_lower hn he,hu,
    mul_le_mul_of_nonneg_left ha hk,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    Article169.A85N14.cover hn,spare_nn a]
#print axioms joint_price
end Low

section Rank
open A85N14 (due cash singlePay needed bill)
open A85N12 (fee full hard saved rankCredit)
open private Article169.A77N16.shared Article169.A77N16.shared_nn
  Article169.A77N16.exact0 from A77N16
open private Article169.B81N14.mixed_price from B81N14

/-- The part of the corrected credit left after the low moment and
the tail vouchers have been paid. -/
def release (N : ℕ) := saved N - cash N - 0.106 * Next75A15.singlePairs N -
  B81N14.excess true N - 0.52812 * A81N18.Reserve.third N

def bank (N : ℕ) := release N + (500/89)*Balance78.rebate N - needed N

/-- These two OLD errors have to be removed before the R85 bank
can enter a corrected calculation. -/
theorem reconcile (N : ℕ) :
    A85N14.bank N = bank N + A79N16.fee N 1 +
      2.706599999999997 * A81N18.Reserve.spare N := by
  unfold A85N14.bank A85N14.balance Rank83.net B81N14.kept B81N14.refund
    bank release saved rankCredit
  ring

theorem release_ge (hn : threshold ≤ N) (he : Even N) :
    singlePay N - cash N + A81N14.returned N + 1.47188 * A81N18.Reserve.third N +
    B81N14.free N + 0.13074 * (Side75A15.collisions N).card ≤ release N := by
  have hr := A85N14.singlePay_le N
  unfold B81N14.rent at hr
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A81N14.shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (A81N13.extra_nonneg hn)
      (mul_nonneg (by norm_num) (A81N04.earlyRebate_nonneg N))))
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (A81N04.retainedRebate_nonneg N))) (le_max_left _ _)
  unfold release saved rankCredit B81N14.common B81N14.carry Window79.extra B81N14.singles
  linarith only [A79N16.orient_nn N,A79N08.early_nn N,hb,hs,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A79N13.returned_nonneg N,
    A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,
    A80N13.uplift_nonneg hn he,Article169.A77N16.shared_nn N,ho,
    A81N19.retained_gain hn,B81N19.keeps N]

theorem release_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ release N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  linarith only [release_ge hn he,ht,A85N14.cash_le N,A81N18.Reserve.third_nn N,
    B81N14.free_nn N,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card]

theorem bank_ge (hn : threshold ≤ N) :
    release N + (500/89)*A79N18.untouched N ≤ bank N := by
  unfold bank
  linarith only [A85N14.needed_le hn]

theorem bank_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ bank N :=
  le_trans (add_nonneg (release_nn hn he) (mul_nonneg (by norm_num)
    (A79N18.untouched_nn N))) (bank_ge hn)

theorem grouped (hn : threshold ≤ N) :
    2.00000000000002 * A85N12.fee a 1 + 3.00000000000003 * A85N12.fee a 2 +
    3.00000000000003 * A85N12.fee a 3 + 3.00000000000003 * A85N12.fee a 4 +
    1.00000000000001 * full a - hard a + A85N12.net a 1 ≤ 0.000558000066730 * H N := by
  have h1 : 0 ≤ A85N12.net a 1 := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee full
  linarith only [h1,A85N12.split_net a,A85N12.split_marked a,a.cost,P13.hpos (above hn)]

set_option maxHeartbeats 16000000 in
/-- Both the contribution of unspent fourth moduli and the first
layer are now measured on the corrected progression residual. -/
theorem priced (hn : threshold ≤ N) (he : Even N) :
    0.200007936656388394 * H N + 6.189016889234288317 * (H N / log N) +
      bank N + A85N12.net a 1 + 2.706600000000027 * spare a <
    bill N + ((Article169.D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := B81N14.aggregate true hn
  norm_num [B81N14.third,B81N14.fourth,B81N14.side] at ha
  unfold bill bank release saved rankCredit B81N14.common B81N20.margin
  linarith only [hp,hh,ha,grouped a hn,A85N12.before a hn he,
    A85N12.balance a hn he,B81N19.off_diagonal hn he,
    A79N04.book hn,Balance78.separate hn,
    Article169.B81N14.mixed_price hn he,Article169.A77N16.exact0 hn he,
    A85N12.lower_error a hn he,quartic a hn he,A85N14.signed N,joint_price a hn he]

theorem rank_margin (hn : threshold ≤ N) (he : Even N) :
    0.200007936656388394 * H N + 6.189016889234288317 * (H N / log N) +
      bank N < bill N + ((Article169.D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨b⟩ := A85N12.exists_account hn he
  have h : 0 ≤ A85N12.net b 1 := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [priced b hn he,spare_nn b,h]

#print axioms reconcile
#print axioms bank_nn
#print axioms priced
#print axioms rank_margin
end Rank

section Pairs
open Duo55 Base57 BQ16 Balance78
open private Article169.A78N13.debit Article169.A78N13.same Article169.A78N13.mixed
  Article169.A78N13.nn Article169.A78N13.pair_debits Article169.A78N13.sieve from A78N13
open private Article169.BQ16.diag_eq Article169.BQ16.cross_eq from Route60.Q16
open private Article169.A85N11.Shift.inc from A85N11

theorem debit_upper (hn : threshold ≤ N) (he : Even N) :
    Article169.A78N13.debit N (duo N) ≤ 1.00000000000001 * (A85N12.net a 2 + pad N) := by
  have hl : 0.079899 ≤ ordinary := by norm_num [ordinary]
  have h := localized a (s:=duo N) (k:=2) (D:=BE07.radius N) (c:=ordinary)
    hn he hl le_rfl (fun _ ht => BD08.fits_some hn ht)
    (fun _ ht => (mem_powersetCard.mp ht).2)
    (fun _ ht => BE07.support hn ht) true
  have hsub : part a 2 (duo N) ≤ A85N12.net a 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hsub le_rfl) (by norm_num))

theorem hits_lower (hn : threshold ≤ N) (he : Even N) :
    0.12997407 * H N ≤ (∑ p ∈ Unified77.free N, A81N07.hits N p) +
      1.000001 * Bias79.error N (modulus a.B) a.Y + H N / 10^150 := by
  rcases a.spec with h|⟨hm,_⟩
  · have hE : Bias79.error N (modulus a.B) a.Y = totalErr N := by
      simp [Bias79.error,Bias79.rest,Bias79.bias,totalErr,h]
    linarith only [hE,A85N11.incidence hn he,A81N07.localErr_le N 0.1345 0.185,
      Band55.total_nonneg N,P13.hpos (above hn)]
  exact Article169.A85N11.Shift.inc hn he hm

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, A85N11.pair N p) ≤ 0.040305054130980795 * H N +
      0.100400000000001004 * (A85N12.net a 2 + pad N) := by
  have hd (i : ℕ) (hi : i < 3) : BQ16.diag N i ≤
      (∑ t ∈ Article169.A78N13.same N i, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.same N i) := by
    rw [Article169.BQ16.diag_eq N hi]
    exact Article169.A78N13.sieve hn he _
  have h2 : cross N 1 2 ≤ (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) := by
    rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
    exact Article169.A78N13.sieve hn he _
  have h1 := hd 1 (by decide)
  have h3 := hd 2 (by decide)
  obtain ⟨u,v,w⟩ := A81N13.values hn he
  simp only [A85N11.pair,sum_add_distrib,← mul_sum]
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h1,h2,h3,u,v,w,P13.hpos (above hn),debit_upper a hn he,
    Article169.A78N13.pair_debits N,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

theorem sharper (hn : threshold ≤ N) (he : Even N) :
    charge N - rebate N + A85N11.returned N ≤ A85N11.rest N + 0.03529444082629391 * H N := by
  obtain ⟨b⟩ := A85N12.exists_account hn he
  have hnet : A85N12.net b 2 ≤ Bias79.error N (modulus b.B) b.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hp := pair_price b hn he
  unfold pad at hp
  linarith only [hp,hnet,b.cost,A85N11.account hn,hits_lower b hn he,P13.hpos (above hn)]

#print axioms pair_price
#print axioms sharper
end Pairs

section Returns
open BQ16 (countAt)
open A85N11 (returned)
open A85N14 (needed due cash bill)
open private Article169.A76N15.localCount Article169.A76N15.extra_eq Article169.A76N15.scale
  Article169.A76N15.scale_pos from A76N15
open private Article169.B76N15.lc_le from B76N15
open private Article169.A76N16.pair11 from A76N16
open private Article169.A81N18.Reserve.narrow_lower from A81N18
local notation "lc" => Article169.A76N15.localCount
local notation "smallX" => Article169.A76N15.scale

/-- Only the new pair portion of returned is drawn on the anchored rows. -/
def eleven (N : ℕ) := ∑ p ∈ A78N18.anchored N, (0.0714:ℝ) * (countAt N p 1).choose 2

theorem separate (N : ℕ) :
    eleven N + A79N18.collected N ≤ returned N := by
  unfold eleven A79N18.collected A85N11.returned
  rw [← sum_add_distrib]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (A78N18.sub N)
    (fun _ _ _ => by unfold A85N11.pair Balance78.fee; positivity))
  refine sum_le_sum fun p _ => add_le_add ?_ le_rfl
  unfold A85N11.pair
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

/-- For k anchors the multiplicity is k(5-k), maximal at k=2 and k=3. -/
theorem eleven_cover (hn : threshold ≤ N) :
    0.0119 * (4 * A76N15.raw N - A76N15.extra N (J12a.band N 0)) ≤ eleven N := by
  have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
    simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
    rw [sum_comm]
  rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),
    mul_sum,← sum_sub_distrib,mul_sum,eleven,A78N18.anchored,sum_filter]
  refine sum_le_sum fun p _ => ?_
  change 0.0119 * (4 * (lc N p:ℝ) - ((countAt N p 0:ℝ)-1) * lc N p) ≤ _
  have ht := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at ht
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at ht
  have hk : 5 - (countAt N p 0:ℝ) ≤ ((5-countAt N p 0:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 5 ≤ 5-countAt N p 0 + countAt N p 0 by omega)
  have hm : ∀ k : ℕ, (5-k)*k ≤ 6 := by
    intro k
    by_cases h : k ≤ 5
    · interval_cases k <;> decide
    rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]; decide
  have hr := (Nat.cast_le (α:=ℝ)).mpr (hm (countAt N p 0))
  push_cast at hr
  split
  · linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (lc N p)),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (5-countAt N p 0)),
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2))]
  next h =>
    have hz := not_ne_iff.mp h
    rw [hz] at ht ⊢
    push_cast at ht ⊢
    linarith only [ht]

theorem eleven_price (hn : threshold ≤ N) (he : Even N) :
    0.00000022753146404903052 * H N + 0.00000022753160761040299 * (H N / log N) ≤
      eleven N + 0.0476 * A81N18.Reserve.third N + 0.023800000000000238 * spare a := by
  have hm := A76N15.mass_lower hn
  have hs := mul_le_mul (R71A08.base_tight hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) * 0.0000016823 ≤
    smallX N * A76N15.mass3 N at hs
  have ha : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hp := P13.hpos (above hn)
  have hk : 0 ≤ 3.32 * smallX N * A76N15.mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  have hu := extra_upper a hn he (Subset.refl (J12a.band N 0))
  unfold pad at hu
  linarith only [hs,Article169.A81N18.Reserve.narrow_lower hn he,hu,
    mul_le_mul_of_nonneg_left ha hk,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    eleven_cover hn,spare_nn a]
#print axioms separate
#print axioms eleven_price

def retained (N : ℕ) := release N - (500/89) * 0.0476 * A81N18.Reserve.third N +
  (500/89) * (returned N - eleven N) - needed N

theorem retained_ge (hn : threshold ≤ N) (he : Even N) :
    A85N14.singlePay N - cash N + A81N14.returned N + 1.20446 * A81N18.Reserve.third N +
      B81N14.free N + 0.13074 * (Side75A15.collisions N).card ≤ retained N := by
  unfold retained
  linarith only [release_ge hn he,A85N14.needed_le hn,A79N18.split N,separate N,
    A81N18.Reserve.third_nn N]

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  linarith only [retained_ge hn he,ht,A85N14.cash_le N,A81N18.Reserve.third_nn N,
    B81N14.free_nn N,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card]

def unpaid (N : ℕ) := due N + (500/89)*A85N11.rest N - 2*A78N17.plus00 N - A80N19.offGain80 N

/-- The pair debit can only spend layer two. Refund the other
three layers on this same account, before paying either 011 estimate. -/
theorem charged (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N + returned N +
      0.1004 * (A85N12.net a 1 + A85N12.net a 3 + A85N12.net a 4) ≤
    A85N11.rest N + 0.03529444082629391 * H N := by
  have hp := pair_price a hn he
  have h2 : A85N12.net a 2 ≤ Bias79.error N (modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold pad at hp
  linarith only [hp,h2,A85N12.split_net a,a.cost,A85N11.account hn,hits_lower a hn he,P13.hpos (above hn)]

theorem spare_le : spare a ≤ A85N12.net a 4 :=
  sub_le_self _ (sum_nonneg fun _ _ => abs_nonneg _)

/-- Raw upper bound before any invocation of the rank inequality.
Even the 0011 extension fits inside the remaining pair budget. -/
theorem raw_upper (hn : threshold ≤ N) (he : Even N) :
    B81N14.remaining N + retained N + 0.000003604310413958 * (H N / log N) +
      (500/89) * 0.1004 * (A85N12.net a 1 + A85N12.net a 3 + A85N12.net a 4) ≤
    A85N12.saved N + unpaid N + 0.198279771120779826 * H N + 0.427108 * spare a := by
  have hp := P13.hpos (above hn)
  unfold B81N14.remaining A79N08.higher unpaid retained release
  linarith only [A85N14.exact_debit N,charged a hn he,joint_price a hn he,eleven_price a hn he,
    hp,div_nonneg hp.le (Real.log_natCast_nonneg N),spare_nn a]

theorem remaining_upper (hn : threshold ≤ N) (he : Even N) :
    B81N14.remaining N + retained N + 0.000003604310413958 * (H N / log N) ≤
    A85N12.saved N + unpaid N + 0.198279771120779826 * H N := by
  obtain ⟨b⟩ := A85N12.exists_account hn he
  have h1 : 0 ≤ A85N12.net b 1 := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ A85N12.net b 3 := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [raw_upper b hn he,h1,h3,spare_le b,spare_nn b]

theorem compact_margin (hn : threshold ≤ N) (he : Even N) :
    0.001725839494422882 * H N + 6.189018167501746802 * (H N / log N) + retained N <
    unpaid N + ((Article169.D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [A85N12.rank_margin hn he,remaining_upper hn he]

#print axioms retained_nn
#print axioms charged
#print axioms raw_upper
#print axioms remaining_upper
#print axioms compact_margin
end Returns

section Thin
open Duo55 Base57 BQ16 Balance78
open private Article169.A78N13.debit Article169.A78N13.same Article169.A78N13.mixed
  Article169.A78N13.nn Article169.A78N13.pair_debits Article169.A78N13.sieve from A78N13
open private Article169.BQ16.diag_eq Article169.BQ16.cross_eq Article169.BQ16.side_eq from Route60.Q16
open private Article169.A85N11.choose_table from A85N11
open private Article169.A81N07.small_price from A81N07
open A81N07 (u)
open A85N11 (adjusted returned)
def thin (N p : ℕ) : ℝ :=
  0.04325 * (countAt N p 1).choose 2 +
  0.05775 * ((countAt N p 1:ℝ) * countAt N p 2) +
  0.07225 * (countAt N p 2).choose 2

def exposed (N : ℕ) := (Unified77.free N).filter fun p =>
  Base60.b N p = 2 ∧ u N p = 0 ∧ (N-p).primeFactorsList.length ≤ 4

theorem thin_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, thin N p) ≤ 0.027055785669588393 * H N +
      0.0722500000000007225 * (A85N12.net a 2 + pad N) := by
  have hd (i : ℕ) (hi : i < 3) : BQ16.diag N i ≤
      (∑ t ∈ Article169.A78N13.same N i, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.same N i) := by
    rw [Article169.BQ16.diag_eq N hi]
    exact Article169.A78N13.sieve hn he _
  have h2 : cross N 1 2 ≤ (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) := by
    rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
    exact Article169.A78N13.sieve hn he _
  have h1 := hd 1 (by decide)
  have h3 := hd 2 (by decide)
  obtain ⟨u,v,w⟩ := A81N13.values hn he
  simp only [thin,sum_add_distrib,← mul_sum]
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h1,h2,h3,u,v,w,P13.hpos (above hn),debit_upper a hn he,
    Article169.A78N13.pair_debits N,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

theorem discount (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    A85N11.pair N p - thin N p ≤ max (-adjusted N p) 0 +
      (if Base60.b N p = 2 ∧ u N p = 0 ∧ (N-p).primeFactorsList.length ≤ 4 then 0.02815 else 0) := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have h := Clip76.cap hs
  have eq : A85N11.pair N p - thin N p = 0.02815 * (Base60.b N p).choose 2 := by
    rw [Article169.BQ16.side_eq hs,Article169.A85N11.choose_table _
      (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega))]
    unfold A85N11.pair thin
    push_cast
    ring
  rw [eq]
  have hr := le_max_left (-adjusted N p) 0
  have hz := le_max_right (-adjusted N p) 0
  by_cases hb : 3 ≤ Base60.b N p
  · rw [ite_eq_right (by omega : ¬(Base60.b N p = 2 ∧ u N p = 0 ∧ (N-p).primeFactorsList.length ≤ 4))]
    linarith only [A85N11.many hn hf hb,hr,Nat.cast_nonneg (α:=ℝ) ((Base60.b N p).choose 2),
      Nat.cast_nonneg (α:=ℝ) ((Base60.b N p-1).choose 3),Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  by_cases h2 : Base60.b N p = 2
  · have ha := A85N11.adjusted_eq hf hn
    norm_num [A81N07.hits,h2,Nat.choose] at ha ⊢
    have hc := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)
    split
    · linarith only [hz]
    next hn' =>
      by_cases hu : u N p = 0
      · have hk : (5:ℝ) ≤ (N-p).primeFactorsList.length := by
          exact_mod_cast (show 5 ≤ (N-p).primeFactorsList.length by omega)
        have hbR : (countAt N p 1:ℝ) + countAt N p 2 = 2 := by
          rw [Article169.BQ16.side_eq hs] at h2
          exact_mod_cast h2
        simp only [hu,Nat.cast_zero,Exact78.raw] at ha
        linarith only [ha,hr,hc,hk,hbR,BG09.score_rank (Support77.clean hn hf),Exact78.side_cap N p,
          Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]
      have hm : (1:ℝ) ≤ u N p := by exact_mod_cast (show 1 ≤ u N p by omega)
      linarith only [ha,hr,hc,hm,Article169.A81N07.small_price hn hf]
  simp [h2,Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega)]

theorem thin_account (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, A85N11.pair N p) + A79N18.collected N ≤
    (∑ p ∈ V20.survivors N, thin N p) + returned N + 0.02815 * (exposed N).card := by
  have hs : Unified77.free N ⊆ V20.survivors N := fun _ hf =>
    (mem_inter.mp (Support77.clean hn hf)).1
  have hf := sum_le_sum (s:=Unified77.free N) (fun _ hp => discount hn hp)
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hf
  have hc : A79N18.collected N ≤ ∑ p ∈ V20.survivors N \ Unified77.free N, Balance78.fee N p :=
    sum_le_sum_of_subset_of_nonneg (A78N18.sub N) (fun _ _ _ => by unfold Balance78.fee; positivity)
  have ht : 0 ≤ ∑ p ∈ V20.survivors N \ Unified77.free N, thin N p :=
    sum_nonneg fun _ _ => by unfold thin; positivity
  rw [← sum_sdiff hs,← sum_sdiff hs,returned,sum_add_distrib,exposed]
  linarith only [hf,hc,ht]

theorem thin_upper (hn : threshold ≤ N) (he : Even N) :
    charge N - rebate N + A79N18.collected N ≤ A85N11.rest N +
      0.02203993646473171 * H N + 0.02815 * (exposed N).card := by
  obtain ⟨b⟩ := A85N12.exists_account hn he
  have hnet : A85N12.net b 2 ≤ Bias79.error N (modulus b.B) b.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hp := thin_price b hn he
  unfold pad at hp
  linarith only [hp,hnet,b.cost,A85N11.account hn,thin_account hn,hits_lower b hn he,P13.hpos (above hn)]

theorem thin_margin (hn : threshold ≤ N) (he : Even N) :
    0.07618806887699676 * H N + 6.189016889234288317 * (H N / log N) + release N <
    unpaid N + (563/3560) * (exposed N).card +
      ((Article169.D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := rank_margin hn he
  unfold A85N14.bill bank at h
  unfold unpaid
  linarith only [h,thin_upper hn he,A85N14.needed_le hn,A79N18.split N,P13.hpos (above hn)]

#print axioms discount
#print axioms thin_upper
#print axioms thin_margin
end Thin
end Article169.A86N14
