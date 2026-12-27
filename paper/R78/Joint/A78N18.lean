import Pair77
import B76N15
import QuarticEnvelope74

/-! A row without an anchor is left to Pair77. On the other rows the
fee is available in full. Use a fourth anchor moment to control the
multiplicity of the 011, 012 and 022 contributions simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A78N18
open Finset Real Sift BQ16 Base57 Charge55 Filter Anchor57
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.R70A15.budget from R70A15
open private Article169.B76N15.lc_le from B76N15
open private Article169.A76N15.localCount from A76N15
open private Article169.A76N16.pair11 from A76N16
variable {N p : ℕ}

def anchored (N : ℕ) := (V20.survivors N).filter fun p => countAt N p 0 ≠ 0
def recovered (N : ℕ) := ∑ p ∈ anchored N, Pair77.fee N p
def mixed (N : ℕ) := ∑ p ∈ V20.survivors N,
  (countAt N p 0:ℝ) * ((countAt N p 1:ℝ) * countAt N p 2)

theorem sub (N : ℕ) : anchored N ⊆ V20.survivors N \ Unified77.free N := by
  intro p hp
  obtain ⟨hv,hk⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨hv,fun hf => hk (mem_filter.mp hf).2⟩

theorem rebate_ge (N : ℕ) : recovered N ≤ Pair77.rebate N := by
  unfold Pair77.rebate
  exact le_add_of_le_of_nonneg
    (sum_le_sum_of_subset_of_nonneg (sub N) fun _ _ _ => by unfold Pair77.fee; positivity)
    (sum_nonneg fun _ _ => le_max_right _ _)

theorem check : ∀ k x y : Fin 12, 100*k.val + 120*(x.val+y.val) ≤ 1148 →
    84760 * (k.val * x.val.choose 2) + 73644 * (k.val * (x.val*y.val)) +
      50964 * (k.val * y.val.choose 2) + 23237 * ((5-k.val) * (k.val * x.val.choose 2)) ≤
      756 * (if k.val ≠ 0 then Pair77.units x.val y.val else 0) + 12408 * k.val.choose 4 := by
  decide +kernel

private theorem bonus_bound (hn : threshold ≤ N) (p : ℕ) :
    7560000 * (0.29827 * B76N15.addend N p) ≤
      23237 * (((5-countAt N p 0:ℕ):ℝ) *
        ((countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ))) := by
  have h := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at h
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at h
  have ht : B76N15.taper (start N p).card = ((5-countAt N p 0:ℕ):ℝ)/4 := by
    change max (0:ℝ) (1 - ((countAt N p 0:ℝ)-1)/4) = _
    by_cases hk : countAt N p 0 ≤ 5
    · have hk' : (countAt N p 0:ℝ) ≤ 5 := by exact_mod_cast hk
      rw [Nat.cast_sub hk,max_eq_right (by linarith only [hk'])]
      push_cast
      ring
    have hk' : (5:ℝ) < countAt N p 0 := by exact_mod_cast (lt_of_not_ge hk)
    rw [Nat.sub_eq_zero_of_le (lt_of_not_ge hk).le,max_eq_left (by linarith only [hk'])]
    norm_num
  rw [B76N15.addend,ht]
  have hs := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (5-countAt N p 0))
  linarith only [hs,mul_nonneg (Nat.cast_nonneg (α := ℝ) (5-countAt N p 0))
    (Nat.cast_nonneg (α := ℝ) (Article169.A76N15.localCount N p))]

private theorem point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    84760 * ((countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ)) +
    73644 * ((countAt N p 0:ℝ) * ((countAt N p 1:ℝ) * countAt N p 2)) +
    50964 * ((countAt N p 0:ℝ) * ((countAt N p 2).choose 2:ℝ)) +
    7560000 * (0.29827 * B76N15.addend N p) ≤
    7560000 * (if countAt N p 0 ≠ 0 then Pair77.fee N p else 0) +
    12408 * ((countAt N p 0).choose 4:ℝ) := by
  have h := Article169.R70A15.budget hp
  rw [Article169.BQ16.side_eq hp] at h
  change 100*countAt N p 0 + 120*(countAt N p 1+countAt N p 2) ≤ 1148 at h
  have hc := check ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ h
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  dsimp only at hh
  push_cast at hh
  unfold Pair77.fee
  by_cases hk : countAt N p 0 ≠ 0
  · rw [ite_eq_left hk] at hh ⊢
    linarith only [hh,bonus_bound hn p]
  rw [ite_eq_right hk] at hh ⊢
  linarith only [hh,bonus_bound hn p]

theorem joint (hn : threshold ≤ N) :
    84760 * Fine66.tri N 0 1 + 73644 * mixed N + 50964 * Fine66.tri N 0 2 +
    7560000 * (0.29827 * B76N15.bonus N) ≤
    7560000 * recovered N + 12408 * Quartic70.fourth N := by
  have hb : B76N15.bonus N ≤ ∑ p ∈ V20.survivors N, B76N15.addend N p := by
    refine sum_le_sum_of_subset_of_nonneg (show Base57.clean N ⊆ V20.survivors N from inter_subset_left)
      (fun p _ _ => ?_)
    exact mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (Nat.cast_nonneg _)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by norm_num)) (by norm_num))) ?_
  rw [recovered,anchored,sum_filter]
  simp only [Fine66.tri,mixed,Quartic70.fourth,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hp => point hn hp

#print axioms joint

/-! A separate 012 rectangle. Taking only the worst product in the box
would give a zero lower sieve. Instead integrate a signed affine minorant
against the three reciprocal measures. -/
section Rectangle
open Duo55 GoldbachBelowTwo.Sieve
open private Article169.Next75A19.strip Article169.Next75A19.mass
  Article169.Next75A19.strip_mass from Next75A19
open private Article169.A76N15.stripSub from A76N15
open private Article169.BQ16.early Article169.BQ16.apart Article169.BQ16.inject from Route60.Q16
open private Article169.BG17.fits from Route57.G17
open private Article169.R66A01.constant_lower from R66A01
open private Article169.BD11.inside from Route55.D11
attribute [local irreducible] Mertens52.eps
local notation "strip" => Article169.Next75A19.strip
private def band (N : ℕ) (a : ℝ) := strip N a (a+0.007)
private def box (N : ℕ) := band N ordinary ×ˢ band N 0.105 ×ˢ band N 0.1195
private def pack (u : ℕ × ℕ × ℕ) : Finset ℕ := {u.1,u.2.1,u.2.2}
private def family (N : ℕ) := (box N).image pack
variable {r s t : ℕ}

private theorem facts (hn : threshold ≤ N) (hu : (r,s,t) ∈ box N) :
    r ∈ J12a.band N 0 ∧ s ∈ J12a.band N 1 ∧ t ∈ J12a.band N 2 := by
  obtain ⟨hr,hst⟩ := mem_product.mp hu
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  exact ⟨Article169.A76N15.stripSub hn (by decide : 0 < 16)
    (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])
    (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary]) hr,
    Article169.A76N15.stripSub hn (by decide : 1 < 16)
    (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD]) hs,
    Article169.A76N15.stripSub hn (by decide : 2 < 16)
    (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD]) ht⟩

private theorem distinct (hn : threshold ≤ N) (hu : (r,s,t) ∈ box N) :
    r ∉ ({s,t} : Finset ℕ) ∧ s ≠ t := by
  obtain ⟨hr,hs,ht⟩ := facts hn hu
  simp only [mem_insert,mem_singleton,not_or]
  exact ⟨⟨Article169.BQ16.apart (by decide) hr hs,Article169.BQ16.apart (by decide) hr ht⟩,
    Article169.BQ16.apart (by decide) hs ht⟩

private theorem inj (hn : threshold ≤ N) : Set.InjOn pack ↑(box N) := by
  rintro ⟨r,s,t⟩ hu ⟨q,v,w⟩ hv h
  obtain ⟨hr,hs,ht⟩ := facts hn hu
  obtain ⟨hq,hv',hw⟩ := facts hn hv
  change ({r,s,t} : Finset ℕ) = {q,v,w} at h
  have hm : r ∈ ({q,v,w} : Finset ℕ) := h ▸ mem_insert_self _ _
  simp only [mem_insert,mem_singleton] at hm
  have he : r = q := hm.resolve_right (not_or.mpr
    ⟨Article169.BQ16.apart (by decide) hr hv',Article169.BQ16.apart (by decide) hr hw⟩)
  subst q
  have e := congrArg (fun z : Finset ℕ => z.erase r) h
  simp only [erase_insert (distinct hn hu).1,erase_insert (distinct hn hv).1] at e
  exact Prod.ext rfl (Article169.BQ16.inject (by decide : 1 ≠ 2) N
    (show (s,t) ∈ J12a.band N 1 ×ˢ J12a.band N 2 from mem_product.mpr ⟨hs,ht⟩)
    (show (v,w) ∈ J12a.band N 1 ×ˢ J12a.band N 2 from mem_product.mpr ⟨hv',hw⟩) e)

private theorem incl (hn : threshold ≤ N) : family N ⊆ (early N).powersetCard 3 := by
  intro u hu
  obtain ⟨⟨r,s,t⟩,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨hr,hs,ht⟩ := facts hn hx
  obtain ⟨hnr,hne⟩ := distinct hn hx
  change ({r,s,t} : Finset ℕ) ∈ _
  exact mem_powersetCard.mpr ⟨insert_subset (Article169.BQ16.early (by decide) hr)
    (insert_subset (Article169.BQ16.early (by decide) hs)
      (singleton_subset_iff.mpr (Article169.BQ16.early (by decide) ht))),
    by rw [card_insert_of_notMem hnr,card_pair hne]⟩

private theorem transpose (hn : threshold ≤ N) :
    (∑ u ∈ family N, V04.restricted N ordinary (fun _ => 1) (modulus u)) ≤ mixed N := by
  rw [family,sum_image (inj hn)]
  simp only [mixed,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := box N)]
  refine sum_le_sum fun p _ => ?_
  let f (i : ℕ) := (J12a.band N i).filter fun q => q ∣ N-p
  have hs : (box N).filter (fun u => modulus (pack u) ∣ N-p) ⊆ f 0 ×ˢ f 1 ×ˢ f 2 := by
    rintro ⟨r,s,t⟩ h
    obtain ⟨hu,hd⟩ := mem_filter.mp h
    obtain ⟨hr,hs,ht⟩ := facts hn hu
    have hm := (mem_powersetCard.mp (incl hn (mem_image_of_mem pack hu))).1
    have hall := (Q10.forall_dvd_iff_prod_dvd _ (N-p)
      (fun q hq => BD05.early_prime N q (hm hq))).mpr hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,hall r (mem_insert_self _ _)⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hs,hall s (mem_insert_of_mem (mem_insert_self _ _))⟩,
      mem_filter.mpr ⟨ht,hall t (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩⟩⟩
  have h := card_le_card hs
  rw [card_product,card_product] at h
  rw [sum_boole]
  exact_mod_cast h

private theorem moment (hn : threshold ≤ N) {a : ℝ} (ha : 0.01 ≤ a) :
    (∑ q ∈ band N a, (log q / log N) / ((q:ℝ)-1)) ≤ 0.007 + 1/10^12 := by
  let b := a + 0.007
  have hab : a ≤ b := by unfold b; linarith
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : band N a ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ band N a, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    unfold b at hhigh
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private theorem line {v : ℝ} (hv : v ≤ 2.165) :
    1.5 * (v-2) ≤ buchstabf cBuchstab v := by
  by_cases h : 2 ≤ v
  · have hv0 : 0 < v := by linarith only [h]
    have ha : 0 ≤ (v-2)/v := div_nonneg (sub_nonneg.mpr h) hv0.le
    have hb : (v-2)/v < 1 := (div_lt_one hv0).mpr (by linarith)
    have hl := sum_range_le_log_div ha hb 1
    rw [show (1+(v-2)/v)/(1-(v-2)/v) = v-1 by
      rw [div_eq_iff (by linarith only [hb] : 1-(v-2)/v ≠ 0)]
      field_simp; ring] at hl
    norm_num [sum_range_succ] at hl
    have hx : 0 ≤ log (v-1) := log_nonneg (by linarith only [h])
    have hg : 1.5 * v^2 ≤ 2 * 3.56214474 := by
      linarith only [pow_le_pow_left₀ hv0.le hv 2]
    rw [buchstabf_eq_on_2_4 _ h (by linarith only [hv]),le_div_iff₀ hv0]
    apply le_of_mul_le_mul_right _ hv0
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hx) hv0.le
    have hm : 2 * (v-2) ≤ log (v-1) * v :=
      (div_le_iff₀ hv0).mp (by rw [mul_div_assoc]; linarith only [hl])
    linarith only [hu,hm,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr h)]
  rw [buchstabf_le_two _ (le_of_not_ge h)]
  linarith only [le_of_not_ge h]

open private Article169.Next75A18.limits from Next75A18

private def gap (N : ℕ) (a : ℝ) (q : ℕ) := a + 0.00350001 - V04.size N q
private theorem factor (hn : threshold ≤ N) (hu : (r,s,t) ∈ box N) :
    0.06553 + 17.235 * (gap N ordinary r + gap N 0.105 s + gap N 0.1195 t) ≤
      Kernel53.factor false N ordinary (BE07.radius N (pack (r,s,t))) := by
  let u := pack (r,s,t)
  let L := Kernel53.level N ordinary (BE07.radius N u)
  let e := V04.size N r + (V04.size N s + V04.size N t)
  let v := log L / log (Core53.z N ordinary)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  obtain ⟨hr,hs,ht⟩ := facts hn hu
  have lo : ordinary + 0.105 + 0.1195 ≤ e := by
    have h1 := (Article169.Next75A18.limits hn (by decide) hr).1
    have h2 := (Article169.Next75A18.limits hn (by decide) hs).1
    have h3 := (Article169.Next75A18.limits hn (by decide) ht).1
    norm_num [Range52.edge,Tables.edges,List.getD] at h1 h2 h3
    unfold ordinary e
    linarith only [h1,h2,h3]
  have eq (q i : ℕ) (hq : q ∈ J12a.band N i) : (N:ℝ) ^ V04.size N q = q := by
    have hp : 0 < (q:ℝ) := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
    apply Real.log_injOn_pos (by exact rpow_pos_of_pos h0 _) hp
    rw [log_rpow h0,V04.size,div_mul_cancel₀ _ (log_pos hN).ne']
  have prod : (modulus u:ℝ) = (N:ℝ)^e := by
    obtain ⟨hnr,hne⟩ := distinct hn hu
    change (modulus {r,s,t}:ℝ) = _
    rw [modulus,prod_insert hnr,prod_pair hne,Nat.cast_mul,Nat.cast_mul]
    unfold e
    rw [rpow_add h0,rpow_add h0,eq r 0 hr,eq s 1 hs,eq t 2 ht]
  have hm : 0 < (modulus u:ℝ) := prod.symm ▸ rpow_pos_of_pos h0 _
  have hp : (N:ℝ)^(0.499899-e) ≤ L := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm,prod,← rpow_add h0,sub_add_cancel]
  have hm' : L ≤ (N:ℝ)^(0.499899-e) := by
    apply le_of_mul_le_mul_left _ hm
    refine (BG17.support hn (incl hn (show u ∈ family N from mem_image_of_mem pack hu))).trans ?_
    rw [prod,← rpow_add h0,add_sub_cancel]
  have hv : v = (0.499899-e)/ordinary := by
    unfold v
    rw [le_antisymm hm' hp,log_rpow h0,Core53.z,log_rpow h0]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hu' : v ≤ 2.165 := by
    rw [hv,div_le_iff₀ (by norm_num [ordinary] : 0 < ordinary)]
    unfold ordinary at lo ⊢
    linarith only [lo]
  have hline := line hu'
  rw [hv] at hline
  change _ ≤ Kernel53.factor false N ordinary (BE07.radius N u)
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  change _ ≤ buchstabf cBuchstab v - 25000 * Mertens52.eps
  rw [hv]
  unfold gap
  unfold ordinary e at hline ⊢
  linarith only [hline,Positive54.eps_small]

private def surplus (N : ℕ) (a : ℝ) := ∑ q ∈ band N a, gap N a q * (1/((q:ℝ)-1))

private theorem axis (hn : threshold ≤ N) {a : ℝ} (ha : 0.01 ≤ a) (hu : a ≤ 0.12) :
    0 ≤ surplus N a := by
  have hm := Article169.Next75A19.strip_mass hn ha
    (show a ≤ a+0.007 by linarith) (by linarith only [hu])
  change Article169.Next75A19.mass a (a+0.007) ≤ Z10.mass (band N a) at hm
  have h : 0.007 + 1/10^12 ≤ (a+0.00350001) * Article169.Next75A19.mass a (a+0.007) := by
    unfold Article169.Next75A19.mass
    have h0 : 0 < a+0.007+a := by linarith
    field_simp
    nlinarith only [ha,hu,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]
  have hm' := (moment hn ha).trans (h.trans (mul_le_mul_of_nonneg_left hm (by linarith only [ha])))
  unfold surplus gap V04.size
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact sub_nonneg.mpr hm'

private def wt (p : ℕ) : ℝ := 1/((p:ℝ)-1)
private def axisWt (N : ℕ) (a : ℝ) (p : ℕ) := gap N a p * wt p

private theorem sep (N : ℕ) (f g h : ℕ → ℝ) :
    (∑ q ∈ band N ordinary, f q) *
    ((∑ q ∈ band N 0.105, g q) * (∑ q ∈ band N 0.1195, h q)) =
    ∑ u ∈ box N, f u.1 * (g u.2.1 * h u.2.2) := by
  simp only [box,sum_product,← mul_sum,← sum_mul]

private theorem mt (hn : threshold ≤ N) (hu : (r,s,t) ∈ box N) :
    (1:ℝ)/((modulus (pack (r,s,t))).totient:ℝ) = wt r * (wt s * wt t) := by
  have h := (mem_powersetCard.mp (incl hn (mem_image_of_mem pack hu))).1
  have pr : ∀ q ∈ pack (r,s,t), q.Prime := fun q hq => BD05.early_prime N q (h hq)
  obtain ⟨hnr,hne⟩ := distinct hn hu
  rw [← Z13.rho_eq pr,Y05.rho,pack,prod_insert hnr,prod_pair hne]
  rfl

private def price (N : ℕ) (u : Finset ℕ) :=
  Kernel53.factor false N ordinary (BE07.radius N u) * (1/((modulus u).totient:ℝ))

private theorem integral (hn : threshold ≤ N) :
    0.000018603 ≤ ∑ u ∈ family N, price N u := by
  have h0 : 0.07732055 ≤ Z10.mass (band N ordinary) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [ordinary]))
    norm_num [Article169.Next75A19.mass,ordinary]
  have h1 : 0.06451612 ≤ Z10.mass (band N 0.105) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num) (by norm_num) (by norm_num))
    norm_num [Article169.Next75A19.mass]
  have h2 : 0.05691056 ≤ Z10.mass (band N 0.1195) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num) (by norm_num) (by norm_num))
    norm_num [Article169.Next75A19.mass]
  have e0 := le_trans (by norm_num : (0:ℝ) ≤ 0.07732055) h0
  have e1 := le_trans (by norm_num : (0:ℝ) ≤ 0.06451612) h1
  have e2 := le_trans (by norm_num : (0:ℝ) ≤ 0.05691056) h2
  let m (a : ℝ) := Z10.mass (band N a)
  have b : 0.000018603 ≤ 0.06553 * (m ordinary * (m 0.105 * m 0.1195)) :=
    le_trans (by norm_num : (0.000018603:ℝ) ≤ 0.06553 * (0.07732055 * (0.06451612 * 0.05691056)))
      (mul_le_mul_of_nonneg_left (mul_le_mul h0 (mul_le_mul h1 h2 (by norm_num) e1)
        (by norm_num) e0) (by norm_num))
  have z : 0 ≤ 17.235 * (surplus N ordinary * (m 0.105 * m 0.1195) +
      m ordinary * (surplus N 0.105 * m 0.1195) + m ordinary * (m 0.105 * surplus N 0.1195)) :=
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg
      (mul_nonneg (axis hn (by norm_num [ordinary]) (by norm_num [ordinary])) (mul_nonneg e1 e2))
      (mul_nonneg e0 (mul_nonneg (axis hn (by norm_num) (by norm_num)) e2)))
      (mul_nonneg e0 (mul_nonneg e1 (axis hn (by norm_num) (by norm_num)))))
  refine le_trans (le_add_of_le_of_nonneg b z) ?_
  have hm (a : ℝ) : m a = ∑ q ∈ band N a, wt q := rfl
  have hs (a : ℝ) : surplus N a = ∑ q ∈ band N a, axisWt N a q := rfl
  simp only [hm,hs,sep]
  rw [family,sum_image (inj hn)]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun ⟨r,s,t⟩ hu => ?_
  have hp : 0 ≤ wt r * (wt s * wt t) := by rw [← mt hn hu]; positivity
  rw [price,mt hn hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor hn hu) hp)
  unfold axisWt
  dsimp only
  exact le_of_eq (by ring)

private theorem actual (hn : threshold ≤ N) (he : Even N) :
    0.000018603 * (T09.X N * Q11.density (small N ordinary)) - 3 * totalErr N ≤ mixed N := by
  have herr : (∑ u ∈ family N, BG08.loss N (BE07.radius N) u) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ h => BG17.support hn (incl hn h)) false (by norm_num)
      (fun _ _ => BL17.beta_le_two hn he _ _)
    intro u h
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (incl hn h)
    exact ⟨l,hl⟩
  have hv := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine (sub_le_sub (mul_le_mul_of_nonneg_right (integral hn) hv) herr).trans
    (le_trans ?_ (transpose hn))
  rw [sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun u _ => ?_
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus u) (BE07.radius N u)).1
  have heq : price N u * (T09.X N * Q11.density (small N ordinary)) =
      Ideal53.price false N (modulus u) ordinary (BE07.radius N u) (T09.X N) := by
    unfold price Ideal53.price
    ring
  rw [heq,BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.00024001 * H N + 0.00024 * (H N / log N) - 3 * totalErr N < mixed N := by
  have hp := P13.hpos (above hn)
  linarith only [actual hn he,R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]
end Rectangle

#print axioms mixed_lower


open private Article169.BQ16.apart from Route60.Q16
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A19.marked Article169.Next75A19.sub Article169.Next75A19.dis
  Article169.Next75A19.subset Article169.Next75A19.prices from Next75A19
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.first
  Article169.BQ14.side_sub Article169.BQ14.moment Article169.BQ14.transpose from Route60.Q14
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "marks" => Article169.Next75A19.marked
private def loss (N : ℕ) (s : Finset (Finset ℕ)) :=
  ∑ u ∈ s, BG08.loss N (BE07.radius N) u

private theorem actual012 (hn : threshold ≤ N) (he : Even N) :
    0.000018603 * (T09.X N * Q11.density (small N ordinary)) - loss N (family N) ≤ mixed N := by
  have hv := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine (sub_le_sub (mul_le_mul_of_nonneg_right (integral hn) hv) (le_refl (loss N (family N)))).trans
    (le_trans ?_ (transpose hn))
  rw [loss,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun u _ => ?_
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus u) (BE07.radius N u)).1
  have heq : price N u * (T09.X N * Q11.density (small N ordinary)) =
      Ideal53.price false N (modulus u) ordinary (BE07.radius N u) (T09.X N) := by
    unfold price Ideal53.price
    ring
  rw [heq,BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem actual011 (hn : threshold ≤ N) (he : Even N) :
    0.002009511266547 * (H N + 0.99999999999 * (H N / log N)) -
      loss N (marks N) < Fine66.tri N 0 1 := by
  change _ < Article169.BQ14.moment N (J12a.band N 0) (J12a.band N 1)
  rw [Article169.BQ14.transpose (Article169.BQ14.first N)
    ((Article169.Next75A19.sub N).trans (Article169.BQ14.side_sub N)) (Article169.Next75A19.dis N)]
  refine lt_of_lt_of_le (sub_lt_sub_right (Article169.Next75A19.prices hn he) _) ?_
  rw [loss,← sum_sub_distrib]
  refine sum_le_sum fun u _ => le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus u) (BE07.radius N u)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem separated (hn : threshold ≤ N) : Disjoint (marks N) (family N) := by
  refine disjoint_left.mpr ?_
  intro u ha hb
  obtain ⟨⟨r,s,t⟩,hx,rfl⟩ := mem_image.mp hb
  have ht := (facts hn hx).2.2
  have hm : t ∈ pack (r,s,t) := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨⟨q,v⟩,hw,he⟩ := mem_image.mp ha
  obtain ⟨hq,hv⟩ := mem_product.mp hw
  rw [← he] at hm
  change t ∈ insert q v at hm
  rcases mem_insert.mp hm with h|h
  · exact Article169.BQ16.apart (by decide) ht hq h
  exact Article169.BQ16.apart (by decide : 2 ≠ 1) ht ((mem_powersetCard.mp hv).1 h) rfl

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    loss N (marks N) + loss N (family N) ≤ 1.00000000000001 * R70A12.markedErr N := by
  let U := marks N ∪ family N
  have hs : U ⊆ (Duo55.early N).powersetCard 3 :=
    union_subset (Article169.Next75A19.subset N) (incl hn)
  have hb (t : Finset ℕ) (_ : t ∈ U) :
      |T04.beta false N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have hne (t : Finset ℕ) (ht : t ∈ U) : 0 < t.card := by
    rw [(mem_powersetCard.mp (hs ht)).2]; decide
  have hh (t : Finset ℕ) (ht : t ∈ U) : ∃ l, t ∈ Scheme53.eligible N l := by
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (hs ht)
    exact ⟨l,hl⟩
  have h := Article169.Next75A17.mixed_abs_sum (s := U) (D := BE07.radius N) hn hne hh
    (fun _ ht => BG17.support hn (hs ht)) (fun _ => false) (by norm_num) hb
  rw [loss,loss,← sum_union (separated hn)]
  rw [show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num]
  exact h

theorem anchor_lower (hn : threshold ≤ N) (he : Even N) :
    0.00002195158694637 * H N + 0.00002486801690883 * (H N / log N) -
      0.078471305123 * totalErr N + (4247/630000) * Fine66.tri N 0 2 < recovered N := by
  have hp := P13.hpos (above hn)
  have hl : 0 ≤ loss N (family N) := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N),Band55.total_nonneg N,
    joint hn,actual011 hn he,actual012 hn he,shared hn he,R70A12.marked_le N,hl,
    R71A08.base_tight hn he,B76N15.bonus_lower hn he,QuarticEnvelope74.bound hn he]

#print axioms anchor_lower

/-- Unused fee on the other nonfree rows and the original free-row clipping.
No part of this term occurs in the analytic lower bound for anchored rows. -/
def remainder (N : ℕ) :=
  (∑ p ∈ (V20.survivors N \ Unified77.free N) \ anchored N, Pair77.fee N p) +
  ∑ p ∈ Unified77.free N,
    max (Pair77.fee N p - max (score N p + Unified77.side N p) 0) 0

theorem remainder_nonneg (N : ℕ) : 0 ≤ remainder N :=
  add_nonneg (sum_nonneg fun _ _ => by unfold Pair77.fee; positivity)
    (sum_nonneg fun _ _ => le_max_right _ _)

theorem rebate_eq (N : ℕ) : Pair77.rebate N = recovered N + remainder N := by
  rw [remainder,sum_sdiff_eq_sub (sub N),Pair77.rebate,recovered]
  ring

def extra (N : ℕ) := remainder N + (4247/630000) * Fine66.tri N 0 2

theorem extra_nonneg (N : ℕ) : 0 ≤ extra N :=
  add_nonneg (remainder_nonneg N) (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem rebate_lower (hn : threshold ≤ N) (he : Even N) :
    0.00002195158694637 * H N + 0.00002486801690883 * (H N / log N) -
      0.078471305123 * totalErr N + extra N < Pair77.rebate N := by
  rw [rebate_eq,extra]
  linarith only [anchor_lower hn he]

theorem share (hn : threshold ≤ N) (he : Even N) :
    0.000898938 * Pair77.spent N + extra N <
      Pair77.rebate N + 0.079409 * totalErr N := by
  have hp := P13.hpos (above hn)
  linarith only [Pair77.upper hn he,rebate_lower hn he,hp,Band55.total_nonneg N,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem net_spent (hn : threshold ≤ N) (he : Even N) :
    Pair77.spent N - Pair77.rebate N + extra N + 0.00002486801690883 * (H N / log N) <
      0.02439750636559463 * H N + 1.120971305123 * totalErr N := by
  linarith only [Pair77.upper hn he,rebate_lower hn he]

/-- Price the anchored rows analytically, preserving all remaining credits. -/
def bill (N : ℕ) := Pair77.rest N + (500/89) * (Pair77.charge N - extra N)

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.275671349126949 * H N + 5.96388773239796 * (H N / log N) -
      48.625851 * totalErr N - bill N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have h := Pair77.count hn he
  unfold Pair77.cost at h
  unfold bill
  linarith only [h,rebate_lower hn he,hp,Band55.total_nonneg N,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.00002195158694636 * H N + extra N < Pair77.rebate N ∧
    0.000898938 * Pair77.spent N + extra N < Pair77.rebate N ∧
    0.022232940441579 * H N + 5.96388773239796 * (H N / log N) -
      bill N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Ux17.bv_l1,A77N09.off_diagonal]
    with N hn hu hd he
  change totalErr N ≤ H N / 10^149 at hu
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  exact ⟨by linarith only [rebate_lower hn he,hu,hp,hq],
    by linarith only [rebate_lower hn he,Pair77.upper hn he,hu,hp,hq],
    by linarith only [count hn he,hd he,hu,hp]⟩

#print axioms rebate_lower
#print axioms share
#print axioms net_spent
#print axioms count
#print axioms eventual
end Article169.A78N18
