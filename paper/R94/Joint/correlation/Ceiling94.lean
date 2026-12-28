import Distinct94

/-! Explicit upper bound on the same nonprime count. Use the upper Abel
bound of A86N05 on the extended interval, and bound one sieve transfer
for the entire box. The unresolved difference is quantified below. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000
open scoped Classical
namespace Article169.Ceiling94
open Finset Real Annulus94
open A76N09 (z)
open A86N05 (kernel primitive)
open Extent94 (partners)
open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.Wide94.decreasing Article169.Wide94.tangent from Wide94
local notation "ω" => Article169.BE13.w
variable {N : ℕ} {s : Finset ℕ}

private theorem mass (hn : threshold ≤ N) (hs : s ⊆ small N)
    {a b : ℝ} (ha : 1/6 ≤ a) (hab : a ≤ b)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, ω N p) ≤ b-a+10/log N := by
  have hL := log_pos (Article169.BG06.large hn)
  have h0 := mul_nonneg (show 0 ≤ a by linarith only [ha]) hL.le
  have h1 := mul_le_mul_of_nonneg_right hab hL.le
  have hsub : s ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N a := by
    intro p hp
    have hp' := (Wide94.facts hn (hs hp)).1
    rw [mem_sdiff,Article169.BE13.cut_mem hp',Article169.BE13.cut_mem hp']
    exact ⟨(div_le_iff₀ hL).mp (hu p hp),not_le.mpr ((lt_div_iff₀ hL).mp (hl p hp))⟩
  have hm : Article169.BE13.cut N a ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h1))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub hm]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (a*log N)) / log N ≤ _
  rw [div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans h1)).2]

private theorem abel (hn : threshold ≤ N) (hs : s ⊆ small N)
    {a b : ℝ} (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, ω N p * kernel (z N p)) +
      (b - a + 10/log N - ∑ p ∈ s, ω N p) * kernel b ≤
    primitive b - primitive a + 10/log N * kernel a := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hL := log_pos (Article169.BG06.large hn)
      linarith only [(Article169.Wide94.tangent ha hab hb).1,
        mul_le_mul_of_nonneg_left (Article169.Wide94.decreasing ha hab hb) (by positivity : 0 ≤ 10/log N)]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) hne
    have hpa := (hl p hp).le
    have hpb := hu p hp
    have ht := mass hn hs ha hpa hl hmax
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      hpa (hpb.trans hb) (fun _ h => hl _ (mem_of_mem_erase h))
      (fun _ h => hmax _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (Article169.Wide94.decreasing (ha.trans hpa) hpb hb))
    rw [← add_sum_erase s (ω N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ ω N q * kernel (z N q)) hp]
    linarith only [hi,hm,(Article169.Wide94.tangent (ha.trans hpa) hpb hb).1]

theorem partners_bound (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ small N)
    (hz : z N r ≤ 0.5) :
    ((partners N r).card:ℝ) ≤
      ((1 + 5/log N) * ((N:ℝ)/log N)) * (ω N r * kernel (z N r)) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hn' : 0 < (N:ℝ) := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hr' := (Wide94.facts hn hr).1
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hlr : 0 < log r := log_pos (by exact_mod_cast hr'.one_lt)
  have hlog : log ((N:ℝ)/r) = log N - log r := log_div hn'.ne' hr0.ne'
  have hxN : log N / 2 ≤ log ((N:ℝ)/r) := by
    rw [hlog]; linarith only [(div_le_iff₀ hL).mp hz]
  have hp := A86N05.prime_row hn (s := partners N r) (by positivity) hxN (fun q hq => by
    obtain ⟨hqo,h⟩ := mem_filter.mp hq
    have hq0 := Cover94.tall_sub hn hqo
    obtain ⟨_,pq,hcut⟩ := mem_filter.mp hq0
    have hqn : q < N := lt_of_lt_of_le
      (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr'.one_lt pq.pos) h
    have hlog := log_lt_log (rpow_pos_of_pos hn' _) hcut
    rw [log_rpow hn'] at hlog
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,pq⟩,hlog⟩,(le_div_iff₀ hr0).mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h)
  have hp' := (le_div_iff₀ (by linarith only [hL,hxN] : 0 < log ((N:ℝ)/r))).mpr hp
  refine hp'.trans (le_of_eq ?_)
  have hc : 0 < log N - log r := by linarith only [hL,hxN,hlog]
  rw [hlog]
  unfold Article169.BE13.w kernel z
  rw [show 1 - log r / log N = (log N - log r)/log N by field_simp]
  field_simp

theorem endpoint : primitive 0.41175 - primitive (1/6) ≤ 1.252702253884378214646 := by
  have h := Real.sum_range_sub_log_div_le (x:=((5*1647:ℝ)-2*2353)/(5*1647+2*2353))
    (by norm_num) 22
  have h₂ := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 25
  norm_num [sum_range_succ] at h h₂
  have heq : primitive 0.41175 - primitive (1/6) = log 2 + log ((5*1647:ℝ)/(2*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem weighted (hn : threshold ≤ N) :
    (∑ p ∈ small N, ω N p * kernel (z N p)) ≤ 1.252702253884378214647 := by
  have h := abel hn (Subset.refl (small N)) le_rfl (by norm_num : (1:ℝ)/6 ≤ 0.41175)
    (by norm_num) (fun _ h ↦ (Wide94.facts hn h).2.1) (fun _ h ↦ (Wide94.facts hn h).2.2)
  have he := mul_nonneg (sub_nonneg.mpr (mass hn (Subset.refl (small N)) le_rfl
    (by norm_num : (1:ℝ)/6 ≤ 0.41175) (fun _ h ↦ (Wide94.facts hn h).2.1)
    (fun _ h ↦ (Wide94.facts hn h).2.2))) (by norm_num [kernel] : 0 ≤ kernel 0.41175)
  have hd : 10/log N * kernel (1/6) ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (log_pos (Article169.BG06.large hn))]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [h,he,hd,endpoint]

theorem volume (hn : threshold ≤ N) :
    ((Extent94.box N).card:ℝ) ≤ 1.252702253884378214648 * ((N:ℝ)/log N) := by
  have hv : 5/log N ≤ 5/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have h := sum_le_sum (s:=small N) fun r hr ↦
    partners_bound hn hr ((Wide94.facts hn hr).2.2.trans (by norm_num))
  rw [← mul_sum,← Extent94.area,mul_right_comm] at h
  have hl := log_natCast_nonneg N
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (weighted hn) (by positivity : (0:ℝ) ≤ 1 + 5/log N)).trans ?_
  linarith only [hv]

open Composite94 (wide)
open A94N19 (tight)
open A90N09.Joint (payment weight)
open C86N05 (rem)
open Distinct94 (composites balanced)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

def gross (N : ℕ) := ∑ x ∈ Extent94.box N, pay N true x
def refund (N : ℕ) := gross N - ((wide N).card:ℝ)

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N := by
  unfold refund gross wide
  rw [sub_nonneg,← sum_boole]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn hx).2
  by_cases hs : A94N19.screened N x
  · rw [ite_eq_left hs]
    exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact hs.2.2)
  rw [ite_eq_right hs]
  exact B90N03.test_nn N x

theorem gross_le (hn : threshold ≤ N) (he : Even N) :
    gross N < 10.02161803107502573723 * H N := by
  have hm := A90N09.Joint.mass_bound hn he
  have hv := volume hn
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (Article169.BG06.large hn)
  have hp := div_pos hc hl
  have h : (A90N09.Joint.mass N + epsilon N) ≤ 8.000000000000000016 * (CN N / log N) := by
    unfold epsilon
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hf := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (Extent94.box N).card)).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [show 8.000000000000000016 * (CN N / log N) * (1.252702253884378214648 * ((N:ℝ)/log N))
    = 8.000000000000000016 * 1.252702253884378214648 * H N by unfold H; ring] at hf
  have ha := (abs_le.mp (upper_approx (S:=small N) (T:=tall N) hn he (filter_subset _ _)
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))).2
  unfold gross Extent94.box
  unfold Extent94.box at hf
  linarith only [hf,ha,P13.hpos (above hn)]

def short (N : ℕ) := (tight N).filter fun x ↦ balanced (N-rem N x)

theorem flip {x : ℕ × ℕ} (hx : x ∈ tight N) : x.swap ∈ tight N := by
  obtain ⟨hs,ht⟩ := mem_filter.mp hx
  obtain ⟨ho,hi⟩ := mem_sdiff.mp hs
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨A94N10.flip_region ho,
    fun h ↦ hi (by simpa using A94N10.flip_region h)⟩,?_⟩
  unfold A94N19.screened
  rw [A94N10.rem_flip]
  exact ht

theorem doubled (N : ℕ) :
    2 * ((short N).image (rem N)).card ≤ (tight N).card := by
  let f (x : ℕ × ℕ) := (rem N x,decide (x.1 < x.2))
  have hs : ((short N).image (rem N)) ×ˢ (univ : Finset Bool) ⊆ (tight N).image f := by
    rintro ⟨m,b⟩ h
    obtain ⟨x,hx,e⟩ := mem_image.mp (mem_product.mp h).1
    change rem N x = m at e
    subst m
    obtain ⟨hx,hfit⟩ := mem_filter.mp hx
    have hu := (mem_sdiff.mp (mem_filter.mp hx).1).1
    obtain ⟨hr,hq,ht⟩ := A94N10.data hu
    have hoff : x.1 ≠ x.2 := by
      intro e
      apply P01.disjoint b170 (N - rem N x)
      refine ⟨Or.inr hfit,x.1,x.2,hr,hq,e.le,Nat.sub_sub_self ht,?_⟩
      rw [e]
      exact rpow_lt_self_of_one_lt (by exact_mod_cast hq.one_lt) (by norm_num [b170])
    by_cases hb : decide (x.1 < x.2) = b
    · exact mem_image.mpr ⟨x,hx,Prod.ext rfl hb⟩
    refine mem_image.mpr ⟨x.swap,flip hx,Prod.ext (A94N10.rem_flip _ _) ?_⟩
    change decide (x.2 < x.1) = b
    cases b <;> simp at hb ⊢ <;> omega
  have h := (card_le_card hs).trans card_image_le
  rwa [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h

theorem cover (N : ℕ) : composites N ⊆ (wide N).image (rem N) ∪ (short N).image (rem N) := by
  intro m hm
  obtain ⟨ha,hp⟩ := mem_filter.mp hm
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  rcases mem_union.mp hx with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨x,(mem_union.mp h).resolve_right
      (fun k ↦ hp (mem_filter.mp k).2),rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨(mem_union.mp h).resolve_right
    (fun k ↦ hp (mem_filter.mp (mem_sdiff.mp k).1).2),hb⟩,rfl⟩)

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((composites N).card:ℝ) + refund N < 10.02208089270747445248 * H N := by
  have h := (card_le_card (cover N)).trans (card_union_le _ _)
  have hw : ((wide N).image (rem N)).card ≤ (wide N).card := card_image_le
  have hd := doubled N
  have ha : 2 * (composites N).card ≤ 2 * (wide N).card + (tight N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hc
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (A94N19.tight_sub hn))
  have h₂ := (Shell93.interval hn he).2
  unfold refund
  linarith only [hc,h₁,h₂,gross_le hn he,P13.hpos (above hn)]

theorem interval (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Distinct94.limit N < ((composites N).card:ℝ) ∧
    ((composites N).card:ℝ) < 10.02208089270747445248 * H N - refund N := by
  exact ⟨by linarith only [hd,Distinct94.margin hn he],lt_sub_iff_add_lt.mpr (upper hn he)⟩

theorem side (hn : threshold ≤ N) (he : Even N)
    (h : 3.0753072191728355663301 * H N ≤ refund N + Composite94.credit N / 2) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply Distinct94.point hn he
  unfold Distinct94.limit
  linarith only [upper hn he,h]

#print axioms volume
#print axioms doubled
#print axioms upper
#print axioms interval
#print axioms side
end Article169.Ceiling94
