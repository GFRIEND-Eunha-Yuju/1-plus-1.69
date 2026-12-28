import A97N02

/-! The entire moving-window certificate has an almost optimal empty window. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A98N08
open Real Finset A97N02
open A86N05 (kernel primitive)
open A95N11 (rate)
open Distinct94 (outputs)
open B95N17 (actual)
open private Article169.Wide94.tangent Article169.Wide94.decreasing from Wide94
variable {N : ℕ} {l t : ℝ}

def gap (N : ℕ) (l t : ℝ) :=
  ((core N l t).card:ℝ) - available l t * H N - allowance N l t

def fixed (N : ℕ) :=
  ((actual N).card:ℝ) - (outputs N).card + (A97N02.cost + rate/10^28)*H N -
  B95N20.credit N - Risk96.premium N - (A93N10.hits N).card -
    (A95N18.supplement N).card - rounding N

def loss (N : ℕ) (l t : ℝ) := (tracked N l t \ clean N l t).card

theorem identity (hn : threshold ≤ N) (hl : 1/6 ≤ l) (hm : l ≤ t) (ht : t ≤ 0.41175) :
    gap N l t = fixed N + (space N l t).card - loss N l t -
      rate*(primitive t - primitive l)*H N - saved N l t := by
  have h := congrArg (Nat.cast (R:=ℝ)) (exact_count hn hl hm ht)
  rw [card_sdiff_of_subset (show core N l t ⊆ actual N from filter_subset _ _),
    card_sdiff_of_subset (space_sub N l t),Nat.cast_add,Nat.cast_add,
    Nat.cast_sub (card_le_card (show core N l t ⊆ actual N from filter_subset _ _)),
    Nat.cast_sub (card_le_card (space_sub N l t))] at h
  unfold gap fixed loss allowance credit available
  linarith only [h]

theorem empty_le (hn : threshold ≤ N) (ha : 1/6 ≤ l) (hb : l ≤ 0.41175) :
    gap N l l ≤ fixed N := by
  have hr : rows N l l = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun r hr ↦
      (mem_filter.mp hr).2.1.not_ge (mem_filter.mp hr).2.2
  have hs : space N l l = ∅ := by simp [space,cells,A97N02.box,A88N05.region,hr]
  rw [identity hn ha le_rfl hb,hs,card_empty,Nat.cast_zero]
  linarith only [saved_nn N l l,Nat.cast_nonneg (α:=ℝ) (loss N l l)]

theorem barrier (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l)
    (hm : l ≤ t) (ht : t ≤ 0.41175) :
    fixed N + rounding N < gap N l t + 3.841e-19 * H N := by
  have ht' : t ≤ 0.5 := ht.trans (by norm_num)
  have h := (Article169.Wide94.tangent hl hm ht').2.trans
    (mul_le_mul_of_nonneg_right (Article169.Wide94.decreasing le_rfl hl
      (hm.trans ht')) (sub_nonneg.mpr hm))
  norm_num [kernel] at h
  have hv := mul_lt_mul_of_pos_left (scale hn hl hm ht
    (w:=primitive t - primitive l - 1/10^28) (by linarith only) (by linarith only [h,ht,hl]))
    (by norm_num [rate] : 0 < rate)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show clean N l t ⊆ tracked N l t from filter_subset _ _))
  rw [Nat.cast_add] at hc
  rw [identity hn hl hm ht]
  have hs := signed_space hn he l t
  unfold rate at hs hv ⊢
  unfold loss
  linarith only [hv,hc,hs,lost hn he l t,A92N20.four_small hn,P13.hpos (above hn)]

theorem near_empty (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l)
    (hm : l ≤ t) (ht : t ≤ 0.41175) :
    gap N (1/6) (1/6) < gap N l t + 3.841e-19 * H N := by
  have hr : 0 ≤ rounding N := B95N02.refund_nn hn
  linarith only [empty_le hn (l:=1/6) le_rfl (by norm_num),barrier hn he hl hm ht,hr]

#print axioms identity
#print axioms near_empty
#print axioms barrier

variable {m : ℝ}
lemma split_space (hn : threshold ≤ N) (ha : l ≤ m) (hb : m ≤ t) :
    space N l t = space N l m ∪ space N m t ∧ Disjoint (space N l m) (space N m t) := by
  have hr : rows N l t = rows N l m ∪ rows N m t := by
    ext r
    simp only [rows,mem_filter,mem_union]
    constructor
    · rintro ⟨h,a,b⟩
      rcases le_or_gt (A76N09.z N r) m with h'|h'
      · exact .inl ⟨h,a,h'⟩
      · exact .inr ⟨h,h',b⟩
    rintro (⟨h,a,b⟩|⟨h,a,b⟩)
    · exact ⟨h,a,b.trans hb⟩
    exact ⟨h,ha.trans_lt a,b⟩
  constructor
  · unfold space
    rw [← image_union]
    apply congrArg (image (C86N05.rem N))
    ext x
    simp only [cells,A97N02.box,A88N05.region,hr,mem_filter,mem_union,mem_product]
    tauto
  refine disjoint_left.mpr fun y h1 h2 ↦ ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
  obtain ⟨z,hz,he⟩ := mem_image.mp h2
  have heq := Composite94.residue_injective hn (box_sub N m t (mem_filter.mp hz).1)
    (box_sub N l m (mem_filter.mp hx).1) he
  subst z
  have hL : x.1 ∈ rows N l m := (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have hR : x.1 ∈ rows N m t := (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  exact (mem_filter.mp hR).2.1.not_ge (mem_filter.mp hL).2.2

theorem adjacent (hn : threshold ≤ N) (hl : 1/6 ≤ l) (ha : l ≤ m)
    (hb : m ≤ t) (ht : t ≤ 0.41175) :
    gap N l m + saved N l m + (gap N m t + saved N m t) =
      fixed N + (gap N l t + saved N l t) := by
  obtain ⟨hs,hd⟩ := split_space hn ha hb
  have h1 : (tracked N l t \ clean N l t) =
      (tracked N l m \ clean N l m) ∪ (tracked N m t \ clean N m t) := by
    ext z
    simp only [clean,tracked,mem_filter,mem_sdiff,mem_union,hs]
    tauto
  have h2 : Disjoint (tracked N l m \ clean N l m) (tracked N m t \ clean N m t) :=
    disjoint_left.mpr fun _ h k ↦ disjoint_left.mp hd
      (mem_filter.mp (mem_sdiff.mp h).1).2 (mem_filter.mp (mem_sdiff.mp k).1).2
  rw [identity hn hl ha (hb.trans ht),identity hn (hl.trans ha) hb ht,
    identity hn hl (ha.trans hb) ht,hs,card_union_of_disjoint hd]
  unfold loss
  rw [h1,card_union_of_disjoint h2,Nat.cast_add,Nat.cast_add]
  ring

#print axioms adjacent
end Article169.A98N08
