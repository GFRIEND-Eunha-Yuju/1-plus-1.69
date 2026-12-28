import Gap98

/-! Count the excluded *remainders*, including the half charge of a
fixed point of the swap on the unbalanced shell. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.A99N01
open Real Finset
open A95N19 (wideRepeat shellRepeat unbalanced exclusions)
open C86N05 (rem)
open A94N19 (tight)
open Composite94 (wide)
open Distinct94 (outputs accepted composites balanced)
open Square94 (repeated)
variable {N : ℕ} {x : ℕ × ℕ}
abbrev Rows := Finset (ℕ × ℕ)
def diagonal (S : Rows) := S.filter fun x ↦ x.1 = x.2
def failed (N : ℕ) := (outputs N \ accepted N).filter fun m ↦ ¬m.Prime

lemma two_orders {S : Rows} (hs : S ⊆ tight N) (hf : ∀ x ∈ S, Prod.swap x ∈ S) :
    S.card + (diagonal S).card = 2 * (S.image (rem N)).card := by
  let f (x : ℕ × ℕ) := (rem N x,decide (x.1 < x.2))
  let g (x : ℕ × ℕ) := (rem N x,true)
  have hu {x y : ℕ × ℕ} (hx : x ∈ S) (hy : y ∈ S) (he : rem N x = rem N y) :
      x = y ∨ x = y.swap :=
    A94N10.unique (mem_sdiff.mp (mem_filter.mp (hs hx)).1).1
      (mem_sdiff.mp (mem_filter.mp (hs hy)).1).1 he
  have hi : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro x hx y hy e
    have h : decide (x.1 < x.2) = decide (y.1 < y.2) := congrArg Prod.snd e
    have h' : x.1 < x.2 ↔ y.1 < y.2 := by simpa using h
    rcases hu hx hy (congrArg Prod.fst e) with h|h
    · exact h
    rw [h] at h' ⊢
    change y.2 < y.1 ↔ y.1 < y.2 at h'
    exact Prod.ext (show y.2=y.1 by omega) (show y.1=y.2 by omega)
  have eq {y : ℕ × ℕ} (hy : y ∈ diagonal S) : y.swap = y :=
    Prod.ext (mem_filter.mp hy).2.symm (mem_filter.mp hy).2
  have hg : Set.InjOn g (diagonal S : Set (ℕ × ℕ)) := by
    intro x hx y hy e
    exact (hu (mem_filter.mp hx).1 (mem_filter.mp hy).1 (congrArg Prod.fst e)).elim
      id (fun h ↦ h.trans (eq hy))
  have hd : Disjoint (S.image f) ((diagonal S).image g) := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp hw
    have h : x = y := (hu hx (mem_filter.mp hy).1 (congrArg Prod.fst e.symm)).elim
      id (fun h ↦ h.trans (eq hy))
    have he : decide (x.1 < x.2) = true := congrArg Prod.snd e.symm
    have := of_decide_eq_true he
    rw [h,(mem_filter.mp hy).2] at this
    exact lt_irrefl _ this
  have he : S.image f ∪ (diagonal S).image g =
      S.image (rem N) ×ˢ (univ : Finset Bool) := by
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,mem_univ _⟩
    rintro ⟨m,b⟩ h
    obtain ⟨x,hx,e⟩ := mem_image.mp (mem_product.mp h).1
    change rem N x = m at e
    subst m
    by_cases ht : decide (x.1 < x.2) = b
    · exact mem_union_left _ (mem_image.mpr ⟨x,hx,Prod.ext rfl ht⟩)
    by_cases heq : x.1 = x.2
    · have hb : true = b := by cases b <;> simp [heq] at ht ⊢
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,heq⟩,Prod.ext rfl hb⟩)
    refine mem_union_left _ (mem_image.mpr ⟨x.swap,hf x hx,Prod.ext (A94N10.rem_flip _ _) ?_⟩)
    change decide (x.2 < x.1) = b
    cases b <;> simp at ht ⊢ <;> omega
  have h := congrArg Finset.card he
  rw [card_union_of_disjoint hd,card_image_of_injOn hi,card_image_of_injOn hg,
    card_product,card_univ,Fintype.card_bool,Nat.mul_comm _ 2] at h
  exact h

lemma unbal_iff : x ∈ unbalanced N ↔ x ∈ tight N ∧ ¬ balanced (N-rem N x) := by
  rw [A95N19.unbalanced,mem_sdiff,Ceiling94.short,mem_filter]
  exact ⟨fun h ↦ ⟨h.1,fun hb ↦ h.2 ⟨h.1,hb⟩⟩,fun h ↦ ⟨h.1,fun hb ↦ h.2 hb.2⟩⟩

theorem unbalanced_image (hn : threshold ≤ N) :
    (unbalanced N).image (rem N) = failed N := by
  ext m
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨ht,hb⟩ := unbal_iff.mp hx
    have ho : rem N x ∈ outputs N := mem_image_of_mem _
      (mem_union_right _ (mem_union_left _ ht))
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ho,fun ha ↦ hb (mem_filter.mp ha).2⟩,
      (mem_filter.mp ht).2.2.1⟩
  intro h
  obtain ⟨h,hp⟩ := mem_filter.mp h
  obtain ⟨ho,ha⟩ := mem_sdiff.mp h
  have hb : ¬ balanced (N-m) := fun b ↦ ha (mem_filter.mpr ⟨ho,b⟩)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ho
  rcases mem_union.mp hx with hw|ht
  · have hh : x ∈ wide N := (mem_union.mp hw).resolve_right (fun h ↦ hp (mem_filter.mp h).2)
    exact (hb (A95N19.wide_balanced hn hh)).elim
  have hh : x ∈ tight N := (mem_union.mp ht).resolve_right
    (fun h ↦ hp (mem_filter.mp (mem_sdiff.mp h).1).2)
  exact mem_image.mpr ⟨x,unbal_iff.mpr ⟨hh,hb⟩,rfl⟩

theorem unbalanced_exact (hn : threshold ≤ N) :
    (unbalanced N).card + (diagonal (unbalanced N)).card = 2 * (failed N).card := by
  rw [← unbalanced_image hn]
  refine two_orders sdiff_subset (fun x hx ↦ unbal_iff.mpr ?_)
  obtain ⟨h,k⟩ := unbal_iff.mp hx
  rw [A94N10.rem_flip]
  exact ⟨Ceiling94.flip h,k⟩


lemma shell_iff : x ∈ shellRepeat N ↔
    x ∈ Ceiling94.short N ∧ ¬ Squarefree (rem N x) := by
  rw [A95N19.shellRepeat,mem_sdiff,A95N19.keptShell,mem_filter]
  exact ⟨fun h ↦ ⟨h.1,fun hb ↦ h.2 ⟨h.1,hb⟩⟩,fun h ↦ ⟨h.1,fun hb ↦ h.2 hb.2⟩⟩

lemma wide_iff : x ∈ wideRepeat N ↔ x ∈ wide N ∧ ¬ Squarefree (rem N x) := by
  rw [A95N19.wideRepeat,mem_sdiff,A95N19.keptWide,mem_filter]
  exact ⟨fun h ↦ ⟨h.1,fun hb ↦ h.2 ⟨h.1,hb⟩⟩,fun h ↦ ⟨h.1,fun hb ↦ h.2 hb.2⟩⟩

theorem shell_exact (N : ℕ) :
    (shellRepeat N).card = 2 * ((shellRepeat N).image (rem N)).card := by
  have h : diagonal (shellRepeat N) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    obtain ⟨ht,hb⟩ := mem_filter.mp (shell_iff.mp hx).1
    obtain ⟨hr,hq,hu⟩ := A94N10.data (mem_sdiff.mp (mem_filter.mp ht).1).1
    apply P01.disjoint b170 (N-rem N x)
    refine ⟨Or.inr hb,x.1,x.2,hr,hq,e.le,Nat.sub_sub_self hu,?_⟩
    rw [e]
    exact rpow_lt_self_of_one_lt (by exact_mod_cast hq.one_lt) (by norm_num [b170])
  have hs : shellRepeat N ⊆ tight N := sdiff_subset.trans (filter_subset _ _)
  have hf : ∀ x ∈ shellRepeat N, Prod.swap x ∈ shellRepeat N := by
    intro x hx
    obtain ⟨h,k⟩ := shell_iff.mp hx
    obtain ⟨hh,hb⟩ := mem_filter.mp h
    rw [shell_iff,Ceiling94.short,mem_filter,A94N10.rem_flip]
    exact ⟨⟨Ceiling94.flip hh,hb⟩,k⟩
  simpa only [h,card_empty,add_zero] using two_orders hs hf

theorem repeat_image (hn : threshold ≤ N) :
    repeated N = (wideRepeat N).image (rem N) ∪ (shellRepeat N).image (rem N) := by
  ext m
  constructor
  · intro h
    have hc : m ∈ composites N := mem_filter.mpr ⟨(mem_filter.mp h).1,Square94.composite h⟩
    have hs := (mem_filter.mp h).2
    rcases mem_union.mp (Ceiling94.cover N hc) with hw|ht
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact mem_union_left _ (mem_image.mpr ⟨x,wide_iff.mpr ⟨hx,hs⟩,rfl⟩)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_union_right _ (mem_image.mpr ⟨x,shell_iff.mpr ⟨hx,hs⟩,rfl⟩)
  intro h
  rcases mem_union.mp h with hw|ht
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hw,hs⟩ := wide_iff.mp hx
    have ho : rem N x ∈ outputs N := mem_image_of_mem _
      (mem_union_left _ (mem_union_left _ hw))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ho,A95N19.wide_balanced hn hw⟩,hs⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨ht,hs⟩ := shell_iff.mp hx
  obtain ⟨ht,hb⟩ := mem_filter.mp ht
  have ho : rem N x ∈ outputs N := mem_image_of_mem _
    (mem_union_right _ (mem_union_left _ ht))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ho,hb⟩,hs⟩

theorem repeat_exact (hn : threshold ≤ N) :
    ((wideRepeat N).card:ℝ) + (shellRepeat N).card / (2:ℝ) = (repeated N).card := by
  have hw : wideRepeat N ⊆ Distinct94.W N := sdiff_subset.trans subset_union_left
  have ht : shellRepeat N ⊆ Distinct94.T N :=
    (sdiff_subset.trans (filter_subset _ _)).trans subset_union_left
  have hd := Disjoint.mono (image_mono (f:=rem N) hw) (image_mono (f:=rem N) ht)
    (Distinct94.separate hn)
  have hi := (Composite94.residue_injective hn).mono (hw.trans (Distinct94.W_sub N))
  rw [repeat_image hn,card_union_of_disjoint hd,card_image_of_injOn hi,shell_exact,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem exact_charge (hn : threshold ≤ N) :
    exclusions N + (diagonal (unbalanced N)).card / (2:ℝ) =
      (repeated N).card + ((failed N).card:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (unbalanced_exact hn)
  push_cast at h
  unfold exclusions
  linarith only [repeat_exact hn,h]

theorem tiny (hn : threshold ≤ N) : exclusions N ≤ 2 * (H N / 10^150) := by
  have hs : failed N ⊆ outputs N \ accepted N := filter_subset _ _
  have ht := (Nat.cast_le.mpr (card_le_card hs)).trans (Distinct94.tail hn)
  linarith only [exact_charge hn,ht,Square94.tiny hn,
    Nat.cast_nonneg (α:=ℝ) (diagonal (unbalanced N)).card]


open Square94 (cut union_bound telescoping)
open A90N09 (edge)
lemma square_cap (hn : threshold ≤ N) : ((repeated N).card:ℝ) ≤ 4*(N:ℝ)/cut N := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have hp := zero_lt_one.trans hN
  have hc : 1 ≤ cut N := one_le_rpow hN.le (by norm_num)
  have hk : 1 ≤ ⌊cut N⌋₊ := Nat.floor_pos.mpr hc
  have hle : ⌊cut N⌋₊ ≤ N := Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le
    (zero_le_one.trans hc)).trans ((rpow_le_rpow_of_exponent_le hN.le
      (by norm_num : (0.16666666666666666666:ℝ) ≤ 1)).trans_eq (rpow_one _)))
  have hu : cut N ≤ 2 * (⌊cut N⌋₊:ℝ) := by
    linarith only [Nat.lt_floor_add_one (cut N),(show (1:ℝ) ≤ ⌊cut N⌋₊ by exact_mod_cast hk)]
  have h : 2*(N:ℝ)/(⌊cut N⌋₊:ℝ) ≤ 4*(N:ℝ)/cut N := by
    rw [div_le_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < ⌊cut N⌋₊) (zero_lt_one.trans_le hc)]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le]
  exact (union_bound hn).trans ((telescoping hk hle).trans h)
lemma shell_cap (hn : threshold ≤ N) : ((failed N).card:ℝ) ≤ A93N10.power N edge := by
  have h : ((outputs N) \ accepted N).card ≤ (Icc 1 ⌊A93N10.power N edge⌋₊).card := by
    apply card_le_card_of_injOn (fun m ↦ N-m)
    · intro m hm
      obtain ⟨hm,hu⟩ := mem_sdiff.mp hm
      obtain ⟨hl,h⟩ := Distinct94.short hn hm
      exact mem_Icc.mpr ⟨show 1 ≤ N-m by omega,Nat.le_floor
        (h.resolve_left fun t ↦ hu (mem_filter.mpr ⟨hm,t⟩))⟩
    intro m hm n hn' e
    have ha := (Distinct94.short hn (mem_sdiff.mp hm).1).1
    have hb := (Distinct94.short hn (mem_sdiff.mp hn').1).1
    change N-m = N-n at e
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  have hs : failed N ⊆ outputs N \ accepted N := filter_subset _ _
  exact (Nat.cast_le.mpr ((card_le_card hs).trans h)).trans (Nat.floor_le (by unfold A93N10.power; positivity))

def σ : ℝ := 2e-22

theorem power (hn : threshold ≤ N) : exclusions N * (N:ℝ)^σ ≤ 2 * (H N / 10^150) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  have ha : 4*(N:ℝ)/Square94.cut N * (N:ℝ)^σ ≤ Sector.tiny N := by
    unfold Square94.cut
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by norm_num) hp.ne',log_rpow hp,log_rpow hp]
    unfold σ
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4), Grid80.tall hn,D89N06.tiny_log_fine hn]
  have hb : A93N10.power N edge * (N:ℝ)^σ ≤ Sector.tiny N := by
    unfold A93N10.power
    rw [← rpow_add hp,← log_le_log_iff (by positivity) ht,log_rpow hp]
    exact (mul_le_mul_of_nonneg_right (by norm_num [edge,b170,σ]) (log_natCast_nonneg N)).trans
      (D89N06.tiny_log_fine hn)
  have he : exclusions N ≤ 4*(N:ℝ)/Square94.cut N + A93N10.power N edge := by
    linarith only [exact_charge hn,square_cap hn,shell_cap hn,Nat.cast_nonneg (α:=ℝ) (diagonal (unbalanced N)).card]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)^σ)).trans ?_
  rw [add_mul]
  linarith only [ha,hb,Sector.tiny_bound hn]

theorem below_delta (hn : threshold ≤ N) {δ : ℝ} (hd : 0 < δ)
    (hg : (2/δ)^(1/σ) < (N:ℝ)) : exclusions N < δ * H N := by
  have hs : 0 < σ := by norm_num [σ]
  have h := Real.rpow_lt_rpow (by positivity) hg hs
  rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ 2/δ),one_div,inv_mul_cancel₀ hs.ne',Real.rpow_one] at h
  have hk := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp h) (P13.hpos (above hn))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (N:ℝ)^σ)
  linarith only [power hn,hk,P13.hpos (above hn)]

theorem no_uniform {δ : ℝ} (hd : 0 < δ) :
    ¬ ∀ N : ℕ, Even N → threshold ≤ N → δ * H N ≤ exclusions N := by
  obtain ⟨n,h⟩ := exists_nat_gt ((2/δ)^(1/σ))
  let m := n + threshold
  have he : Even (m+m) := ⟨m,rfl⟩
  have hh : threshold ≤ m+m := by unfold m; omega
  exact fun hall ↦ (below_delta hh hd (h.trans_le (Nat.cast_le.mpr (by unfold m; omega : n ≤ m+m)))).not_ge (hall _ he hh)

#print axioms exact_charge
#print axioms tiny
#print axioms power
#print axioms below_delta
#print axioms no_uniform
end Article169.A99N01
