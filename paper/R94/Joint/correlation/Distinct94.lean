import Composite94
import A94N10

/-! Count distinct integers, retaining only complements with the required
two-prime imbalance. A nonprime remainder has two to six prime factors.
The upper bound on this part needed for the printed result is open. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Distinct94
open Finset Real Annulus94
open C86N05 (rem)
open A94N19 (tight)
open A93N11 (shell mid outer)
open A90N09 (edge)
open Composite94 (wide credit)
open Cover94 (primeBox primeShell)
variable {N : ℕ} {x : ℕ × ℕ}

def W (N : ℕ) := wide N ∪ primeBox N
def T (N : ℕ) := tight N ∪ primeShell N
def outputs (N : ℕ) := (W N ∪ T N).image (rem N)
def balanced (m : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r*q ∧ (r:ℝ) ≤ (q:ℝ)^b170
def accepted (N : ℕ) := (outputs N).filter fun m ↦ balanced (N-m)
def composites (N : ℕ) := (accepted N).filter fun m ↦ ¬ m.Prime

theorem W_sub (N : ℕ) : W N ⊆ Extent94.box N :=
  union_subset (filter_subset _ _) (filter_subset _ _)
theorem T_sub (N : ℕ) : T N ⊆ shell N := by
  refine union_subset (filter_subset _ _) ?_
  intro x hx
  obtain ⟨h,k⟩ := mem_sdiff.mp hx
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_sdiff.mpr ⟨a,fun e ↦ k (mem_filter.mpr ⟨e,b⟩)⟩

theorem separate (hn : threshold ≤ N) :
    Disjoint ((W N).image (rem N)) ((T N).image (rem N)) := by
  refine disjoint_left.mpr fun m hm hm' ↦ ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨y,hy,h⟩ := mem_image.mp hm'
  obtain ⟨hu,he⟩ := mem_filter.mp (W_sub N hx)
  obtain ⟨hr,hq⟩ := mem_product.mp hu
  have ht := (mem_sdiff.mp (T_sub N hy)).1
  obtain ⟨ha,hb,hv⟩ := A94N10.data ht
  obtain ⟨hs,hk⟩ := mem_product.mp (mem_filter.mp ht).1
  have hp := (Wide94.facts hn hr).1
  have hq' := (mem_filter.mp hq).2.1
  unfold rem at h
  rcases A92N01.same_product hp hq' ha hb (by omega) with e|e
  · exact disjoint_left.mp (Cover94.separate hn) hr (e.1.symm ▸ hs)
  · exact disjoint_left.mp (Cover94.separate hn) hr (e.1.symm ▸ hk)

theorem orientations (N : ℕ) : (T N).card ≤ 2 * ((T N).image (rem N)).card := by
  have h : (T N).card ≤ (((T N).image (rem N)) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun x ↦ (rem N x,decide (x.1 < x.2)))
    · exact fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    intro x hx y hy he
    have hd : decide (x.1 < x.2) = decide (y.1 < y.2) := congrArg Prod.snd he
    have ht : x.1 < x.2 ↔ y.1 < y.2 := by simpa using hd
    rcases A94N10.unique (mem_sdiff.mp (T_sub N hx)).1 (mem_sdiff.mp (T_sub N hy)).1
      (congrArg Prod.fst he) with e|e
    · exact e
    rw [e] at ht ⊢
    change y.2 < y.1 ↔ y.1 < y.2 at ht
    exact Prod.ext (show y.2 = y.1 by omega) (show y.1 = y.2 by omega)
  rwa [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h

theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    13.8935542255852777722999 * H N + 2 * Composite94.saved N + A94N19.gain N <
      2 * ((outputs N).card:ℝ) := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h,Composite94.wide_bound hn he,Composite94.narrow_bound hn he,P13.hpos (above hn)]

theorem ordered (hn : threshold ≤ N) (hx : x ∈ W N ∪ T N) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ r*q ≤ N ∧
      x.1*x.2 = r*q ∧ (r:ℝ) ≤ (N:ℝ)^edge := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨a,b⟩ := mem_filter.mp (W_sub N h)
    obtain ⟨hr,hq⟩ := mem_product.mp a
    refine ⟨x.1,x.2,(Wide94.facts hn hr).1,(mem_filter.mp hq).2.1,
      (Cover94.fits hn hr hq).1.le,b,rfl,(Cover94.small_le hn hr).trans ?_⟩
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    exact rpow_le_rpow_of_exponent_le hN (by norm_num [edge])
  obtain ⟨ho,hi⟩ := mem_sdiff.mp (T_sub N h)
  obtain ⟨hr,hq,hu⟩ := A94N10.data ho
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp ho).1
  have hne : ¬ ((N:ℝ)^edge < x.1 ∧ (N:ℝ)^edge < x.2) := by
    rintro ⟨ha,hb⟩
    exact hi (mem_filter.mpr ⟨mem_product.mpr
      ⟨A94N10.nested hn (mem_filter.mpr ⟨(mem_filter.mp a).1,hr,ha⟩),
       A94N10.nested hn (mem_filter.mpr ⟨(mem_filter.mp b).1,hq,hb⟩)⟩,hu⟩)
  rcases le_total x.1 x.2 with h|h
  · exact ⟨x.1,x.2,hr,hq,h,hu,rfl,le_of_not_gt fun t ↦ hne ⟨t,t.trans_le (Nat.cast_le.mpr h)⟩⟩
  exact ⟨x.2,x.1,hq,hr,h,(Nat.mul_comm _ _).trans_le hu,Nat.mul_comm _ _,
    le_of_not_gt fun t ↦ hne ⟨t.trans_le (Nat.cast_le.mpr h),t⟩⟩

theorem short (hn : threshold ≤ N) {m : ℕ} (hm : m ∈ outputs N) :
    m < N ∧ (balanced (N-m) ∨ ((N-m:ℕ):ℝ) ≤ A93N10.power N edge) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨r,q,hr,hq,hl,hu,e,ha⟩ := ordered hn hx
  unfold rem
  rw [e,Nat.sub_sub_self hu]
  refine ⟨Nat.sub_lt (Nat.zero_lt_of_lt (above hn)) (Nat.mul_pos hr.pos hq.pos),?_⟩
  rcases le_or_gt (r:ℝ) ((q:ℝ)^b170) with h|h
  · exact Or.inl ⟨r,q,hr,hq,hl,rfl,h⟩
  right
  rw [Nat.cast_mul]
  refine le_of_not_gt fun ht ↦ ?_
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  apply (not_lt.mpr ha)
  rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr hr.pos),log_rpow hN]
  exact A93N10.power_cut hn hr hq h ht

theorem tail (hn : threshold ≤ N) :
    (((outputs N) \ accepted N).card:ℝ) ≤ H N / 10^150 := by
  have h : ((outputs N) \ accepted N).card ≤ (Icc 1 ⌊A93N10.power N edge⌋₊).card := by
    apply card_le_card_of_injOn (fun m ↦ N-m)
    · intro m hm
      obtain ⟨hm,hu⟩ := mem_sdiff.mp hm
      obtain ⟨hl,h⟩ := short hn hm
      exact mem_Icc.mpr ⟨show 1 ≤ N-m by omega,Nat.le_floor
        (h.resolve_left fun t ↦ hu (mem_filter.mpr ⟨hm,t⟩))⟩
    intro m hm n hn' e
    have ha := (short hn (mem_sdiff.mp hm).1).1
    have hb := (short hn (mem_sdiff.mp hn').1).1
    change N-m = N-n at e
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  refine (Nat.cast_le.mpr h).trans ((Nat.floor_le (by unfold A93N10.power; positivity)).trans
    (le_trans ?_ (Sector.tiny_bound hn)))
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  unfold A93N10.power
  rw [← log_le_log_iff (by positivity) ht,log_rpow hN]
  exact (mul_le_mul_of_nonneg_right (by norm_num [edge,b170]) (log_natCast_nonneg N)).trans
    (D89N06.tiny_log_fine hn)

theorem many (hn : threshold ≤ N) (he : Even N) :
    6.9467771127926388861499 * H N + Composite94.saved N + A94N19.gain N / 2 <
      ((accepted N).card:ℝ) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  linarith only [h,aggregate hn he,tail hn,P13.hpos (above hn)]

theorem shape (hn : threshold ≤ N) {m : ℕ} (h : m ∈ accepted N) :
    m < N ∧ balanced (N-m) ∧
    (m.Prime ∨ (1 < m ∧ m.primeFactorsList.length ∈ Icc 2 6 ∧
      ∀ p ∈ m.primeFactorsList, (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (p:ℝ))) := by
  obtain ⟨hm,hb⟩ := mem_filter.mp h
  refine ⟨(short hn hm).1,hb,?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  by_cases hp : (rem N x).Prime
  · exact Or.inl hp
  have hr : x ∈ wide N ∪ tight N := by
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ ((mem_union.mp h).resolve_right fun h ↦ hp (mem_filter.mp h).2)
    exact mem_union_right _ ((mem_union.mp h).resolve_right fun h ↦
      hp (mem_filter.mp (mem_sdiff.mp h).1).2)
  obtain ⟨a,b⟩ := Composite94.factors hn hr
  exact Or.inr ⟨(mem_union.mp hr).elim (fun h ↦ (mem_filter.mp h).2.1)
    (fun h ↦ (mem_filter.mp h).2.1),b,a⟩

theorem outside (hn : threshold ≤ N) : Disjoint (outputs N) (A93N10.hits N) := by
  refine disjoint_left.mpr fun m hm hm' ↦ ?_
  obtain ⟨u,v,hu,_,e⟩ := A93N10.sorted (mem_inter.mp hm').1
  obtain ⟨hu,hv,hw,_⟩ := A93N10.facts hu
  obtain ⟨_,pu,bu⟩ := mem_filter.mp hu
  obtain ⟨_,pv,bv⟩ := mem_filter.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨r,q,hr,hq,_,ht,hprod,ha⟩ := ordered hn hx
  unfold rem at e
  rw [hprod] at e
  rcases A92N01.same_product hr hq pu pv (by omega) with h|h
  · rw [h.1] at ha
    exact (not_lt.mpr ha) bu
  rw [h.1] at ha
  exact (not_lt.mpr ha) bv

theorem split (hn : threshold ≤ N) :
    ((accepted N).card:ℝ) + (A93N10.hits N).card ≤
      (composites N).card + (D b170 N:ℝ) := by
  let P := (accepted N).filter Nat.Prime
  have hs : P ⊆ A93N10.fitsRows N := by
    intro m hm
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    obtain ⟨h,hb,_⟩ := shape hn hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h,hp⟩,Or.inr hb⟩
  have hd : Disjoint P (A93N10.hits N) :=
    Disjoint.mono ((filter_subset _ _).trans (filter_subset _ _)) (Subset.refl _) (outside hn)
  have hl := card_le_card (union_subset hs (show A93N10.hits N ⊆ A93N10.fitsRows N from inter_subset_right))
  rw [card_union_of_disjoint hd] at hl
  have ht : P.card + (composites N).card = (accepted N).card :=
    card_filter_add_card_filter_not Nat.Prime
  have hu : P.card + (A93N10.hits N).card ≤ D b170 N := hl
  exact_mod_cast (show (accepted N).card + (A93N10.hits N).card ≤
    (composites N).card + D b170 N by omega)

def limit (N : ℕ) := 6.9467736735346388861499 * H N + credit N / 2

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - (composites N).card) < (D b170 N:ℝ) := by
  unfold limit Composite94.credit
  linarith only [many hn he,split hn]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : ((composites N).card:ℝ) ≤ limit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [margin hn he,h]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((composites N).card:ℝ) ≤ limit N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ S : Finset ℕ, 6.9467771127926388861499 * GoldbachBelowTwo.H N < (S.card:ℝ) ∧
      ∀ m ∈ S, m < N ∧
        (∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-m = r*q ∧
          (r:ℝ) ≤ (q:ℝ)^GoldbachBelowTwo.b170) ∧
        (m.Prime ∨ (1 < m ∧ m.primeFactorsList.length ∈ Icc 2 6 ∧
          ∀ p ∈ m.primeFactorsList, (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (p:ℝ))) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  exact ⟨accepted N,by linarith only [many hn he,Composite94.saved_nn N,A94N19.gain_nn hn he],
    fun _ hm ↦ shape hn hm⟩

#print axioms many
#print axioms shape
#print axioms split
#print axioms margin
#print axioms explicit
#print axioms article
end Article169.Distinct94
