import B95N07
import Refined95
import A95N02

/-! Swap the two prime pairs in the actual four-prime population.
Only those pairs present in both directions can be divided by two. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A96N07
open Finset Real
open B95N17 (actual Quad left Four quads)
open A95N02 (far other)
open B90N03 (negative falsePlus)
open A90N09 (edge)
open A90N09.Coupled (pairWave)
open Square94 (part)
variable {N m : ℕ} {x : Quad}

theorem four (hx : x ∈ actual N) : Four N x.1.1 x.1.2 x.2.1 x.2.2 :=
  (mem_filter.mp (mem_filter.mp hx).1).2

theorem data (hx : x ∈ actual N) : left x ∈ B95N17.good N :=
  B95N17.of_four (four hx) (mem_filter.mp hx).2

theorem reflect (hx : x ∈ actual N) : left x.swap = N-left x := by
  have h : left x + left x.swap = N := (four hx).2.2.2.2.2.2.2.1
  omega

theorem distinct (hx : x ∈ actual N) : x.1.1 ≠ x.2.1 := by
  have h := (four hx).2.2.2.2.2.2.1
  simp at h
  tauto

theorem swap_iff (hn : threshold ≤ N) (hx : x ∈ actual N) :
    x.swap ∈ actual N ↔ N-left x ∈ part N 2 := by
  constructor
  · intro hs
    rw [← reflect hx]
    exact (mem_filter.mp (data hs)).1
  intro h
  have hg : N-left x ∈ B95N17.good N :=
    mem_filter.mpr ⟨h,(B95N17.coprime_both hn (data hx)).2⟩
  rw [← B95N17.image hn] at hg
  obtain ⟨y,hy,he⟩ := mem_image.mp hg
  obtain ⟨pa,pb,pr,pq,hab,hrq,_,hs,_⟩ := four hx
  obtain ⟨pc,pd,ps,pt,hcd,hst,_,ht,_⟩ := four hy
  rw [← reflect hx] at he
  change y.1.1*y.1.2 = x.2.1*x.2.2 at he
  have he' : y.2.1*y.2.2 = x.1.1*x.1.2 := by omega
  obtain ⟨h1,h2⟩ := (A92N01.same_product pc pd pr pq he).resolve_right
    (by rintro ⟨e,f⟩; omega)
  obtain ⟨h3,h4⟩ := (A92N01.same_product ps pt pa pb he').resolve_right
    (by rintro ⟨e,f⟩; omega)
  have eq : y = x.swap := Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  rwa [← eq]

/-- Choose the representative with smaller first prime, not smaller product. -/
def front (S : Finset Quad) := S.filter fun x => x.swap ∈ S ∧ x.1.1 < x.2.1
def single (S : Finset Quad) := S.filter fun x => x.swap ∉ S

theorem orbits {S : Finset Quad} (hs : S ⊆ actual N) :
    S.card = 2 * (front S).card + (single S).card := by
  let back := S.filter fun x => x.swap ∈ S ∧ x.2.1 < x.1.1
  have eq : (front S).card = back.card := by
    apply card_bij (fun x _ => x.swap)
    · intro x hx
      obtain ⟨hx,h,hl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h,hx,hl⟩
    · exact fun _ _ _ _ h => congrArg Prod.swap h
    intro x hx
    obtain ⟨hx,h,hl⟩ := mem_filter.mp hx
    exact ⟨x.swap,mem_filter.mpr ⟨h,hx,hl⟩,rfl⟩
  have hu : (S.filter fun x => x.swap ∈ S) = front S ∪ back := by
    ext x
    simp only [front,back,mem_filter,mem_union]
    constructor
    · rintro ⟨hx,h⟩
      exact (lt_or_gt_of_ne (distinct (hs hx))).imp (fun k => ⟨hx,h,k⟩) (fun k => ⟨hx,h,k⟩)
    tauto
  have hd : Disjoint (front S) back := disjoint_left.mpr fun x h k =>
    (mem_filter.mp h).2.2.asymm (mem_filter.mp k).2.2
  have hc := card_filter_add_card_filter_not (s:=S) fun x => x.swap ∈ S
  rw [hu,card_union_of_disjoint hd,← eq] at hc
  unfold single
  omega

theorem card_left {S : Finset Quad} (hs : S ⊆ actual N) :
    (S.image left).card = S.card :=
  card_image_of_injOn ((B95N17.unique N).mono (hs.trans (filter_subset _ _)))

theorem outside (hn : threshold ≤ N) (hx : x ∈ actual N) (hf : left x ∈ far N) :
    x.swap ∉ actual N := by
  intro hk
  have ho := (mem_filter.mp hk).2
  obtain ⟨y,hy,he⟩ := mem_image.mp ho
  obtain ⟨r,q,hr,hq,_,hu,hp,hb⟩ := Distinct94.ordered hn hy
  rw [reflect hx] at he
  unfold C86N05.rem at he
  have hl := (A95N07.complement hn (mem_filter.mp (data hx)).1).1
  have hprod : left x = r*q := by omega
  have hm : r ∈ (left x).primeFactorsList := by
    rw [hprod]
    exact (Nat.mem_primeFactorsList (Nat.mul_ne_zero hr.ne_zero hq.ne_zero)).mpr
      ⟨hr,dvd_mul_right _ _⟩
  exact hb.not_gt ((mem_filter.mp hf).2 r hm)

#print axioms swap_iff
#print axioms orbits
#print axioms outside

/-- The unpaired products outside the angle have two negative test rows.
Shared-prime products cannot occur in actual. -/
def collisions (N : ℕ) := far N \ B95N17.good N
def rim (N : ℕ) := ((single (actual N)).image left) \ far N

theorem partition (hn : threshold ≤ N) :
    (actual N).card + (collisions N).card =
      2 * (front (actual N)).card + (far N).card + (rim N).card := by
  let T := (single (actual N)).image left
  have he : far N \ T = collisions N := by
    ext m
    rw [collisions,mem_sdiff,mem_sdiff,← B95N17.image hn]
    constructor
    · rintro ⟨hf,h⟩
      refine ⟨hf,fun k => h ?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp k
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,outside hn hx hf⟩,rfl⟩
    · rintro ⟨hf,h⟩
      exact ⟨hf,fun k => h (image_subset_image (filter_subset _ _) k)⟩
  have h1 : (rim N).card + (T ∩ far N).card = T.card := card_sdiff_add_card_inter _ _
  have h2 := card_sdiff_add_card_inter (far N) T
  rw [he,inter_comm] at h2
  have ht : T.card = (single (actual N)).card :=
    card_left (show single (actual N) ⊆ actual N from filter_subset _ _)
  have := orbits (Subset.refl (actual N))
  omega

theorem large_far (hn : threshold ≤ N) : A95N07.large N ⊆ far N := by
  intro m hm
  obtain ⟨r,q,hr,hq,_,he,_⟩ := A95N07.factor_pair hn hm
  refine mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1,?_⟩
  intro p hp
  rw [← he] at hp
  obtain ⟨_,pr,lr⟩ := mem_filter.mp hr
  obtain ⟨_,pq,lq⟩ := mem_filter.mp hq
  have hv := (Nat.perm_primeFactorsList_mul pr.ne_zero pq.ne_zero).mem_iff.mp hp
  simp [Nat.primeFactorsList_prime pr,Nat.primeFactorsList_prime pq] at hv
  rcases hv with rfl|rfl
  · exact lr
  exact lq

theorem rim_sub (hn : threshold ≤ N) :
    rim N ⊆ A95N07.escape N ∪ (A95N07.bad N \ A95N07.large N) := by
  intro m hm
  obtain ⟨hs,hf⟩ := mem_sdiff.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨hx,hk⟩ := mem_filter.mp hx
  by_cases hb : left x ∈ A95N07.bad N
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,fun h => hf (large_far hn h)⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (data hx)).1,hb⟩,
    fun h => hk ((swap_iff hn hx).mpr (mem_filter.mp h).2)⟩)

theorem rim_cost (hn : threshold ≤ N) (he : Even N) :
    ((rim N).card:ℝ) + (B95N07.unused N).card < 0.0000000000005377845 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (rim_sub hn)).trans (card_union_le _ _))
  have hb := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show A95N07.large N ⊆ A95N07.bad N from filter_subset _ _))
  have hu : ((A95N07.boundary N).card:ℝ) + (B95N07.unused N).card ≤ (B95N07.live N).card :=
    by exact_mod_cast B95N07.cover hn
  rw [Nat.cast_add] at h hb
  linarith only [h,hb,hu,A95N07.tiny_loss hn,A95N07.escape_bound hn,
    B95N07.live_cost hn he,P13.hpos (above hn)]

theorem minus_eq (hn : threshold ≤ N) :
    negative N = 2 * ((far N).card:ℝ) + (other N).card := by
  have e := card_sdiff_add_card_eq_card
    (show A95N02.switched N ⊆ B90N03.minusRows N from filter_subset _ _)
  rw [A95N02.switch_exact hn] at e
  rw [B90N03.negative_count,← e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_comm]
  rfl

def saving (N : ℕ) : ℝ :=
  (collisions N).card + ((other N).card:ℝ)/2 + (B95N07.unused N).card

theorem signed_exact (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - negative N/2 + (collisions N).card + ((other N).card:ℝ)/2 =
      2 * ((front (actual N)).card:ℝ) + (rim N).card := by
  have h := congrArg (Nat.cast (R:=ℝ)) (partition hn)
  push_cast at h
  linarith only [h,minus_eq hn]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - negative N/2 + saving N <
      2 * ((front (actual N)).card:ℝ) + 0.0000000000005377845 * H N := by
  unfold saving
  linarith only [signed_exact hn,rim_cost hn he]

/-- Keep the entire positive nonprime excess and the unused upper payment. -/
theorem positive_upper (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + saving N +
      (B90N09.primeMass N + falsePlus N + B90N03.unused N)/2 <
    2 * ((front (actual N)).card:ℝ) + 2.853422408685907082196521 * H N := by
  have hm : B90N09.mass N = negative N + falsePlus N + B90N09.primeMass N :=
    B90N03.rough_eq N
  linarith only [hm,upper hn he,A93N08.mass_bound hn he,P13.hpos (above hn)]

#print axioms partition
#print axioms signed_exact
#print axioms upper
#print axioms positive_upper

open Refined95 (exceptions cut)
open B95N14 (high)

/-- Pull back the exact refined exception set, keeping both prime pairs. -/
def fine (N : ℕ) := (actual N).filter fun x =>
  ¬ high N cut (N-left x) ∧ Sector.tiny N < ((N-left x:ℕ):ℝ)
def oriented (N : ℕ) := (fine N).filter fun x => x.2.1 < x.1.1
def once (N : ℕ) := (oriented N).filter fun x => x.swap ∉ fine N
def lost (N : ℕ) := (single (fine N)).filter fun x => x.1.1 < x.2.1

theorem pair_good (hx : x ∈ actual N) : left x ∈ Pair95.good N ∧ ¬ (left x).Prime := by
  obtain ⟨hs,hk⟩ := mem_filter.mp (mem_filter.mp (data hx)).1
  obtain ⟨hc,hf⟩ := mem_filter.mp hs
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hf⟩,Or.inr hk⟩,hp⟩

theorem fine_image (hn : threshold ≤ N) : (fine N).image left = exceptions N := by
  ext m
  constructor
  · intro hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hh,hl⟩ := mem_filter.mp hx
    obtain ⟨hg,hp⟩ := pair_good hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,?_⟩,hp⟩
    intro h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact hh (mem_filter.mp h).2
      exact hl.not_ge (mem_filter.mp h).2
    have he := (mem_filter.mp (data hx)).2.gcd_eq_one
    exact (mem_filter.mp h).2.ne he.symm
  intro hm
  obtain ⟨a,b,r,q,hf,he,_,_⟩ := Refined95.forced hn hm
  obtain ⟨hg,hnc⟩ := mem_sdiff.mp (mem_filter.mp hm).1
  have ha := (mem_filter.mp (mem_filter.mp hg).1).1
  have ho := (mem_filter.mp ha).1
  refine mem_image.mpr ⟨((a,b),(r,q)),mem_filter.mpr ⟨mem_filter.mpr
    ⟨B95N17.mem_quads hf,show a*b ∈ Distinct94.outputs N by rwa [← he]⟩,?_⟩,he.symm⟩
  simp only [left,← he]
  exact ⟨fun h => hnc (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,h⟩))),
    lt_of_not_ge fun h => hnc (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg,h⟩)))⟩

theorem fine_card (hn : threshold ≤ N) : (fine N).card = (exceptions N).card := by
  rw [← fine_image hn,card_left (show fine N ⊆ actual N from filter_subset _ _)]

theorem half_exact (hn : threshold ≤ N) :
    (exceptions N).card + (once N).card = 2 * (oriented N).card + (lost N).card := by
  have hf : fine N ⊆ actual N := filter_subset _ _
  have hs : (single (fine N)).card = (lost N).card + (once N).card := by
    have h := card_filter_add_card_filter_not (s:=single (fine N)) (fun x => x.1.1 < x.2.1)
    have e : (single (fine N)).filter (fun x => ¬x.1.1 < x.2.1) = once N := by
      ext x
      simp only [single,once,oriented,mem_filter]
      constructor
      · rintro ⟨⟨hx,hk⟩,hl⟩
        exact ⟨⟨hx,lt_of_le_of_ne (not_lt.mp hl) (distinct (hf hx)).symm⟩,hk⟩
      rintro ⟨⟨hx,hl⟩,hk⟩
      exact ⟨⟨hx,hk⟩,hl.asymm⟩
    rw [e] at h
    exact h.symm
  have hc : (oriented N).card = (front (fine N)).card + (once N).card := by
    have h := card_filter_add_card_filter_not (s:=oriented N) (fun x => x.swap ∈ fine N)
    have e : ((oriented N).filter fun x => x.swap ∈ fine N).card =
        (front (fine N)).card := by
      apply card_bij (fun x _ => x.swap)
      · intro x hx
        obtain ⟨hx,h⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
      · exact fun _ _ _ _ h => congrArg Prod.swap h
      intro x hx
      obtain ⟨hx,h,hl⟩ := mem_filter.mp hx
      exact ⟨x.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨h,hl⟩,hx⟩,rfl⟩
    rw [e] at h
    exact h.symm
  have := orbits hf
  rw [← fine_card hn]
  omega

theorem right_le (hx : x ∈ fine N) : (x.2.1:ℝ) ≤ (N:ℝ)^cut := by
  obtain ⟨hx,hh,_⟩ := mem_filter.mp hx
  obtain ⟨_,_,pr,pq,_,hl,_⟩ := four hx
  by_contra! h
  apply hh
  intro p hp hd
  rw [← reflect hx] at hd
  change p ∣ x.2.1*x.2.2 at hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · rwa [(Nat.prime_dvd_prime_iff_eq hp pr).mp hd]
  rw [(Nat.prime_dvd_prime_iff_eq hp pq).mp hd]
  exact h.trans (Nat.cast_lt.mpr hl)

/-- For a < r in the refined window, a large left product with a > N^(1/6)
lies in the wide box and the reflection remains inside the same window. -/
theorem return_fine (hn : threshold ≤ N) (hx : x ∈ fine N) (hlt : x.1.1 < x.2.1)
    (hm : Sector.tiny N < (left x:ℝ)) (ha : (N:ℝ)^(1/6:ℝ) < x.1.1) :
    x.swap ∈ fine N := by
  have hc := (Nat.cast_lt.mpr hlt).trans_le (right_le hx)
  have ht := (mem_filter.mp hx).1
  have hp := (mem_filter.mp (data ht)).1
  have hu := (A95N07.complement hn hp).1
  obtain ⟨pa,pb,_,_,hab,_⟩ := four ht
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hA : 0 < (x.1.1:ℝ) := Nat.cast_pos.mpr pa.pos
  have hB : 0 < (x.1.2:ℝ) := Nat.cast_pos.mpr pb.pos
  have ha' := log_lt_log hA hc
  rw [log_rpow h0] at ha'
  unfold cut at ha'
  have hpos : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  have hwide := (D89N06.tiny_log_fine hn).trans_lt (log_lt_log hpos hm)
  rw [left,Nat.cast_mul,log_mul hA.ne' hB.ne'] at hwide
  have hbal : (x.1.1:ℝ) ≤ (x.1.2:ℝ)^b170 := by
    rw [← log_le_log_iff hA (rpow_pos_of_pos hB _),log_rpow hB]
    unfold b170
    linarith only [ha',hwide,hL]
  have hg : left x ∈ A95N07.good N := mem_sdiff.mpr ⟨hp,fun h =>
    P01.disjoint b170 (left x) ⟨Or.inr ⟨_,_,pa,pb,hab.le,rfl,hbal⟩,(mem_filter.mp h).2⟩⟩
  have hb : (N:ℝ)^(0.58824:ℝ) < x.1.2 := by
    rw [← log_lt_log_iff (rpow_pos_of_pos h0 _) hB,log_rpow h0]
    linarith only [ha',hwide,hL]
  have hbN := (Nat.le_mul_of_pos_left x.1.2 pa.pos).trans hu.le
  have hsm : x.1.1 ∈ Annulus94.small N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hab.le.trans hbN)),pa,ha⟩,
    (div_le_iff₀ hL).mpr (by linarith only [ha',hL])⟩
  have hta : x.1.2 ∈ Annulus94.tall N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hbN),pb,hb⟩
  have hs := (swap_iff hn ht).mpr ((A95N07.reverse_iff hn hg).mpr
    ⟨x.1,mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hsm,hta⟩,hu.le⟩),rfl⟩)
  apply mem_filter.mpr
  rw [reflect ht,Nat.sub_sub_self hu.le]
  exact ⟨hs,fun h => hc.asymm (h _ pa (dvd_mul_right _ _)),hm⟩

#print axioms half_exact
#print axioms return_fine

open Transfer95 (test sumRow)
open A88N05 (region)
open C86N05 (strip)

def bottom (N : ℕ) := strip N Transfer95.a (1/6)
def rows (N : ℕ) := (region (bottom N) (Transfer95.P N) N).filter fun y => test N y = 1
def largeLost (N : ℕ) := (lost N).filter fun x => Sector.tiny N < (left x:ℝ)
def spareRows (N : ℕ) := rows N \ (largeLost N).image Prod.fst

theorem lost_rows (hn : threshold ≤ N) : (largeLost N).image Prod.fst ⊆ rows N := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  have hb := le_of_not_gt (fun h => hs (return_fine hn hx hl hm h))
  have ht := (mem_filter.mp hx).1
  obtain ⟨pa,pb,_,_,hab,_,_,_,ha,_⟩ := four ht
  obtain ⟨hu,_,_,_,hp⟩ := A95N07.complement hn (mem_filter.mp (data ht)).1
  have hbN := (Nat.le_mul_of_pos_left x.1.2 pa.pos).trans_lt hu
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hA : 0 < (x.1.1:ℝ) := Nat.cast_pos.mpr pa.pos
  have hl' := log_le_log (rpow_pos_of_pos h0 _) ha
  have hh := log_le_log hA hb
  rw [log_rpow h0] at hl' hh
  have habot : x.1.1 ∈ bottom N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (hab.trans hbN),pa⟩,(le_div_iff₀ hL).mpr hl',(div_le_iff₀ hL).mpr hh⟩
  have hbp : x.1.2 ∈ Transfer95.P N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hbN.le),pb,
      hl'.trans (log_le_log hA (Nat.cast_le.mpr hab.le))⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨habot,hbp⟩,hu.le⟩,?_⟩
  exact ite_eq_left hp

theorem lost_count (hn : threshold ≤ N) :
    (lost N).card + (spareRows N).card ≤ (rows N).card + ⌊Sector.tiny N⌋₊ := by
  have hs : largeLost N ⊆ lost N := filter_subset _ _
  have ht : lost N ⊆ actual N := fun _ h =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hf : Set.InjOn Prod.fst (largeLost N : Set Quad) := by
    intro x hx y hy he
    exact B95N17.unique N (mem_filter.mp (ht (hs hx))).1 (mem_filter.mp (ht (hs hy))).1
      (congrArg (fun z : ℕ × ℕ => z.1*z.2) he)
  have he : (spareRows N).card + (largeLost N).card = (rows N).card := by
    have h := card_sdiff_add_card_eq_card (lost_rows hn)
    rw [card_image_of_injOn hf] at h
    exact h
  have hm : ((lost N \ largeLost N).image left) ⊆ Icc 1 ⌊Sector.tiny N⌋₊ := by
    intro m h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hk⟩ := mem_sdiff.mp hx
    have hv := (Switch95.data (k:=1) hn (mem_filter.mp (data (ht hx))).1).1
    exact mem_Icc.mpr ⟨hv.le,Nat.le_floor (le_of_not_gt fun k => hk (mem_filter.mpr ⟨hx,k⟩))⟩
  have hc := card_le_card hm
  rw [card_left (sdiff_subset.trans ht),Nat.card_Icc,Nat.add_sub_cancel] at hc
  have := card_sdiff_add_card_eq_card hs
  omega

theorem rows_bound (hn : threshold ≤ N) (he : Even N) :
    ((rows N).card:ℝ) < 3.84000000000000002e-19 * H N := by
  have hc : ((rows N).card:ℝ) ≤ ∑ p ∈ bottom N, sumRow N p := by
    rw [Transfer95.total]
    unfold rows
    rw [← sum_boole]
    refine sum_le_sum fun x _ => ?_
    split
    · next h => exact h.ge
    exact Transfer95.nn N x
  have hlo := B95N07.strip_cost hn he (a:=Transfer95.a) (b:=1/6) le_rfl
    (by norm_num [Transfer95.a]) (by norm_num)
  refine lt_of_le_of_lt hc ?_
  unfold bottom Transfer95.a
  unfold Transfer95.a Transfer95.E at hlo
  linarith only [hlo,P13.hpos (above hn)]

theorem lost_bound (hn : threshold ≤ N) (he : Even N) :
    ((lost N).card:ℝ) + (spareRows N).card < 3.84000000000000003e-19 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (lost_count hn)
  rw [Nat.cast_add,Nat.cast_add] at h
  have ht : 0 ≤ Sector.tiny N := by
    have := log_natCast_nonneg N
    unfold Sector.tiny
    positivity
  linarith only [h,rows_bound hn he,Nat.floor_le ht,Sector.tiny_bound hn,P13.hpos (above hn)]

theorem half_upper (hn : threshold ≤ N) (he : Even N) :
    ((exceptions N).card:ℝ) + (once N).card + (spareRows N).card <
      2 * (oriented N).card + 3.84000000000000003e-19 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (half_exact hn)
  push_cast at h
  linarith only [h,lost_bound hn he]

#print axioms lost_rows
#print axioms lost_bound
#print axioms half_upper

/-- Remove prime outputs from the high slice, since the four-prime
population can never use any of them. -/
def upperPrimes (N : ℕ) := (Angle95.upper N cut).filter Nat.Prime

theorem actual_cover (hn : threshold ≤ N) :
    (actual N).card + (upperPrimes N).card ≤
      (exceptions N).card + (Angle95.upper N cut).card + (Refined95.short N).card := by
  have hs : (actual N).image left ⊆
      exceptions N ∪ (Angle95.upper N cut \ upperPrimes N) ∪ Refined95.short N := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hg,hp⟩ := pair_good hx
    by_cases hh : high N cut (N-left x)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨hg,hh⟩,fun h => hp (mem_filter.mp h).2⟩))
    rcases le_or_gt ((N-left x:ℕ):ℝ) (Sector.tiny N) with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hg,h⟩)
    rw [← fine_image hn]
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨x,mem_filter.mpr ⟨hx,hh,h⟩,rfl⟩))
  have h := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_left (Subset.refl (actual N))] at h
  have := card_sdiff_add_card_eq_card
    (show upperPrimes N ⊆ Angle95.upper N cut from filter_subset _ _)
  omega

theorem price : B95N14.priceAt cut ≤ 0.87148383886968175595820682 := by
  have h := Real.sum_range_sub_log_div_le (x:=Refined95.arg)
    (by norm_num [Refined95.arg,B95N14.top,cut]) 14
  unfold B95N14.priceAt
  rw [B95N14.log_ratio (by norm_num [cut]) (by norm_num [cut])]
  norm_num [cut,B95N14.top,B95N14.rate,Refined95.arg,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

def credits (N : ℕ) : ℝ :=
  (once N).card + (spareRows N).card + ((upperPrimes N).card:ℝ)

theorem actual_upper (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + credits N <
      2 * (oriented N).card + 0.87148383886968175634220683 * H N := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (actual_cover hn)
  push_cast at hc
  have hp := P13.hpos (above hn)
  unfold credits
  linarith only [hc,hp,half_upper hn he,Refined95.negligible hn,
    Angle95.bound (a:=cut) hn he (by norm_num [cut]) (by norm_num [cut,B95N14.top]),
    mul_le_mul_of_nonneg_right price hp.le]

def allowance (N : ℕ) : ℝ := 0.00016385695400248354383688 * H N +
  (Pair95.retained N + credits N) / 2

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 2 * (allowance N - (oriented N).card) < (D b170 N:ℝ) := by
  have h := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at h
  unfold allowance
  linarith only [h,actual_upper hn he,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (hu : ((oriented N).card:ℝ) ≤ allowance N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [hu,margin hn he]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((oriented N).card:ℝ) ≤ allowance N) : Statement312 :=
  fun N he hn => point hn he (h N he hn)

theorem allowance_floor (hn : threshold ≤ N) (he : Even N) :
    0.00016385695400248354383688 * H N ≤ allowance N := by
  have := Pair95.retained_nn hn he
  unfold allowance credits
  exact le_add_of_nonneg_right (by positivity)

#print axioms price
#print axioms actual_upper
#print axioms margin
#print axioms article
#print axioms allowance_floor

/-- The reduced exception needs only four ordinary primes and the
displayed size and ordering restrictions. No output or sieve predicates. -/
def Pure (N a b r q : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ r.Prime ∧ q.Prime ∧ r < a ∧ a < b ∧ r < q ∧
  [a,b,r,q].Nodup ∧ a*b+r*q = N ∧ (N:ℝ)^(1/6:ℝ) < r ∧
  (r:ℝ) ≤ (N:ℝ)^cut ∧ Sector.tiny N < ((r*q:ℕ):ℝ)

def pureQuads (N : ℕ) :=
  ((range N ×ˢ range N) ×ˢ (range N ×ˢ range N)).filter fun x =>
    Pure N x.1.1 x.1.2 x.2.1 x.2.2

theorem pure_iff (hn : threshold ≤ N) {a b r q : ℕ} :
    ((a,b),(r,q)) ∈ oriented N ↔ Pure N a b r q := by
  constructor
  · intro hx
    obtain ⟨hx,hlt⟩ := mem_filter.mp hx
    have hcut := right_le hx
    obtain ⟨ha,_,ht⟩ := mem_filter.mp hx
    rw [← reflect ha] at ht
    obtain ⟨pa,pb,pr,pq,hab,hrq,hd,he,_,hr,_⟩ := four ha
    exact ⟨pa,pb,pr,pq,hlt,hab,hrq,hd,he,hr,hcut,ht⟩
  rintro ⟨pa,pb,pr,pq,hra,hab,hrq,hd,he,hr,hc,ht⟩
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hR : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hQ : 0 < (q:ℝ) := Nat.cast_pos.mpr pq.pos
  have huv : r*q ≤ N := by omega
  have hqN := (Nat.le_mul_of_pos_left q pr.pos).trans huv
  have hl := log_le_log hR hc
  rw [log_rpow h0] at hl
  unfold cut at hl
  have hpos : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  have hwide := (D89N06.tiny_log_fine hn).trans_lt (log_lt_log hpos ht)
  rw [Nat.cast_mul,log_mul hR.ne' hQ.ne'] at hwide
  have hbal : (r:ℝ) ≤ (q:ℝ)^b170 := by
    rw [← log_le_log_iff hR (rpow_pos_of_pos hQ _),log_rpow hQ]
    unfold b170
    linarith only [hl,hwide,hL]
  have htall : (N:ℝ)^(0.58824:ℝ) < q := by
    rw [← log_lt_log_iff (rpow_pos_of_pos h0 _) hQ,log_rpow h0]
    linarith only [hl,hwide,hL]
  have hsm : r ∈ Annulus94.small N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hrq.le.trans hqN)),pr,hr⟩,
    (div_le_iff₀ hL).mpr (by linarith only [hl,hL])⟩
  have hta : q ∈ Annulus94.tall N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hqN),pq,htall⟩
  have hac : Square94.cut N ≤ (a:ℝ) :=
    (rpow_le_rpow_of_exponent_le hN.le (by norm_num :
      (0.16666666666666666666:ℝ) ≤ 1/6)).trans (hr.le.trans (Nat.cast_le.mpr hra.le))
  have hf : Four N a b r q := ⟨pa,pb,pr,pq,hab,hrq,hd,he,hac,hr,hbal⟩
  have e : C86N05.rem N (r,q) = a*b := by change N-r*q = a*b; omega
  have hs : A94N19.screened N (r,q) := by
    unfold A94N19.screened
    rw [e]
    refine ⟨pa.one_lt.trans_le (Nat.le_mul_of_pos_right _ pb.pos),
      Nat.not_prime_mul pa.ne_one pb.ne_one,?_⟩
    intro p hp hdv
    obtain ⟨hp,hlog,_⟩ := mem_filter.mp hp
    have pp := (mem_filter.mp hp).2
    have hlt : (p:ℝ) < Square94.cut N := by
      rw [Square94.cut,← log_lt_log_iff (Nat.cast_pos.mpr pp.pos)
        (rpow_pos_of_pos h0 _),log_rpow h0]
      exact (div_lt_iff₀ hL).mp hlog
    have hpa : a ≤ p := by
      rcases pp.dvd_mul.mp hdv with h|h
      · rw [(Nat.prime_dvd_prime_iff_eq pp pa).mp h]
      rw [(Nat.prime_dvd_prime_iff_eq pp pb).mp h]
      exact hab.le
    exact hlt.not_ge (hac.trans (Nat.cast_le.mpr hpa))
  have ho : a*b ∈ Distinct94.outputs N := mem_image.mpr ⟨(r,q),
    mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hsm,hta⟩,huv⟩,hs⟩)),e⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨B95N17.mem_quads hf,ho⟩,?_⟩,hra⟩
  change ¬ high N cut (N-a*b) ∧ Sector.tiny N < ((N-a*b:ℕ):ℝ)
  rw [show N-a*b = r*q by omega]
  exact ⟨fun h => hc.not_gt (h r pr (dvd_mul_right _ _)),ht⟩

theorem pure_eq (hn : threshold ≤ N) : pureQuads N = oriented N := by
  ext ⟨⟨a,b⟩,r,q⟩
  constructor
  · exact fun hx => (pure_iff hn).mpr (mem_filter.mp hx).2
  intro hx
  have ha := (mem_filter.mp (mem_filter.mp hx).1).1
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(pure_iff hn).mp hx⟩

theorem pure_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 2 * (allowance N - (pureQuads N).card) < (D b170 N:ℝ) := by
  rw [pure_eq hn]
  exact margin hn he

#print axioms pure_eq
#print axioms pure_margin

open C86N05 (rem)
open B90N09 (rank)
open B90N03 (minusRows)
open A95N02 (switched)

def twoRows (N : ℕ) := (minusRows N).filter fun y => (rem N y).primeFactorsList.length = 2
def unusedTwo (N : ℕ) := twoRows N \ switched N

theorem rank_count (N : ℕ) : rank N 2 = ((twoRows N).card:ℝ) := by
  have he : twoRows N = (B90N09.box N).filter fun y =>
      (rem N y).primeFactorsList.length = 2 ∧ test N y = 1 := by
    ext y
    constructor
    · intro h
      obtain ⟨h,hl⟩ := mem_filter.mp h
      obtain ⟨h,_,ht⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,hl,ht⟩
    intro h
    obtain ⟨h,hl,ht⟩ := mem_filter.mp h
    have hp : ¬ (rem N y).Prime := by
      intro hp
      rw [Nat.primeFactorsList_prime hp] at hl
      simp at hl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,fun k => hp (mem_filter.mp k).2⟩,
      by rw [B90N03.plus,hl]; decide,ht⟩,hl⟩
  rw [he,← sum_boole,rank]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : (rem N y).primeFactorsList.length = 2
  · simp only [h,ite_true,true_and]
    unfold B90N09.rough test B90N03.test GoldbachBelowTwo.Lower170.siftInd
    split <;> norm_num
  simp [h]

theorem rank_account (hn : threshold ≤ N) :
    rank N 2 = 2 * ((far N).card:ℝ) + (unusedTwo N).card ∧ rank N 2 ≤ negative N := by
  have hs : switched N ⊆ twoRows N := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,(A95N07.complement hn h).2.2.1⟩
  rw [rank_count,B90N03.negative_count]
  refine ⟨?_,Nat.cast_le.mpr (card_le_card (filter_subset _ _))⟩
  have e := card_sdiff_add_card_eq_card hs
  rw [A95N02.switch_exact hn] at e
  rw [← e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_comm]
  rfl

def rankSaving (N : ℕ) : ℝ :=
  (collisions N).card + ((unusedTwo N).card:ℝ)/2 + (B95N07.unused N).card

/-- Only the rank-two portion of the negative test can fund a one-sided
four-prime hit. Even its unused rank-two rows are retained. -/
theorem rank_upper (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - rank N 2/2 + rankSaving N <
      2 * ((front (actual N)).card:ℝ) + 0.0000000000005377845 * H N := by
  unfold rankSaving
  linarith only [upper hn he,show saving N =
    (collisions N).card + ((other N).card:ℝ)/2 + (B95N07.unused N).card from rfl,
    minus_eq hn,(rank_account hn).1]

def testExcess (N : ℕ) : ℝ := negative N - rank N 2 + falsePlus N + B90N03.unused N

theorem testExcess_nn (hn : threshold ≤ N) : 0 ≤ testExcess N :=
  add_nonneg (add_nonneg (sub_nonneg.mpr (rank_account hn).2)
    (B90N03.falsePlus_nn N)) (B90N03.unused_nn hn)

theorem four_difference (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - 2 * (front (actual N)).card + rankSaving N +
      (B90N09.primeMass N + testExcess N)/2 <
        2.853422408685907082196521 * H N := by
  have hm : B90N09.mass N = negative N + falsePlus N + B90N09.primeMass N :=
    B90N03.rough_eq N
  unfold testExcess
  linarith only [hm,rank_upper hn he,A93N08.mass_bound hn he,P13.hpos (above hn)]

theorem wave_upper (hn : threshold ≤ N) (he : Even N) :
    8 * (((actual N).card:ℝ) - 2 * (front (actual N)).card + rankSaving N) +
      pairWave N 4 + 4 * (negative N - rank N 2) <
    3 * B90N09.mass N + 0.000000000004302276 * H N := by
  have h : pairWave N 4 + 4 * negative N = 3 * B90N09.mass N :=
    B90N03.exact_negative hn
  linarith only [h,rank_upper hn he]

#print axioms rank_count
#print axioms rank_account
#print axioms rank_upper
#print axioms testExcess_nn
#print axioms four_difference
#print axioms wave_upper

theorem positive_rank (hn : threshold ≤ N) : falsePlus N = rank N 5 := by
  have h := B90N09.identity hn (k:=4) (by decide)
  rw [B90N09.clean,B90N09.spill_four hn,Nat.cast_ofNat] at h
  have hm : B90N09.mass N = negative N + falsePlus N + B90N09.primeMass N :=
    B90N03.rough_eq N
  have hs : pairWave N 4 = 3 * B90N09.primeMass N + 3 * falsePlus N - negative N :=
    B90N03.signed hn
  linarith only [h,hm,hs]

theorem pure_forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.00016385695400248354383688 * H N + (Pair95.retained N + credits N)/2 <
      ((pureQuads N).card:ℝ) := by
  have h := pure_margin hn he
  unfold allowance at h
  linarith only [h,hd]

#print axioms positive_rank
#print axioms pure_forced
end Article169.A96N07
