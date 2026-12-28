import Full96
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000
open scoped Classical
namespace Article169.A97N15
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open V04 (size)
open Union92 (hit crowded)
open A92N06.Extra (more)
open R74Quartic (wt)
open private Article169.A92N06.Extra.occupancy from A92N06
open private Article169.A93N17.moment from A93N17
variable {N p q : ℕ} {t : Finset ℕ}
local notation "z" => (0.079899:ℝ)
local notation "u₀" => (0.095235:ℝ)
local notation "u₁" => (0.110468:ℝ)
def left (N : ℕ) := V04.band N ordinary u₀
def right (N : ℕ) := V04.band N 0.105 u₁
def keys (N : ℕ) := ((left N).powersetCard 2 ×ˢ (right N).powersetCard 2).image
  (fun t ↦ t.1 ∪ t.2)

private theorem disj : Disjoint (left N) (right N) := by
  refine disjoint_left.mpr fun r hr hs ↦ ?_
  linarith only [(V04.mem_band.mp hr).2.2.2,(V04.mem_band.mp hs).2.2.1]

private theorem tax {S : Finset ℕ} {a b : ℝ}
    (ha : ∀ q ∈ S, a ≤ size N q) :
    b * S.card - (b-a) * (S.filter (fun q ↦ size N q < b)).card ≤
      ∑ q ∈ S, size N q := by
  rw [← sum_boole, mul_sum, mul_comm b, ← nsmul_eq_mul, ← sum_const,← sum_sub_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  split
  · linarith only [ha q hq]
  · rename_i h
    linarith only [le_of_not_gt h]

/-- A row with four initial and at least six further prime divisors must
supply at least fifteen distinct choices of two from each narrow band. -/
private theorem fifteen {i j : ℕ}
    (h4 : i ≤ 4) (h6 : j ≤ 6)
    (h : 4*u₀ - (u₀-ordinary)*(i:ℝ) + 6*u₁ - (u₁-0.105)*(j:ℝ) ≤ 1) :
    15 ≤ i.choose 2 * j.choose 2 := by
  interval_cases i <;> interval_cases j <;> first | decide | norm_num [ordinary] at h

private theorem inject {A B : Finset ℕ} (hs : Disjoint A B) :
    Set.InjOn (fun t : Finset ℕ × Finset ℕ ↦ t.1 ∪ t.2)
      ↑(A.powersetCard 2 ×ˢ B.powersetCard 2) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  change a ∪ b = c ∪ d at he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  have ha' := (mem_powersetCard.mp ha).1
  have hb' := (mem_powersetCard.mp hb).1
  have hc' := (mem_powersetCard.mp hc).1
  have hd' := (mem_powersetCard.mp hd).1
  have h1 := congrArg (fun s ↦ s ∩ A) he
  have h2 := congrArg (fun s ↦ s ∩ B) he
  simp only [show ∀ s t r : Finset ℕ, (s ∪ t) ∩ r = (s ∩ r) ∪ (t ∩ r) by
      intro s t r; ext; simp only [mem_inter,mem_union]; tauto,inter_eq_left.mpr ha',inter_eq_left.mpr hc',
    disjoint_iff_inter_eq_empty.mp (hs.symm.mono_left hb'),
    disjoint_iff_inter_eq_empty.mp (hs.symm.mono_left hd'),union_empty] at h1
  simp only [show ∀ s t r : Finset ℕ, (s ∪ t) ∩ r = (s ∩ r) ∪ (t ∩ r) by
      intro s t r; ext; simp only [mem_inter,mem_union]; tauto,inter_eq_left.mpr hb',inter_eq_left.mpr hd',
    disjoint_iff_inter_eq_empty.mp (hs.mono_left ha'),
    disjoint_iff_inter_eq_empty.mp (hs.mono_left hc'),empty_union] at h2
  exact Prod.ext h1 h2

private theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    15 * hit N p ≤ (((keys N).filter fun t ↦ modulus t ∣ N-p).card:ℝ) := by
  unfold hit
  split
  · rename_i hab
    let F := (N-p).primeFactors
    let A := start N p
    let B := F \ A
    let C := A.filter fun q ↦ size N q < u₀
    let E := B.filter fun q ↦ size N q < u₁
    have ht : p < N := by have := (mem_filter.mp hp).2.1; omega
    have hsub : A ⊆ F := fun _ h ↦ BM19.start_subset ht h
    have hcard : A.card + more N p ≤ F.card :=
      (Article169.A92N06.Extra.occupancy hn hp).trans (card_le_card (filter_subset _ _))
    have h6 : 6 ≤ B.card := by
      have h := card_sdiff_add_card_eq_card hsub
      unfold B
      omega
    have ha (q : ℕ) (hq : q ∈ A) : ordinary ≤ size N q := (mem_filter.mp hp).2.2 q (hsub hq)
    have hb (q : ℕ) (hq : q ∈ B) :=
      B90N05.outside hn hp (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2
    have hh : 15 ≤ C.card.choose 2 * E.card.choose 2 := by
      have h4 : A.card = 4 := hab.1
      have hsum : ∑ q ∈ F, size N q ≤ 1 := BG02.sum_size (above hn) (Nat.sub_le N p)
      have hB : B.card ≤ 6 := by
        by_contra! bad
        have h7 : 7 ≤ B.card := bad
        have h := add_le_add (show (B.card:ℝ)*0.105 ≤ ∑ q ∈ B, size N q by
          rw [← nsmul_eq_mul,← sum_const]; exact sum_le_sum hb)
          (show (A.card:ℝ)*ordinary ≤ ∑ q ∈ A, size N q by
            rw [← nsmul_eq_mul,← sum_const]; exact sum_le_sum ha)
        unfold B at h h7
        rw [sum_sdiff hsub,h4] at h
        unfold ordinary at h
        norm_num at h
        linarith only [h,hsum,show (7:ℝ) ≤ (F \ A).card by exact_mod_cast h7]
      apply fifteen ((card_filter_le _ _).trans h4.le) ((card_filter_le _ _).trans hB)
      have h := add_le_add (tax (b:=u₁) hb) (tax (b:=u₀) ha)
      unfold B at h
      rw [sum_sdiff hsub] at h
      have h4 : A.card = 4 := hab.1
      rw [h4] at h
      unfold B
      unfold B at h6
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h,show (6:ℝ) ≤ (F \ A).card by exact_mod_cast h6,
        show ∑ q ∈ F, size N q ≤ 1 from BG02.sum_size (above hn) (Nat.sub_le N p)]
    have atN {q : ℕ} (hq : q ∈ F) : q ∈ primes N ∧ ¬ q ∣ N := by
      obtain ⟨pr,hd,ne⟩ := Nat.mem_primeFactors.mp hq
      have pp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have hl := (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) hd).trans_lt
        (Nat.sub_lt (zero_lt_one.trans (above hn)) pp.pos)
      exact ⟨mem_filter.mpr ⟨mem_range.mpr hl,pr⟩,F11.not_dvd_of_hit (mem_filter.mp hp).1 pr hd⟩
    have hc : C ⊆ left N := by
      intro q hq
      obtain ⟨hq,hu⟩ := mem_filter.mp hq
      exact V04.mem_band.mpr ⟨(atN (hsub hq)).1,(atN (hsub hq)).2,ha q hq,hu⟩
    have he : E ⊆ right N := by
      intro q hq
      obtain ⟨hq,hu⟩ := mem_filter.mp hq
      have h := atN (mem_sdiff.mp hq).1
      exact V04.mem_band.mpr ⟨h.1,h.2,hb q hq,hu⟩
    have sub : ((C.powersetCard 2 ×ˢ E.powersetCard 2).image
        (fun t ↦ t.1 ∪ t.2)) ⊆ (keys N).filter (fun t ↦ modulus t ∣ N-p) := by
      intro t h
      obtain ⟨⟨c,e⟩,hh,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_product.mp hh
      obtain ⟨h3,h4⟩ := mem_powersetCard.mp h1
      obtain ⟨h5,h6⟩ := mem_powersetCard.mp h2
      have hs : c ∪ e ⊆ F := union_subset (h3.trans ((filter_subset _ _).trans hsub))
        (h5.trans ((filter_subset _ _).trans (sdiff_subset)))
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(c,e),mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨h3.trans hc,h4⟩,mem_powersetCard.mpr ⟨h5.trans he,h6⟩⟩,rfl⟩,?_⟩
      exact (Q10.forall_dvd_iff_prod_dvd (c ∪ e) _ (fun _ h ↦
        (Nat.mem_primeFactors.mp (hs h)).1)).mp (fun _ h ↦ (Nat.mem_primeFactors.mp (hs h)).2.1)
    have h := card_le_card sub
    rw [card_image_of_injOn (inject (disj.mono hc he)),card_product,card_powersetCard,
      card_powersetCard] at h
    rw [mul_one]
    exact_mod_cast hh.trans h
  · rw [mul_zero]
    exact Nat.cast_nonneg _

theorem cover (hn : threshold ≤ N) :
    15 * crowded N ≤ ∑ t ∈ keys N, V04.restricted N ordinary (fun _ ↦ 1) (modulus t) := by
  simp only [crowded,mul_sum,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s:=keys N)]
  refine sum_le_sum fun p hp ↦ ?_
  rw [sum_boole]
  exact row hn hp

#print axioms cover

open private Article169.A76N10.cut from A76N10
private theorem in_band (hn : threshold ≤ N) {i : ℕ} (hi : i < 16)
    {a b : ℝ} (ha : Range52.edge i = a) (hb : b ≤ Range52.edge (i+1))
    (hq : q ∈ V04.band N a b) : q ∈ J12a.band N i := by
  obtain ⟨hp,hd,hl,hu⟩ := V04.mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  rw [BD11.band_eq hn hi,ha]
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_ceil.mpr ((Article169.A76N10.cut hn pr).mpr (hu.trans_le hb))),pr⟩,?_⟩,hd⟩
  intro h
  exact hl.not_gt ((Article169.A76N10.cut hn pr).mp
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)))

private theorem late (hn : threshold ≤ N) (hq : q ∈ left N ∪ right N) :
    q ∈ G19.late N ∧ Tables.level N q < 16 := by
  rcases mem_union.mp hq with h|h
  · have hh := in_band hn (by decide : 0 < 16)
      (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])
      (by norm_num [Range52.edge,Tables.edges,List.getD]) (show q ∈ V04.band N ordinary u₀ from h)
    obtain ⟨hl,he⟩ := mem_filter.mp hh
    exact ⟨hl,he.trans_lt (by decide)⟩
  · have hh := in_band hn (by decide : 1 < 16)
      (by norm_num [Range52.edge,Tables.edges,List.getD])
      (by norm_num [Range52.edge,Tables.edges,List.getD]) (show q ∈ V04.band N 0.105 u₁ from h)
    obtain ⟨hl,he⟩ := mem_filter.mp hh
    exact ⟨hl,he.trans_lt (by decide)⟩

private theorem data (ht : t ∈ keys N) :
    t ⊆ left N ∪ right N ∧ t.card = 4 ∧
    0.38 ≤ ∑ q ∈ t, size N q ∧ ∑ q ∈ t, size N q ≤ 0.411406 := by
  obtain ⟨⟨s,r⟩,hh,rfl⟩ := mem_image.mp ht
  obtain ⟨hs,hr⟩ := mem_product.mp hh
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨hr,hd⟩ := mem_powersetCard.mp hr
  have hdis := disj.mono hs hr
  change s ∪ r ⊆ _ ∧ (s ∪ r).card = 4 ∧ _ ∧ _
  refine ⟨union_subset_union hs hr,by rw [card_union_of_disjoint hdis,hc,hd],?_⟩
  have bounds {a b : ℝ} {S : Finset ℕ} (ha : S ⊆ V04.band N a b) (h : S.card = 2) :
      2*a ≤ ∑ q ∈ S, size N q ∧ ∑ q ∈ S, size N q ≤ 2*b := by
    have h1 := sum_le_sum (s:=S) fun q hq ↦ (V04.mem_band.mp (ha hq)).2.2.1
    have h2 := sum_le_sum (s:=S) fun q hq ↦ (V04.mem_band.mp (ha hq)).2.2.2.le
    simpa only [sum_const,nsmul_eq_mul,h,Nat.cast_ofNat] using And.intro h1 h2
  have h1 := bounds hs hc
  have h2 := bounds hr hd
  simp only [sum_union hdis]
  unfold ordinary at h1
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem eligible (hn : threshold ≤ N) (ht : t ∈ keys N) :
    ∃ l, t ∈ Scheme53.eligible N l := by
  have he (p : ℕ) (hp : p ∈ t) := late hn ((data ht).1 hp)
  let l := Core53.labels (Tables.level N) t
  have hh : l.headD 0 < 100 := by
    have hu : ∀ i ∈ l, i < 16 := by
      intro i hi
      simp only [l,Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hi
      obtain ⟨p,hp,rfl⟩ := hi
      exact (he p hp).2
    generalize l = v at hu ⊢
    cases v with
    | nil => decide
    | cons a b => exact (hu a (by simp)).trans (by decide : 16 < 100)
  have htag : Core53.tag N l = Tables.level N :=
    funext fun _ ↦ ite_eq_right (not_le_of_gt hh)
  refine ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩,?_⟩⟩
  · intro p hp
    refine mem_filter.mpr ⟨?_,(he p hp).2⟩
    rcases mem_union.mp ((data ht).1 hp) with h|h <;> exact (V04.mem_band.mp h).1
  · exact congrArg (fun f ↦ Core53.labels f t) htag
  · exact fun p hp ↦ (I17.late_range hn (mem_filter.mp (he p hp).1).1).1
  · exact Nat.coprime_prod_right_iff.mpr fun p hp ↦ (Prime55.facts hn (he p hp).1).2.1.symm

#print axioms eligible

private theorem power (hn : threshold ≤ N) (ht : t ∈ keys N) :
    (modulus t:ℝ) = (N:ℝ)^(∑ q ∈ t, size N q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  rw [modulus,Nat.cast_prod,Real.rpow_sum_of_pos h0]
  refine prod_congr rfl fun p h ↦ ?_
  have hp : 0 < (p:ℝ) := by
    exact_mod_cast (Prime55.facts hn (late hn ((data ht).1 h)).1).1.pos
  rw [V04.size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',exp_log hp]

private theorem level_eq (hn : threshold ≤ N) (ht : t ∈ keys N) :
    Kernel53.level N z (BE07.radius N t) = (N:ℝ)^(0.499899 - ∑ p ∈ t, size N p) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Kernel53.level,BE07.radius,power hn ht,← rpow_sub (zero_lt_one.trans hN)]
  exact max_eq_right (rpow_le_rpow_of_exponent_le hN.le (by linarith only [(data ht).2.2.2]))

private theorem support (hn : threshold ≤ N) (ht : t ∈ keys N) :
    (modulus t:ℝ) * Kernel53.level N z (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [level_eq hn ht,power hn ht,← rpow_add (zero_lt_one.trans hN),add_sub_cancel]


def prodSize (N : ℕ) (t : Finset ℕ) := ∏ p ∈ t, size N p

private theorem chord {x l u d m c : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hm : 0 ≤ m)
    (h1 : d ≤ m*l*(c-l)) (h2 : d ≤ m*u*(c-u)) : d ≤ m*x*(c-x) := by
  rcases le_total x (c-l) with h|h
  · linarith only [h1,mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hl)) (sub_nonneg.mpr h)]
  · have hh : c ≤ x+u := by linarith only [hl,hu,h]
    linarith only [h2,mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hu)) (sub_nonneg.mpr hh)]

private theorem pair_shape {a b : ℝ} {s : Finset ℕ} (hs : s ∈ (V04.band N a b).powersetCard 2) :
    a ≤ (∑ q ∈ s, size N q) - a ∧ (∑ q ∈ s, size N q) - a ≤ 2*b-a ∧
    a*((∑ q ∈ s, size N q) - a) ≤ prodSize N s := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  obtain ⟨_,_,h1,h2⟩ := V04.mem_band.mp (hs (mem_insert_self p _))
  obtain ⟨_,_,h3,h4⟩ := V04.mem_band.mp (hs (mem_insert_of_mem (mem_singleton_self q)))
  rw [sum_pair hpq,prodSize,prod_pair hpq]
  refine ⟨by linarith only [h1,h3],by linarith only [h2,h4],?_⟩
  linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)]

private theorem box {x y : ℝ} (hx : ordinary ≤ x) (hx' : x ≤ 2*u₀-ordinary)
    (hy : 0.105 ≤ y) (hy' : y ≤ 2*u₁-0.105) :
    0.115824 * (ordinary*0.105)^2 ≤
    (ordinary*x)*(0.105*y)*(0.499899-(x+ordinary+(y+0.105))) := by
  let c := 0.499899-ordinary-0.105
  have ha : 0 < ordinary := by norm_num [ordinary]
  have h1 : 0.115824 * (ordinary*0.105)^2 ≤
      (ordinary*0.105*ordinary)*y*(c-ordinary-y) := by
    apply chord hy hy' (by positivity) <;> norm_num [ordinary,c]
  have h2 : 0.115824 * (ordinary*0.105)^2 ≤
      (ordinary*0.105*(2*u₀-ordinary))*y*(c-(2*u₀-ordinary)-y) := by
    apply chord hy hy' (by norm_num [ordinary]) <;> norm_num [ordinary,c]
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy
  have h3 := chord (d:=0.115824 * (ordinary*0.105)^2) (c:=c-y)
    (m:=ordinary*0.105*y) hx hx' (by positivity)
    (h1.trans_eq (by ring)) (h2.trans_eq (by ring))
  exact h3.trans_eq (by unfold c; ring)

theorem floor (ht : t ∈ keys N) :
    0.115824 * (ordinary*0.105)^2 ≤ prodSize N t * (0.499899-∑ q ∈ t, size N q) := by
  have hu := (data ht).2.2.2
  obtain ⟨⟨s,r⟩,hh,rfl⟩ := mem_image.mp ht
  obtain ⟨hs,hr⟩ := mem_product.mp hh
  have hd := disj.mono (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hr).1
  obtain ⟨hx,hx',hp⟩ := pair_shape hs
  obtain ⟨hy,hy',hq⟩ := pair_shape hr
  have h := box hx hx' hy hy'
  rw [sub_add_cancel,sub_add_cancel] at h
  change _ ≤ prodSize N (s ∪ r) * (0.499899 - ∑ q ∈ s ∪ r, size N q)
  change (∑ q ∈ s ∪ r, size N q) ≤ _ at hu
  rw [sum_union hd] at hu ⊢
  rw [show prodSize N (s ∪ r) = prodSize N s * prodSize N r from prod_union hd]
  have ha : 0 < ordinary := by norm_num [ordinary]
  have hq0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 0.105) (le_trans (by norm_num) hy)
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul hp hq hq0 ?_) ?_)
  · exact (mul_nonneg ha.le (ha.le.trans hx)).trans hp
  · linarith only [hu]

#print axioms floor

private theorem layer {a b : ℝ} (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hb : a ≤ b)
    (k : ℕ) :
    (∑ s ∈ (V04.band N a b).powersetCard k, prodSize N s * wt s) ≤
      (b-a+1/10^28)^k / (k.factorial:ℝ) := by
  have hn0 : 0 ≤ b-a+1/10^28 := by linarith only [hb]
  have pr (q : ℕ) (hq : q ∈ V04.band N a b) := (mem_filter.mp (V04.mem_band.mp hq).1).2
  have nn (q : ℕ) (hq : q ∈ V04.band N a b) : 0 ≤ size N q :=
    le_trans (by linarith only [ha]) (V04.mem_band.mp hq).2.2.1
  have pn (u : Finset ℕ) (hu : u ⊆ V04.band N a b) : 0 ≤ prodSize N u :=
    prod_nonneg fun q hq ↦ nn q (hu hq)
  induction k with
  | zero =>
    have h := Z10.layer_le _ pr 0
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h ⊢
    refine le_trans ?_ h
    refine sum_le_sum fun s hs ↦ ?_
    have he : s = ∅ := card_eq_zero.mp (mem_powersetCard.mp hs).2
    simp [he,prodSize,wt]
  | succ k ih =>
    have h := R74Marked.mark pr nn k (prodSize N)
      (fun u hu ↦ pn u (mem_powersetCard.mp hu).1)
    have hm : (∑ p ∈ V04.band N a b, size N p * Z13.a p) ≤ b-a+1/10^28 := by
      simp_rw [Z13.a,mul_one_div]
      exact Article169.A93N17.moment hn ha hb (Subset.refl _)
    have h0 : 0 ≤ ∑ s ∈ (V04.band N a b).powersetCard k, prodSize N s * wt s :=
      sum_nonneg fun s hs ↦ mul_nonneg (pn s (mem_powersetCard.mp hs).1) (by unfold wt; positivity)
    apply le_of_mul_le_mul_left _ (show 0 < ((k+1:ℕ):ℝ) by positivity)
    refine le_trans (le_of_eq ?_) (h.trans ((mul_le_mul hm ih h0 hn0).trans_eq ?_))
    · rw [mul_sum]
      refine sum_congr rfl fun t ht ↦ ?_
      have hh (p : ℕ) (hp : p ∈ t) : size N p * prodSize N (t.erase p) = prodSize N t :=
        mul_prod_erase _ _ hp
      rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2,mul_assoc]
      rfl
    · rw [Nat.factorial_succ,Nat.cast_mul,pow_succ']
      field_simp
      ring

#print axioms layer
theorem factor (hn : threshold ≤ N) (ht : t ∈ keys N) :
    Kernel53.factor true N z (BE07.radius N t) ≤ 29426 * prodSize N t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hl,hu⟩ := (data ht).2.2
  let s := (0.499899 - ∑ p ∈ t, size N p) / z
  have hs : log (Kernel53.level N z (BE07.radius N t)) / log (Core53.z N z) = s := by
    rw [level_eq hn ht, Core53.z, log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 0 < s := div_pos (by linarith only [hu]) (by norm_num)
  have ht' : s ≤ 3 := by
    unfold s
    rw [div_le_iff₀ (by norm_num : 0 < z)]
    linarith only [hl]
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hp ht']
  refine le_trans (add_le_add le_rfl QuarticEnvelope74.residual) ?_
  rw [← le_sub_iff_add_le,div_le_iff₀ hp]
  unfold s
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : 0 < z)]
  have h := floor ht
  unfold ordinary at h
  linarith only [hu,hl,h,A90N06.c_upper]

#print axioms factor

private theorem primL (q : ℕ) (hq : q ∈ left N) : q.Prime :=
  (mem_filter.mp (V04.mem_band.mp hq).1).2
private theorem primR (q : ℕ) (hq : q ∈ right N) : q.Prime :=
  (mem_filter.mp (V04.mem_band.mp hq).1).2

private theorem weight {s r : Finset ℕ} (hs : s ⊆ left N) (hr : r ⊆ right N) :
    wt (s ∪ r) = wt s * wt r := by
  have cop : (modulus s).Coprime (modulus r) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    apply (Nat.coprime_primes (primL p (hs hp)) (primR q (hr hq))).mpr
    intro he
    exact disjoint_left.mp disj (hs hp) (he.symm ▸ hr hq)
  have hdis := disj.mono hs hr
  unfold wt
  rw [show modulus (s ∪ r) = modulus s * modulus r from prod_union hdis,
    Nat.totient_mul cop,Nat.cast_mul]
  simp only [one_div,mul_inv]

theorem total (hn : threshold ≤ N) :
    (∑ t ∈ keys N, prodSize N t * wt t) ≤ 5.029456580410414e-10 := by
  have hl := layer hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by norm_num [ordinary] : ordinary ≤ u₀) 2
  have hr := layer hn (by norm_num : (0.01:ℝ) ≤ 0.105)
    (by norm_num : 0.105 ≤ u₁) 2
  have h0 : 0 ≤ ∑ t ∈ (right N).powersetCard 2, prodSize N t * wt t := by
    refine sum_nonneg fun t ht ↦ mul_nonneg ?_ (by unfold wt; positivity)
    exact prod_nonneg fun p hp ↦ le_trans (by norm_num : (0:ℝ) ≤ 0.105)
      (V04.mem_band.mp ((mem_powersetCard.mp ht).1 hp)).2.2.1
  refine le_trans (le_of_eq ?_) ((mul_le_mul hl hr h0 (by positivity)).trans ?_)
  · rw [keys,sum_image (inject disj),sum_product,sum_mul]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    have h1 : s ⊆ left N := (mem_powersetCard.mp hs).1
    have h2 : r ⊆ right N := (mem_powersetCard.mp hr).1
    change prodSize N (s ∪ r) * wt (s ∪ r) = _
    rw [weight h1 h2,prodSize,prod_union (disj.mono h1 h2)]
    unfold prodSize
    ring
  · norm_num [Nat.factorial,ordinary]

#print axioms total

theorem upper (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ keys N, Ideal53.price true N (modulus t) z (BE07.radius N t) (T09.X N)) ≤
      0.000207998109667958 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z).le
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (total hn)
    (by norm_num : (0:ℝ) ≤ 29426)) (Quartic70.scale hn he) hx (by norm_num)
  refine le_trans ?_ (h.trans ?_)
  · rw [mul_sum,sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold Ideal53.price
    unfold wt at hw ⊢
    convert hw using 1 <;> ring
  · linarith only [P13.hpos (above hn)]

theorem crowded_bound (hn : threshold ≤ N) (he : Even N) :
    crowded N ≤ 0.000013866541046671 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hc : z ≤ ordinary := by norm_num [ordinary]
  have h := A85N12.localized a (s:=keys N) (D:=BE07.radius N) (k:=4)
    hn he le_rfl hc (fun _ ht ↦ eligible hn ht) (fun _ ht ↦ (data ht).2.1)
    (fun _ ht ↦ support hn ht) true
  have hh : 15 * crowded N ≤ 0.000207998109667958 * H N +
      1.00000000000001 * A85N12.fee a 4 := by
    refine (cover hn).trans (le_trans ?_ (add_le_add (upper hn he) h))
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ (Cut70.monotone N _ hc).trans
      ((Test53.tests hn he (by norm_num : 0 < z) _ (BE07.radius N t)).2.trans ?_)
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A85N12.fee at hh
  linarith only [hh,ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,P13.hpos (above hn)]

#print axioms upper
#print axioms crowded_bound

open A92N08 (bill short)
open A90N18 (Y)
open Union92 (liftSum)
open Best93 (reserve credit)
open B90N16 (spare)
open Tail90 (tailT)
open A94N09 (scale scale_ge)

/-- Retain the precision of the fee in the original fourth-order estimate. -/
theorem fourth (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0017823657047933931 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h := A96N15.quartic a hn he
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h
  linarith only [h,ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,P13.hpos (above hn)]

theorem short_bound (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ 0.0001694812166275301 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hc : z ≤ ordinary := by norm_num [ordinary]
  have h := A85N12.localized a (s := short N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn (mem_filter.mp ht).1)
    (fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2)
    (fun _ ht ↦ Quartic70.support hn (mem_filter.mp ht).1) true
  refine le_trans ?_ ((add_le_add (A94N15.short_price hn he) h).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
      ((Test53.tests hn he (by norm_num : (0:ℝ) < z) _ (BE07.radius N t)).2.trans ?_)
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  · have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
    unfold A85N12.fee
    linarith only [ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,P13.hpos (above hn)]

/-- Direct substitute if the full short bill is required. -/
theorem bill_loss (hn : threshold ≤ N) (he : Even N) :
    7 * Quartic70.fourth N + bill N ≤ 0.0126460411501812818 * H N := by
  linarith only [fourth hn he,short_bound hn he]

/-- Full96.combined needs only the actual crowded count. -/
theorem loss (hn : threshold ≤ N) (he : Even N) :
    7 * Quartic70.fourth N + crowded N ≤ 0.0124904264746004227 * H N := by
  linarith only [fourth hn he,crowded_bound hn he]

#print axioms bill_loss
#print axioms loss

open A93N20 (wingGain tailGain)
open B90N16 (tailS)
theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    3.308999e-7 * scale N / 3 + A78N17.plus00 N / 3 + (bill N - crowded N) / 6 < credit N - liftSum N / 36 := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ tailGain N := A93N20.gain_nn _ _
  unfold credit reserve Best93.anchorCredit Best92.reserve
  linarith only [hs,ht,hw,hx,Union92.lift_nn N,A92N16.recovery_nn hn (tailS N) (tailT N),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    A92N05.credit_nn hn (E90N02.S N),B90N05.paid_nn N Y,Nat.cast_nonneg (α:=ℝ) (spare N).card,
    (A93N09.sandwich hn he).1,A96N09.positive_variation hn he]

/-- Before taking a constant gain, add back the exact bill-minus-crowded
term from Best93.reserve. It cancels the short bill in the R96 balance. -/
def savedCredit (N : ℕ) := Full96.savedCredit N + (bill N - crowded N) / 6 -
  0.00002593577926597638 * H N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savedCredit N := by
  rw [savedCredit,Full96.savedCredit,A96N15.remainder_eq]
  have hp := P13.hpos (above hn)
  linarith only [loss hn he,B90N08.cross_lower hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76685757527465485724740 * H N + savedCredit N < (D12 N:ℝ) := by
  have h := Full96.signed hn he
  unfold Full96.increment at h
  unfold savedCredit Full96.savedCredit A96N15.remainder
  linarith only [h,credit_floor hn he,A96N16.earned_floor hn he,
    A96N06.cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76685757527465485724740 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      ((A95N02.far N).card + B95N09.refund N + savedCredit N -
        2.086568272668714440449120357660792 * H N) < (D b170 N:ℝ) := by
  have h := chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

#print axioms credit_floor
#print axioms saved_nn
#print axioms chen
#print axioms d12
#print axioms far_margin
end Article169.A97N15
