import A97N17

/-! A lower test for a uniform absolute cap. Count pairs of semiprimes
at a common scale before grouping the sums by their even target. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.A98N17
open Real Finset
open B95N17 (Quad Four)
open A96N12 (cut)
open A97N17 (window)
open V04 (size)

def total (x : Quad) := x.1.1*x.1.2 + x.2.1*x.2.2
def targets (X : ℕ) := (Icc threshold X).filter Even
def side (X : ℕ) (t : ℝ) := ((range X) ×ˢ (range X)).filter fun y ↦
  y.1.Prime ∧ y.2.Prime ∧ y.1 < y.2 ∧
  (0.175:ℝ)*log X < log y.1 ∧ log y.1 ≤ t*log X
def family (X : ℕ) := (side X 0.497 ×ˢ side X 0.409).filter fun x ↦
  [x.1.1,x.1.2,x.2.1,x.2.2].Nodup ∧ total x ∈ targets X ∧
  0.999*log X ≤ log (total x) ∧ 0.589*log X < log x.2.2

variable {X N : ℕ} {x : Quad}

theorem enters (h : x ∈ family X) (he : total x = N) : x ∈ window N := by
  obtain ⟨⟨a,b⟩,r,q⟩ := x
  obtain ⟨hs,hd,hm,hlo,hbig⟩ := mem_filter.mp h
  obtain ⟨ha,hr⟩ := mem_product.mp hs
  obtain ⟨_,pa,pb,hab,hal,hau⟩ := mem_filter.mp ha
  obtain ⟨_,pr,pq,hrq,hrl,hru⟩ := mem_filter.mp hr
  rw [he] at hm hlo
  obtain ⟨hn,hN⟩ := mem_Icc.mp (mem_filter.mp hm).1
  change a*b + r*q = N at he
  change log a ≤ 0.497 * log X at hau
  change log r ≤ 0.409 * log X at hru
  change 0.175 * log X < log a at hal
  change 0.175 * log X < log r at hrl
  change 0.589 * log X < log q at hbig
  have hp : (1:ℝ) < N := by exact_mod_cast above hn
  have hp0 := zero_lt_one.trans hp
  have hl := log_pos hp
  have hu := log_le_log hp0 (Nat.cast_le.mpr hN)
  have ha' : (N:ℝ)^cut < (a:ℝ) := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hp0 _) (Nat.cast_pos.mpr pa.pos),log_rpow hp0]
    unfold cut
    linarith only [hl,hu,hal]
  have hr' : (N:ℝ)^cut < (r:ℝ) := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hp0 _) (Nat.cast_pos.mpr pr.pos),log_rpow hp0]
    unfold cut
    linarith only [hl,hu,hrl]
  have ha₁ : size N a < 0.498 := (div_lt_iff₀ hl).mpr (by linarith only [hlo,hau,hl])
  have hr₁ : size N r ≤ 0.40966 := (div_le_iff₀ hl).mpr (by linarith only [hlo,hru,hl])
  have hr₂ : (N:ℝ)^(1/6:ℝ) < (r:ℝ) :=
    (rpow_le_rpow_of_exponent_le hp.le (by norm_num [cut] : 1/6 ≤ cut)).trans_lt hr'
  have ha₂ : Square94.cut N ≤ (a:ℝ) :=
    (rpow_le_rpow_of_exponent_le hp.le
      (by norm_num [cut] : 0.16666666666666666666 ≤ cut)).trans ha'.le
  have hmn : r*q ≤ N := by omega
  have hs : r ∈ Annulus94.small N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right r pq.pos).trans hmn)),pr,hr₂⟩,
    hr₁.trans (by norm_num)⟩
  have ht : q ∈ Annulus94.tall N := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_mul_of_pos_left q pr.pos).trans hmn)),pq,?_⟩
    rw [← log_lt_log_iff (rpow_pos_of_pos hp0 _) (Nat.cast_pos.mpr pq.pos),log_rpow hp0]
    linarith only [hbig,hu,hl]
  have hf : Four N a b r q :=
    ⟨pa,pb,pr,pq,hab,hrq,hd,he,ha₂,hr₂,(Cover94.fits hn hs ht).2.1⟩
  have hm : C86N05.rem N (r,q) = a*b := by change N-r*q = a*b; omega
  have hw : (r,q) ∈ Composite94.wide N := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,hmn⟩,?_⟩
    rw [A94N19.screened,hm]
    refine ⟨one_lt_mul_of_lt_of_le pa.one_lt pb.one_lt.le,
      Nat.not_prime_mul pa.ne_one pb.ne_one,?_⟩
    intro p hpd hv
    have pp := Sift.is_prime N _ _ hpd
    have hlt : (p:ℝ) < Square94.cut N := by
      unfold Square94.cut
      rw [← log_lt_log_iff (Nat.cast_pos.mpr pp.pos) (rpow_pos_of_pos hp0 _),log_rpow hp0]
      exact (div_lt_iff₀ hl).mp (mem_filter.mp hpd).2.1
    have hpa : p < a := Nat.cast_lt.mp (hlt.trans_le ha₂)
    rcases pp.dvd_mul.mp hv with h|h
    · exact hpa.ne ((Nat.prime_dvd_prime_iff_eq pp pa).mp h)
    exact (hpa.trans hab).ne ((Nat.prime_dvd_prime_iff_eq pp pb).mp h)
  exact A97N17.window_iff.mpr ⟨mem_filter.mpr ⟨B95N17.mem_quads hf,
    mem_image.mpr ⟨(r,q),mem_union_left _ (mem_union_left _ hw),hm⟩⟩,
    ha',hr',ha₁,hr₁⟩

theorem average (X : ℕ) :
    (family X).card ≤ ∑ N ∈ targets X, (window N).card := by
  have h : Set.MapsTo total (family X : Set Quad) (targets X : Set ℕ) :=
    fun _ hx ↦ (mem_filter.mp hx).2.2.1
  rw [card_eq_sum_card_fiberwise h]
  exact sum_le_sum fun _ _ ↦ card_le_card fun _ hx ↦
    enters (mem_filter.mp hx).1 (mem_filter.mp hx).2

#print axioms enters
#print axioms average

/-- Independent semiprime counts before deleting shared primes. -/
def bulk (X : ℕ) := (side X 0.497 ×ˢ side X 0.409).filter fun x ↦
  total x ∈ targets X ∧ 0.999*log X ≤ log (total x) ∧ 0.589*log X < log x.2.2

private theorem pair_inj {t : ℝ} {x y : ℕ × ℕ}
    (hx : x ∈ side X t) (hy : y ∈ side X t)
    (h : x.1*x.2-1 = y.1*y.2-1) : x = y := by
  obtain ⟨_,pa,pb,hab,_⟩ := mem_filter.mp hx
  obtain ⟨_,pc,pd,hcd,_⟩ := mem_filter.mp hy
  have h₁ := Nat.mul_pos pa.pos pb.pos
  have h₂ := Nat.mul_pos pc.pos pd.pos
  obtain ⟨e,f⟩ := (A92N01.same_product pa pb pc pd (by omega)).resolve_right
    (by rintro ⟨h,k⟩; omega)
  exact Prod.ext e f

theorem collision {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ X)
    (hl : log k ≤ 0.175 * log X) :
    (((bulk X \ family X).card):ℝ) ≤ 2*X*X/k := by
  let S (p : ℕ) := (range X).filter fun j ↦ p ∣ j+1
  let f (x : Quad) := (x.1.1*x.1.2-1,x.2.1*x.2.2-1)
  have h : (bulk X \ family X).card ≤
      ((Ico k X).biUnion fun p ↦ S p ×ˢ S p).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨⟨a,b⟩,r,q⟩ hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      obtain ⟨hs,ht⟩ := mem_filter.mp hx
      have hd : ¬ [a,b,r,q].Nodup := fun hc ↦ hn (mem_filter.mpr ⟨hs,hc,ht⟩)
      have hm : a*b+r*q ≤ X := (mem_Icc.mp (mem_filter.mp ht.1).1).2
      obtain ⟨ha,hr⟩ := mem_product.mp hs
      obtain ⟨_,pa,pb,hab,hal,_⟩ := mem_filter.mp ha
      obtain ⟨_,pr,pq,hrq,hrl,_⟩ := mem_filter.mp hr
      change a < b at hab
      change r < q at hrq
      have h₁ : 0 < a*b := Nat.mul_pos pa.pos pb.pos
      have h₂ : 0 < r*q := Nat.mul_pos pr.pos pq.pos
      have hka : k < a := Nat.cast_lt.mp (lt_of_not_ge fun e ↦
        (hl.trans_lt hal).not_ge (log_le_log (Nat.cast_pos.mpr pa.pos) e))
      have hb := Nat.le_mul_of_pos_left b (show 0 < a from pa.pos)
      have hp : ∃ p ∈ Ico k X, p ∣ a*b ∧ p ∣ r*q := by
        by_cases h : a = r ∨ a = q
        · refine ⟨a,mem_Ico.mpr ⟨by omega,by omega⟩,dvd_mul_right _ _,?_⟩
          rcases h with h|h <;> rw [h] <;> simp
        refine ⟨b,mem_Ico.mpr ⟨by omega,by omega⟩,dvd_mul_left _ _,?_⟩
        have e : b = r ∨ b = q := by
          simp at hd
          omega
        rcases e with e|e <;> rw [e] <;> simp
      obtain ⟨p,hp,ha,hr⟩ := hp
      refine mem_biUnion.mpr ⟨p,hp,mem_product.mpr ⟨?_,?_⟩⟩
      · change a*b-1 ∈ S p
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel h₁]⟩
      change r*q-1 ∈ S p
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel h₂]⟩
    intro x hx y hy e
    obtain ⟨hx,hx'⟩ := mem_product.mp (mem_filter.mp (mem_sdiff.mp hx).1).1
    obtain ⟨hy,hy'⟩ := mem_product.mp (mem_filter.mp (mem_sdiff.mp hy).1).1
    exact Prod.ext (pair_inj hx hy (congrArg Prod.fst e)) (pair_inj hx' hy' (congrArg Prod.snd e))
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (h.trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  have ht := mul_le_mul_of_nonneg_left (Square94.telescoping hk hu) (Nat.cast_nonneg (α:=ℝ) X)
  rw [mul_sum,show (X:ℝ)*(2*X/k) = 2*X*X/k by ring] at ht
  refine hh.trans ((sum_le_sum fun p _ ↦ ?_).trans ht)
  unfold S
  rw [card_product,Nat.card_multiples,Nat.cast_mul]
  exact (mul_self_le_mul_self (Nat.cast_nonneg _) Nat.cast_div_le).trans_eq (by ring)

theorem lower {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ X) (hl : log k ≤ 0.175 * log X) :
    ((bulk X).card:ℝ) - 2*X*X/k ≤ ∑ N ∈ targets X, ((window N).card:ℝ) := by
  have hs : family X ⊆ bulk X := fun _ h ↦
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (average X)
  rw [Nat.cast_sum] at ha
  linarith only [h,ha,collision hk hu hl]

#print axioms collision
#print axioms lower


def mass (t : ℝ) := log (t*(1-0.175)/(0.175*(1-t)))

theorem ratio : 3.638 < 2 * mass 0.497 * mass 0.409 := by
  have h₁ : 1.5385 ≤ mass 0.497 := by
    have h := Real.sum_range_sub_log_div_le
      (x:=((0.497-0.175)/(0.497+0.175-2*0.497*0.175))) (by norm_num) 16
    norm_num [mass,sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  have h₂ : 1.1824 ≤ mass 0.409 := by
    have h := Real.sum_range_sub_log_div_le
      (x:=((0.409-0.175)/(0.409+0.175-2*0.409*0.175))) (by norm_num) 16
    norm_num [mass,sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  rw [mul_assoc]
  exact lt_of_lt_of_le (by norm_num : (3.638:ℝ) < 2*(1.5385*1.1824))
    (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by norm_num) (by linarith)) (by norm_num))

theorem normalizer {p : ℕ} (hp : 2 < p) :
    cFactor p * (1 + 1/((p:ℝ)*(p-2))) = 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hp₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
  unfold cFactor
  field_simp
  ring

#print axioms ratio
#print axioms normalizer

end Article169.A98N17
