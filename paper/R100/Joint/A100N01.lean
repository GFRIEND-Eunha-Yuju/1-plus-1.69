import Local99

/-! Large cuts avoiding every common factor. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A100N01
open Finset Real
open Annulus94 (support small tall)
open A96N11 (Block cell)
open A97N11 (cuts)
open A99N08 (survivors demand)
open C86N05 (rem)
open B95N17 (large)
variable {N : ℕ} {b : Block} {x : ℕ × ℕ}

def clean (N : ℕ) (S : Finset ℕ) := S.filter fun p => ¬p ∣ N

def regular (N : ℕ) (b : Block) : Prop :=
  b ∈ cuts N ∧ A88N05.PrimeBand b.2 N ∧
    (∀ r ∈ b.1, ¬r ∣ N) ∧ (∀ q ∈ b.2, ¬q ∣ N)

def core (N : ℕ) : Block := (clean N (small N), clean N (tall N))

lemma loss (hn : threshold ≤ N) :
    ((Extent94.box N \ cell N (core N)).card : ℝ) ≤ 5*N/(N:ℝ)^(1/6:ℝ) := by
  let s (p : ℕ) := (range N).filter fun e ↦ p ∣ e+1
  have hn0 := Nat.zero_lt_of_lt (above hn)
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn0
  have h : (Extent94.box N \ cell N (core N)).card ≤ ((large N).biUnion s).card := by
    apply card_le_card_of_injOn (fun x ↦ x.1*x.2-1)
    · intro x hx
      obtain ⟨hb,hc⟩ := mem_sdiff.mp hx
      obtain ⟨hxt,hN⟩ := mem_filter.mp hb
      obtain ⟨hr,hq⟩ := mem_product.mp hxt
      obtain ⟨hs,ht⟩ := mem_product.mp (mem_filter.mp (Composite94.wide_sub hn hb)).1
      have hpos := Nat.mul_pos (mem_filter.mp hs).2.1.pos (mem_filter.mp ht).2.1.pos
      have aux {p : ℕ} (h : p ∈ support N) (hd : p ∣ N) (hm : p ∣ x.1*x.2) :
          x.1*x.2-1 ∈ (large N).biUnion s := by
        obtain ⟨_,pr,hl⟩ := mem_filter.mp h
        exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨pr,hd,hn0.ne'⟩,hl⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),
            by rwa [Nat.sub_add_cancel hpos]⟩⟩
      by_cases h1 : x.1 ∣ N
      · exact aux hs h1 (dvd_mul_right _ _)
      by_cases h2 : x.2 ∣ N
      · exact aux ht h2 (dvd_mul_left _ _)
      exact False.elim (hc (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨hr,h1⟩,mem_filter.mpr ⟨hq,h2⟩⟩,hN⟩))
    intro x hx y hy he
    obtain ⟨hs,ht⟩ := mem_product.mp (mem_filter.mp
      (Composite94.wide_sub hn (mem_sdiff.mp hx).1)).1
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp
      (Composite94.wide_sub hn (mem_sdiff.mp hy).1)).1
    have hx0 := Nat.mul_pos (mem_filter.mp hs).2.1.pos (mem_filter.mp ht).2.1.pos
    have hy0 := Nat.mul_pos (mem_filter.mp hu).2.1.pos (mem_filter.mp hv).2.1.pos
    apply Composite94.residue_injective hn (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
    change x.1*x.2-1 = y.1*y.2-1 at he
    unfold rem
    omega
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h.trans card_biUnion_le)
  rw [Nat.cast_sum] at hu
  refine hu.trans (le_trans (b:=∑ _p ∈ large N, (N:ℝ)/(N:ℝ)^(1/6:ℝ)) ?_ ?_)
  · refine sum_le_sum fun p h ↦ ?_
    unfold s
    rw [Nat.card_multiples]
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left hp.le (by positivity)
      (mem_filter.mp h).2.le)
  rw [sum_const,nsmul_eq_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast B95N17.large_card hn) (by positivity)

lemma core_size (hn : threshold ≤ N) :
    1.2527 * ((N:ℝ)/log N) < ((cell N (core N)).card:ℝ) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h : 5*(N:ℝ)/(N:ℝ)^(1/6:ℝ) < 0.000002 * ((N:ℝ)/log N) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_div (by positivity)
      (by positivity),log_mul (by norm_num) hN.ne',log_rpow hN,
      log_mul (by norm_num) (by positivity),log_div hN.ne' hl.ne']
    have ha := log_le_sub_one_of_pos (by positivity : 0 < log N / 12)
    rw [log_div hl.ne' (by norm_num)] at ha
    have hi := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.000002⁻¹)
    rw [log_inv] at hi
    norm_num at hi
    linarith only [hi,ha, Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  have hc : (Extent94.box N).card ≤ (Extent94.box N \ cell N (core N)).card +
      (cell N (core N)).card := by
    exact (card_le_card (show Extent94.box N ⊆ (Extent94.box N \ cell N (core N)) ∪ cell N (core N) from
      fun x hx ↦ by by_cases hm : x ∈ cell N (core N)
                    · exact mem_union_right _ hm
                    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩))).trans (card_union_le _ _)
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add] at hc'
  linarith only [loss hn,h,hc',Extent94.volume hn,div_pos hN hl]

lemma tall_unique (hn : threshold ≤ N) {p q : ℕ}
    (hp : p ∈ tall N) (hq : q ∈ tall N) (hd : p ∣ N) (he : q ∣ N) : p = q := by
  by_contra hne
  obtain ⟨_,pp,lp⟩ := mem_filter.mp hp
  obtain ⟨_,pq,lq⟩ := mem_filter.mp hq
  have hcop : p.Coprime q := pp.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq pp pq).mp h)
  have ht := Nat.le_of_dvd (Nat.zero_lt_of_lt (above hn)) (hcop.mul_dvd_of_dvd_of_dvd hd he)
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have h := mul_lt_mul_of_pos_right lp (rpow_pos_of_pos h0 (0.58824:ℝ))
  have h := h.trans (mul_lt_mul_of_pos_left lq (Nat.cast_pos.mpr pp.pos))
  rw [← Real.rpow_add h0] at h
  have hv := (rpow_one (N:ℝ)).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN
    (show (1:ℝ) < 0.58824 + 0.58824 by norm_num))
  exact (hv.trans h).not_ge (by exact_mod_cast ht)

theorem large_cut (hn : threshold ≤ N) :
    ∃ b, regular N b ∧ 0.62635 * ((N:ℝ) / log N) < ((cell N b).card:ℝ) := by
  have ht : A88N05.PrimeBand (tall N) N := A88N05.band_above hn (by norm_num)
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ∀ q ∈ tall N, q ∣ N ↔ q = d := by
    by_cases h : ∃ p ∈ tall N, p ∣ N
    · obtain ⟨p,hp,hpd⟩ := h
      exact ⟨p,fun q hq => ⟨fun hq' => tall_unique hn hq hp hq' hpd,fun e => e.symm ▸ hpd⟩⟩
    exact ⟨0,fun q hq => iff_of_false (fun e => h ⟨q,hq,e⟩) (ht.point q hq).1.ne_zero⟩
  let L := (tall N).filter fun q => q < d
  let R := (tall N).filter fun q => d < q
  let S := clean N (small N)
  have hl : A88N05.PrimeBand L N := by
    refine ⟨fun q hq => ht.point q (mem_filter.mp hq).1,?_⟩
    intro p hp q hq t pr a c
    exact mem_filter.mpr ⟨ht.between p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 t pr a c,
      c.trans_lt (mem_filter.mp hq).2⟩
  have hr : A88N05.PrimeBand R N := by
    refine ⟨fun q hq => ht.point q (mem_filter.mp hq).1,?_⟩
    intro p hp q hq t pr a c
    exact mem_filter.mpr ⟨ht.between p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 t pr a c,
      (mem_filter.mp hp).2.trans_le a⟩
  have reg {T : Finset ℕ} (hT : T ⊆ tall N) (hB : A88N05.PrimeBand T N)
      (hD : ∀ q ∈ T, q ≠ d) : regular N (S,T) :=
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      mem_powerset.mpr hT⟩,Or.inr hB⟩,hB,fun _ h => (mem_filter.mp h).2,
      fun q h e => hD q h ((hd q (hT h)).mp e)⟩
  have hs : cell N (core N) ⊆ cell N (S,L) ∪ cell N (S,R) := by
    intro x hx
    obtain ⟨hx,hN⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hq,hnq⟩ := mem_filter.mp hb
    rcases lt_or_gt_of_ne (mt (hd _ hq).mpr hnq) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_filter.mpr ⟨hq,h⟩⟩,hN⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_filter.mpr ⟨hq,h⟩⟩,hN⟩)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  by_cases h : 0.62635 * ((N:ℝ) / log N) < ((cell N (S,L)).card:ℝ)
  · exact ⟨_,reg (filter_subset _ _) hl (fun _ hx => (mem_filter.mp hx).2.ne),h⟩
  exact ⟨_,reg (filter_subset _ _) hr (fun _ hx => (mem_filter.mp hx).2.ne'),
    by linarith only [h,hh,core_size hn]⟩

lemma coprime (hn : threshold ≤ N) (hb : regular N b) (hx : x ∈ cell N b) :
    (rem N x).Coprime N := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨hs,ht⟩ := mem_product.mp (mem_filter.mp
    (Composite94.wide_sub hn (A97N11.cell_sub hb.1 hx))).1
  apply Nat.coprime_of_dvd
  intro p pp hp hN
  rcases pp.dvd_mul.mp ((Nat.dvd_sub_iff_right (mem_filter.mp hx).2 hN).mp hp) with h|h
  · have e := (Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hs).2.1).mp h
    exact hb.2.2.1 _ hr (e ▸ hN)
  have e := (Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp ht).2.1).mp h
  exact hb.2.2.2 _ hq (e ▸ hN)

/-- The least prime and the complementary cofactor are strictly ordered.
They share no prime with either coordinate or with each other. -/
theorem ordered (hn : threshold ≤ N) (hb : regular N b) (hx : x ∈ survivors N b) :
    let m := rem N x
    let p := m.minFac
    let u := m / p
    p.Prime ∧ Square94.cut N ≤ p ∧ p < u ∧ p*u + x.1*x.2 = N ∧
      p.Coprime u ∧ Squarefree u ∧ m.Coprime N ∧ m.Coprime (x.1*x.2) ∧
      (∀ t ∈ u.primeFactors, p < t) := by
  obtain ⟨hc,hs,hf,_⟩ := mem_filter.mp hx
  have hm := zero_lt_one.trans hs.1
  have hd := Nat.minFac_dvd (rem N x)
  have pp := Nat.minFac_prime hs.1.ne'
  have eq := Nat.mul_div_cancel' hd
  have cp := coprime hn hb hc
  have hle := (mem_filter.mp hc).2
  have hc' : (rem N x).Coprime (x.1*x.2) := by
    have aux : (rem N x).Coprime (N - rem N x) :=
      (Nat.coprime_sub_self_right (Nat.sub_le N (x.1*x.2))).mpr cp
    have eq' : N - rem N x = x.1*x.2 := Nat.sub_sub_self hle
    rwa [eq'] at aux
  have hnd : ¬ (rem N x).minFac ∣ rem N x / (rem N x).minFac := by
    intro h
    have hi := hf _ ((Nat.dvd_div_iff_mul_dvd hd).mp h)
    exact pp.ne_one (Nat.isUnit_iff.mp hi)
  have hu := Nat.minFac_le_div hm hs.2.1
  have hh : x ∈ Composite94.wide N := mem_filter.mpr ⟨A97N11.cell_sub hb.1 hc,hs⟩
  have hcut := (Composite94.factors hn (mem_union_left _ hh)).1 _
    ((Nat.mem_primeFactorsList hm.ne').mpr ⟨pp,hd⟩)
  have du : rem N x / (rem N x).minFac ∣ rem N x :=
    ⟨_,(Nat.mul_comm _ _).trans eq |>.symm⟩
  refine ⟨pp,hcut,lt_of_le_of_ne hu (fun e => hnd (dvd_of_eq e)),?_,
    pp.coprime_iff_not_dvd.mpr hnd,fun d hd' => hf d (hd'.trans du),cp,hc',?_⟩
  · rw [eq]
    exact Nat.sub_add_cancel hle
  intro t ht
  obtain ⟨pt,dt,_⟩ := Nat.mem_primeFactors.mp ht
  exact lt_of_le_of_ne (Nat.minFac_le_of_dvd pt.two_le (dt.trans du))
    (fun e => hnd ((dvd_of_eq e).trans dt))

lemma strict_edge (hn : threshold ≤ N) (he : Even N) (hb : regular N b)
    (hx : x ∈ survivors N b) :
    (rem N x).minFac * ((rem N x).minFac + 2) + x.1*x.2 ≤ N := by
  obtain ⟨pp,_,h,eq,_,_,cp,_⟩ := ordered hn hb hx
  have h2 : ¬2 ∣ rem N x := fun d => (Nat.prime_two.coprime_iff_not_dvd.mp
    (cp.of_dvd_left d)) (even_iff_two_dvd.mp he)
  have hp : ¬2 ∣ (rem N x).minFac := fun d => h2 (d.trans (Nat.minFac_dvd _))
  have hu : ¬2 ∣ rem N x / (rem N x).minFac := fun d =>
    h2 (d.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)))
  exact (Nat.add_le_add_right
    (Nat.mul_le_mul_left (rem N x).minFac (show (rem N x).minFac + 2 ≤
      rem N x / (rem N x).minFac by omega)) (x.1*x.2)).trans_eq eq

def lo (b : Block) : ℕ := if h : b.2.Nonempty then b.2.min' h else 0

lemma lo_le {q : ℕ} (h : q ∈ b.2) : lo b ≤ q := by
  rw [lo,dite_eq_left (show b.2.Nonempty from ⟨_,h⟩)]
  exact min'_le _ _ h

/-- Along one row the columns belonging to the same least prime differ by
a multiple of twice that prime. -/
theorem spacing (hn : threshold ≤ N) (he : Even N) (hb : regular N b)
    {y : ℕ × ℕ} (hx : x ∈ survivors N b) (hy : y ∈ survivors N b)
    (hr : x.1 = y.1) (hp : (rem N x).minFac = (rem N y).minFac) (hq : x.2 < y.2) :
    2 * (rem N x).minFac ≤ y.2 - x.2 := by
  obtain ⟨pp,_,_,_,_,_,cp,cm,_⟩ := ordered hn hb hx
  have hd := Nat.minFac_dvd (rem N x)
  have hd' : (rem N x).minFac ∣ rem N y := hp.symm ▸ Nat.minFac_dvd (rem N y)
  have hc := (cm.of_dvd_left hd).of_dvd_right (dvd_mul_right x.1 x.2)
  have hdx := (mem_filter.mp (mem_filter.mp hx).1).2
  have hdy := (mem_filter.mp (mem_filter.mp hy).1).2
  have hdq : (rem N x).minFac ∣ y.2 - x.2 := by
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub]
    have hxy : x.1*y.2 - x.1*x.2 = rem N x - rem N y := by
      unfold rem
      rw [hr] at hdx ⊢
      omega
    rw [hxy]
    exact Nat.dvd_sub hd hd'
  have h2 := even_iff_two_dvd.mp he
  have ha : (2:ℕ).Coprime (rem N x).minFac := Nat.prime_two.coprime_iff_not_dvd.mpr
    fun d => (Nat.prime_two.coprime_iff_not_dvd.mp (cp.of_dvd_left (d.trans hd))) h2
  have odd {z : ℕ × ℕ} (hz : z ∈ survivors N b) : z.2 % 2 = 1 := by
    have h := (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
    exact (hb.2.1.point _ h).1.eq_two_or_odd.resolve_left
      (fun e => hb.2.2.2 _ h (e.symm ▸ h2))
  have ox := odd hx
  have oy := odd hy
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hq) (ha.mul_dvd_of_dvd_of_dvd (by omega) hdq)

def candidates (N : ℕ) (b : Block) (r : ℕ) :=
  (range (N+1)).filter fun (p : ℕ) => p.Prime ∧ Square94.cut N ≤ p ∧ ¬p ∣ N ∧
    p.Coprime r ∧ p*(p+2) + r*lo b ≤ N

def hi (N : ℕ) (b : Block) (r p : ℕ) : ℕ :=
  min (b.2.sup id) ((N - p*(p+2))/r)

def width (N : ℕ) (b : Block) (r p : ℕ) : ℕ :=
  (hi N b r p - lo b) / (2*p) + 1

def packing (N : ℕ) (b : Block) : ℕ :=
  ∑ r ∈ b.1, ∑ p ∈ candidates N b r, width N b r p

def code (N : ℕ) (b : Block) (x : ℕ × ℕ) : Σ _r : ℕ, Σ _p : ℕ, ℕ :=
  ⟨x.1,(rem N x).minFac,(x.2 - lo b) / (2*(rem N x).minFac)⟩

lemma code_mono (hn : threshold ≤ N) (he : Even N) (hb : regular N b)
    {y : ℕ × ℕ} (hx : x ∈ survivors N b) (hy : y ∈ survivors N b)
    (h : code N b x = code N b y) : y.2 ≤ x.2 := by
  have hr : x.1 = y.1 := congrArg Sigma.fst h
  have hp : (rem N x).minFac = (rem N y).minFac := congrArg (fun t => t.2.1) h
  have hv : (x.2 - lo b) / (2*(rem N x).minFac) =
      (y.2 - lo b) / (2*(rem N y).minFac) := congrArg (fun t => t.2.2) h
  by_contra! hq
  have hg := spacing hn he hb hx hy hr hp hq
  rw [← hp] at hv
  have hl := lo_le (b:=b) (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
  have hu := Nat.lt_mul_div_succ (y.2 - lo b) (Nat.mul_pos (by decide : 0 < 2)
    (ordered hn hb hx).1.pos)
  rw [← hv,Nat.mul_comm,Nat.add_mul,one_mul] at hu
  have hlow := Nat.div_mul_le_self (x.2 - lo b) (2*(rem N x).minFac)
  omega

theorem packing_bound (hn : threshold ≤ N) (he : Even N) (hb : regular N b) :
    (survivors N b).card ≤ packing N b := by
  let T := b.1.sigma fun r => (candidates N b r).sigma fun p => range (width N b r p)
  have hh : T.card = packing N b := by simp only [T,packing,card_sigma,card_range]
  rw [← hh]
  apply card_le_card_of_injOn (code N b)
  · intro x hx
    obtain ⟨pp,hc,_,_,_,_,cp,cm,_⟩ := ordered hn hb hx
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
    have pr := (A95N11.small_band hn).point _ ((mem_powerset.mp
      (mem_product.mp (mem_filter.mp hb.1).1).1) hr)
    have hd := Nat.minFac_dvd (rem N x)
    have hle := strict_edge hn he hb hx
    have hp := (Nat.le_of_dvd (zero_lt_one.trans (mem_filter.mp hx).2.1.1) hd).trans
      (show rem N x ≤ N from Nat.sub_le _ _)
    have hq' : x.2 ≤ hi N b x.1 (rem N x).minFac := by
      refine le_min (le_sup (f:=id) hq) ((Nat.le_div_iff_mul_le pr.1.pos).mpr ?_)
      rw [Nat.mul_comm]
      omega
    refine mem_sigma.mpr ⟨hr,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp),
      pp,hc,pp.coprime_iff_not_dvd.mp (cp.of_dvd_left hd),
      (cm.of_dvd_left hd).of_dvd_right (dvd_mul_right _ _),?_⟩,mem_range.mpr ?_⟩⟩
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (lo_le hq)) _).trans hle
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hq' (lo b)))
  intro x hx y hy h
  exact Prod.ext (congrArg Sigma.fst h)
    (le_antisymm (code_mono hn he hb hy hx h.symm) (code_mono hn he hb hx hy h))

open A94N19 (row rows)
open Annulus94 (pay epsilon)
open A90N09.Joint (mass)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

def mark (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if A94N19.screened N x ∧ Squarefree (rem N x) ∧
    ((rem N x).primeFactorsList.length = 2 → (rem N x).Coprime N) then 1 else 0

lemma marked (N : ℕ) (b : Block) :
    ∑ x ∈ cell N b, mark N x = ((survivors N b).card:ℝ) := by
  unfold mark survivors
  rw [sum_boole]

def refund (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if Squarefree (rem N x) ∧ ¬ (rem N x).Prime ∧
     Square94.cut N * (Square94.cut N + 2) ≤ (rem N x:ℝ) then 0 else pay N true x

def price (N : ℕ) (x : ℕ × ℕ) := mass N + epsilon N - refund N x

lemma pointwise (hn : threshold ≤ N) (he : Even N) (hb : regular N b)
    (hx : x ∈ cell N b) :
    mark N x - price N x ≤ pay N true x - (mass N + epsilon N) := by
  have hu := (Annulus94.test_bounds hn hx).2
  unfold mark price refund
  split
  next h =>
    have hh : x ∈ survivors N b := mem_filter.mpr ⟨hx,h⟩
    have h1 : B90N03.test N x = 1 := by
      simp [B90N03.test,siftInd]
      exact h.1.2.2
    have hc := (ordered hn hb hh).2.1
    have hp : 0 ≤ Square94.cut N := by unfold Square94.cut; positivity
    have hm : (rem N x).minFac * ((rem N x).minFac + 2) ≤ rem N x :=
      Nat.le_sub_of_add_le (strict_edge hn he hb hh)
    have ht : Square94.cut N * (Square94.cut N + 2) ≤ (rem N x:ℝ) := by
      exact (mul_le_mul hc (add_le_add hc (le_refl (2:ℝ))) (by positivity)
        (by positivity)).trans (by exact_mod_cast hm)
    rw [ite_eq_left ⟨h.2.1,h.1.2.1,ht⟩]
    linarith only [h1,hu]
  split <;> linarith only [hu,B90N03.test_nn N x]

/-- Choose the cheaper bound in each row and pay just one transfer error. -/
def cap (N : ℕ) (b : Block) : ℝ :=
  (∑ r ∈ b.1, min (packing N ({r},b.2) : ℝ) (row N b.2 (price N) r)) + H N / 10^241

lemma aggregate (hn : threshold ≤ N) (he : Even N) (hb : regular N b)
    {S : Finset ℕ} (hs : S ⊆ b.1) :
    (∑ r ∈ S, (row N b.2 (mark N) r - row N b.2 (price N) r)) ≤ H N / 10^241 := by
  obtain ⟨ha,ht⟩ := mem_product.mp (mem_filter.mp hb.1).1
  have h1 := (hs.trans (mem_powerset.mp ha)).trans (show small N ⊆ support N from filter_subset _ _)
  have h2 := (mem_powerset.mp ht).trans ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
  have hu := (abs_le.mp (Annulus94.upper_approx hn he h1 h2 hb.2.1)).2
  rw [sum_sub_distrib,rows,rows,← sum_sub_distrib]
  refine (sum_le_sum fun x hx => pointwise hn he hb
    (show x ∈ cell N b from filter_subset_filter _ (product_subset_product hs (Subset.refl b.2)) hx)).trans ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold A88N05.region at hu
  linarith only [hu]

theorem cap_bound (hn : threshold ≤ N) (he : Even N) (hb : regular N b) :
    ((survivors N b).card:ℝ) ≤ cap N b := by
  let f := row N b.2 (mark N)
  let g := row N b.2 (price N)
  let A := b.1.filter fun r => g r < f r
  have ha := aggregate hn he hb (show A ⊆ b.1 from filter_subset _ _)
  change (∑ r ∈ A, (f r - g r)) ≤ _ at ha
  unfold A at ha
  rw [sum_filter] at ha
  rw [← marked,cap]
  unfold cell
  rw [← rows]
  refine le_trans ?_ (add_le_add le_rfl ha)
  rw [← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have hsub : ({r} : Finset ℕ) ⊆ b.1 := singleton_subset_iff.mpr hr
  have ht := mem_product.mp (mem_filter.mp hb.1).1
  have hb' : regular N ({r},b.2) :=
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr
      (hsub.trans (mem_powerset.mp ht.1)),ht.2⟩,Or.inr hb.2.1⟩,
      hb.2.1,fun _ h => hb.2.2.1 _ (hsub h),hb.2.2.2⟩
  have h : f r ≤ (packing N ({r},b.2):ℝ) :=
    (marked N ({r},b.2)).trans_le (Nat.cast_le.mpr (packing_bound hn he hb'))
  change f r ≤ min _ (g r) + _
  split <;> rw [min_def] <;> split <;> linarith

theorem large_bound (hn : threshold ≤ N) (he : Even N) :
    ∃ b, regular N b ∧ (cell N b).Nonempty ∧
      0.62635 * ((N:ℝ) / log N) < ((cell N b).card:ℝ) ∧
      (survivors N b).card ≤ packing N b ∧
      ((survivors N b).card:ℝ) ≤ cap N b := by
  obtain ⟨b,hb,h⟩ := large_cut hn
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  exact ⟨b,hb,card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) h)),
    h,packing_bound hn he hb,cap_bound hn he hb⟩

theorem positive (hn : threshold ≤ N) (he : Even N) (hb : regular N b)
    (h : cap N b + 1.101e-219 * H N ≤ demand N b) : 0 < D b170 N :=
  Local99.positive hn he hb.1 ((add_le_add (cap_bound hn he hb) le_rfl).trans h)

theorem count (hn : threshold ≤ N) (he : Even N) (hb : regular N b)
    (h : cap N b + (3439258/10^12 + 1.101e-219) * H N ≤ demand N b) :
    3439258/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [Local99.margin hn he hb.1, cap_bound hn he hb,h]
end Article169.A100N01

