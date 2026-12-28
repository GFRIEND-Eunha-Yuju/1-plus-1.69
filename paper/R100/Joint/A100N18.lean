import Local99
import A99N18

/-! Local least-pair moments and exact crossing correction for four primes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A100N18
open Finset Real
open A96N11 (Block cell)
open A97N11 (cuts cell_sub)
open A99N08 (survivors demand)
open C86N05 (rem)
open B95N17 (Quad actual left large)
open B95N16 (grid weight)
open A99N18 (fiber pairs six pins four unique_b unique_q energy)
variable {N m : ℕ} {B : Block} {x : ℕ × ℕ} {U : Finset Quad}

def cross (U : Finset Quad) (x : ℕ × ℕ) :=
  ((fiber U x) ×ˢ (fiber U x)).filter fun p ↦
    p.1.1.2 = p.2.2.2 ∨ p.1.2.2 = p.2.1.2

theorem pair_exact (hu : U ⊆ actual N) (x : ℕ × ℕ) :
    (fiber U x).card ^ 2 =
      (pairs U x).card + ((fiber U x).card + (cross U x).card) := by
  let F := fiber U x
  let D := (F ×ˢ F).filter fun p ↦ p.1 = p.2
  have hd : D.card = F.card := by
    have e : D = F.image (fun y ↦ (y,y)) := by ext p; simp [D]; grind
    rw [e,card_image_of_injective _ (fun y z h ↦ congrArg Prod.fst h)]
  have h : ((F ×ˢ F).filter fun p ↦ ¬six p.1 p.2) = D ∪ cross U x := by
    ext ⟨y,z⟩
    simp only [D,cross,F,mem_filter,mem_union,mem_product]
    by_cases hy : y ∈ fiber U x
    · by_cases hz : z ∈ fiber U x
      · have e := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
        have ea : y.1.1 = z.1.1 := (Prod.mk.inj (show (y.1.1,y.2.1) = (z.1.1,z.2.1) from e)).1
        have er : y.2.1 = z.2.1 := congrArg Prod.snd e
        have a := (four (hu (mem_filter.mp hy).1)).2.2.2.2.2.2.1
        have b := (four (hu (mem_filter.mp hz).1)).2.2.2.2.2.2.1
        have j := unique_b hu hy hz
        have k := unique_q hu hy hz
        rw [← ea,← er] at b
        simp [six,hy,hz] at a b ⊢
        grind
      simp [hz]
    simp [hy]
  have dis : Disjoint D (cross U x) := by
    apply disjoint_left.mpr
    rintro ⟨y,z⟩ hy hz
    have e : y = z := (mem_filter.mp hy).2
    subst z
    have a := (four (hu (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).1)).2.2.2.2.2.2.1
    have f : y.1.2 = y.2.2 ∨ y.2.2 = y.1.2 := (mem_filter.mp hz).2
    simp at a
    grind
  have eq := card_filter_add_card_filter_not (s:=F ×ˢ F) (fun p ↦ six p.1 p.2)
  rw [h,card_union_of_disjoint dis,hd,card_product,← sq] at eq
  exact eq.symm

#print axioms pair_exact

def values (N : ℕ) (B : Block) := (survivors N B).image (rem N)
def low (N : ℕ) (B : Block) := (actual N).filter fun y ↦ left y ∈ values N B
def high (N : ℕ) (B : Block) := (values N B).filter fun m ↦
  m.Coprime N ∧ 3 ≤ m.primeFactorsList.length
def dirty (N : ℕ) (B : Block) := (values N B).filter fun m ↦ ¬m.Coprime N

theorem inside (hn : threshold ≤ N) (hb : B ∈ cuts N) (hm : m ∈ values N B) :
    m ∈ Square94.rest N ∧ (m.primeFactorsList.length = 2 → m.Coprime N) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hc,hs,hq,hu⟩ := mem_filter.mp hx
  refine ⟨?_,hu⟩
  rw [A95N19.exact_cover hn]
  exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨cell_sub hb hc,hs⟩,hq⟩))

theorem split (hn : threshold ≤ N) (hb : B ∈ cuts N) :
    (survivors N B).card ≤ (low N B).card + (high N B).card + (dirty N B).card := by
  have hv : (values N B).card = (survivors N B).card :=
    card_image_of_injOn ((Composite94.residue_injective hn).mono
      ((filter_subset _ _).trans (cell_sub hb)))
  have h : values N B ⊆ ((low N B).image left ∪ high N B) ∪ dirty N B := by
    intro m hm
    by_cases hc : m.Coprime N
    · apply mem_union_left
      obtain ⟨hr,hu⟩ := inside hn hb hm
      obtain ⟨ha,hp⟩ := mem_filter.mp (mem_filter.mp hr).1
      have hl := (mem_Icc.mp (((Distinct94.shape hn ha).2.2.resolve_left hp).2.1)).1
      by_cases he : m.primeFactorsList.length = 2
      · have hg : m ∈ B95N17.good N :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hr,he⟩,hu he⟩
        rw [← B95N17.image hn] at hg
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hy,hm⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hm,hc,by omega⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,hc⟩)
  rw [← hv]
  exact ((card_le_card h).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)) le_rfl)

theorem dirty_bound (hn : threshold ≤ N) (hb : B ∈ cuts N) :
    ((dirty N B).card:ℝ) ≤ 5*(N:ℝ)/(N:ℝ)^(1/6:ℝ) := by
  let s (p : ℕ) := (range N).filter fun e ↦ p ∣ e+1
  have data {m : ℕ} (hm : m ∈ dirty N B) :
      1 < m ∧ m < N ∧ m ∈ Distinct94.accepted N := by
    have h := (inside hn hb (mem_filter.mp hm).1).1
    obtain ⟨ha,hp⟩ := mem_filter.mp (mem_filter.mp h).1
    have t := Distinct94.shape hn ha
    exact ⟨(t.2.2.resolve_left hp).1,t.1,ha⟩
  have h : (dirty N B).card ≤ ((large N).biUnion s).card := by
    apply card_le_card_of_injOn (fun m ↦ m-1)
    · intro m hm
      obtain ⟨hp,hl,ha⟩ := data hm
      obtain ⟨p,pr,hd,hn'⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hm).2
      have hy : p ∈ large N := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hn',by omega⟩,
        B95N17.right_large hn ha pr (Nat.dvd_sub hn' hd)⟩
      exact mem_biUnion.mpr ⟨p,hy,mem_filter.mpr ⟨mem_range.mpr (show m-1 < N by omega),
        by rw [Nat.sub_add_cancel hp.le]; exact hd⟩⟩
    intro m hm n hn' e
    have ha := (data hm).1
    have hb' := (data hn').1
    change m-1 = n-1 at e
    omega
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h.trans card_biUnion_le)
  rw [Nat.cast_sum] at hu
  refine hu.trans (le_trans (b:=∑ _p ∈ large N, (N:ℝ)/(N:ℝ)^(1/6:ℝ)) ?_ ?_)
  · refine sum_le_sum fun p hp ↦ ?_
    unfold s
    rw [Nat.card_multiples]
    exact Nat.cast_div_le.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (mem_filter.mp hp).2.le)
  rw [sum_const,nsmul_eq_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast B95N17.large_card hn) (by positivity)

#print axioms split
#print axioms dirty_bound

open A95N10 (d S P top logpos)
open V04 (size)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

def band (N : ℕ) := C86N05.strip N d 0.416667

def key (m : ℕ) := (m.primeFactorsList.take 2).prod

theorem least_pair (hn : threshold ≤ N) (hb : B ∈ cuts N) (hm : m ∈ high N B) :
    key m ∈ S N ∧ ∃ a b c : ℕ, ∃ l : List ℕ,
      m.primeFactorsList = a :: b :: c :: l ∧ a < b ∧ b < c ∧ key m = a*b ∧
      size N a + size N b ≤ 2/3 ∧ a ∈ band N ∧ b ∈ band N ∧
      ∀ x ∈ survivors N B, rem N x = m → [a,b,x.1,x.2].Nodup := by
  obtain ⟨hv,hcop,hlen⟩ := mem_filter.mp hm
  obtain ⟨hc,hs⟩ := mem_filter.mp (inside hn hb hv).1
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  obtain ⟨hl,_,h⟩ := Distinct94.shape hn ha
  obtain ⟨h0,_,hz⟩ := h.resolve_left hp
  have hne : m ≠ 0 := by omega
  obtain ⟨a,b,c,l,e⟩ : ∃ a b c : ℕ, ∃ l : List ℕ, m.primeFactorsList = a::b::c::l := by
    cases e : m.primeFactorsList with
    | nil => simp [e] at hlen
    | cons a t =>
      cases t with
      | nil => simp [e] at hlen
      | cons b t =>
        cases t with
        | nil => simp [e] at hlen
        | cons c l => exact ⟨a,b,c,l,rfl⟩
  have hsort := (Nat.primeFactorsList_sorted m).pairwise
  rw [e] at hsort
  rw [Nat.squarefree_iff_nodup_primeFactorsList hne,e] at hs
  have hab : a < b := lt_of_le_of_ne ((List.pairwise_cons.mp hsort).1 b (by simp))
    (fun eq ↦ (List.nodup_cons.mp hs).1 (by simp [eq]))
  have hbc : b < c := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp))
    (fun eq ↦ (List.nodup_cons.mp (List.nodup_cons.mp hs).2).1 (by simp [eq]))
  have entry (t : ℕ) (ht : t ∈ m.primeFactorsList) :
      t ∈ primes N ∧ d ≤ size N t := by
    have pr := Nat.prime_of_mem_primeFactorsList ht
    have hd := ((Nat.mem_primeFactorsList hne).mp ht).2
    have hn0 : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
    have hlog := log_le_log (rpow_pos_of_pos hn0 _) (hz t ht)
    rw [log_rpow hn0] at hlog
    exact ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (by omega) hd).trans_lt hl),pr⟩,
      (le_div_iff₀ (logpos hn)).mpr hlog⟩
  obtain ⟨pa,xa⟩ := entry a (by simp [e])
  obtain ⟨pb,xb⟩ := entry b (by simp [e])
  obtain ⟨pc,xc⟩ := entry c (by simp [e])
  have hpa := Nat.cast_pos (α:=ℝ) |>.mpr (mem_filter.mp pa).2.pos
  have hpb := Nat.cast_pos (α:=ℝ) |>.mpr (mem_filter.mp pb).2.pos
  have hpc := Nat.cast_pos (α:=ℝ) |>.mpr (mem_filter.mp pc).2.pos
  have hmul : a*b*c ∣ m := by
    have hd := Nat.prod_primeFactorsList hne
    rw [e] at hd
    exact ⟨l.prod,by simpa [mul_assoc] using hd.symm⟩
  have sum : size N a + size N b + size N c ≤ 1 := by
    have hle := (Nat.le_of_dvd (by omega) hmul).trans hl.le
    unfold size
    rw [← add_div,← add_div,div_le_iff₀ (logpos hn),one_mul,← log_mul hpa.ne' hpb.ne',
      ← log_mul (mul_pos hpa hpb).ne' hpc.ne',← Nat.cast_mul,← Nat.cast_mul]
    exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (mem_filter.mp pa).2.pos (mem_filter.mp pb).2.pos) (mem_filter.mp pc).2.pos)) (Nat.cast_le.mpr hle)
  have ha' : a ∈ A95N10.P N := mem_filter.mpr ⟨pa,xa,by unfold A95N10.top; linarith only [sum,xb,xc]⟩
  have hb' : b ∈ A95N10.P N := mem_filter.mpr ⟨pb,xb,by unfold A95N10.top; linarith only [sum,xa,xc]⟩
  have hk : key m = a*b := by simp [key,e]
  refine ⟨mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha',hb'⟩,hab.ne,
    show size N a + size N b ≤ 1-d by linarith only [sum,xc]⟩,hk.symm⟩,
    a,b,c,l,e,hab,hbc,hk,?_,?_,?_,?_⟩
  · have h1 : size N a ≤ size N b := div_le_div_of_nonneg_right
      (log_le_log hpa (Nat.cast_le.mpr hab.le)) (logpos hn).le
    have h2 : size N b ≤ size N c := div_le_div_of_nonneg_right
      (log_le_log hpb (Nat.cast_le.mpr hbc.le)) (logpos hn).le
    linarith only [sum,h1,h2]
  · refine mem_filter.mpr ⟨pa,xa,?_⟩
    have h1 : size N a ≤ size N b := div_le_div_of_nonneg_right
      (log_le_log hpa (Nat.cast_le.mpr hab.le)) (logpos hn).le
    change size N a ≤ 0.416667
    unfold d at xc
    linarith only [h1,sum,xc]
  · refine mem_filter.mpr ⟨pb,xb,?_⟩
    have h2 : size N b ≤ size N c := div_le_div_of_nonneg_right
      (log_le_log hpb (Nat.cast_le.mpr hbc.le)) (logpos hn).le
    change size N b ≤ 0.416667
    unfold d at xa
    linarith only [h2,sum,xa]
  intro x hx he
  obtain ⟨hx',hu⟩ := mem_filter.mp (cell_sub hb (mem_filter.mp hx).1)
  obtain ⟨hr,hq⟩ := mem_product.mp hx'
  have hlt := (Cover94.fits hn hr hq).1
  have avoid (p : ℕ) (hpm : p ∈ m.primeFactorsList) : p ≠ x.1 ∧ p ≠ x.2 := by
    have hd := (Nat.mem_primeFactorsList hne).mp hpm
    have hnd : ¬p ∣ x.1*x.2 := by
      intro hd'
      have hdn : p ∣ N := by
        have hh := dvd_add hd.2 hd'
        rw [← he,rem,Nat.sub_add_cancel hu] at hh
        exact hh
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hd.1,hd.2,hdn⟩) hcop
    exact ⟨fun t ↦ hnd (t.symm ▸ dvd_mul_right _ _),fun t ↦ hnd (t.symm ▸ dvd_mul_left _ _)⟩
  have h₁ := avoid a (by simp [e])
  have h₂ := avoid b (by simp [e])
  simp [hab.ne,hlt.ne,h₁.1,h₁.2,h₂.1,h₂.2]

#print axioms least_pair

def correction (U : Finset Quad) (G : Finset (ℕ × ℕ)) : ℝ :=
  ∑ x ∈ G, weight x * (((fiber U x).card:ℝ) + (cross U x).card)

theorem corrected (hu : U ⊆ actual N) (G : Finset (ℕ × ℕ)) :
    energy U G + correction U G = ∑ x ∈ G, weight x * ((fiber U x).card:ℝ)^2 := by
  unfold energy correction
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_add]
  congr 1
  exact_mod_cast (pair_exact hu x).symm

theorem correction_le (hn : threshold ≤ N) (hu : U ⊆ actual N) :
    correction U (grid N) ≤ 3 * (H N / 10^150) * U.card := by
  have hs : ∀ y ∈ U, pins y ∈ grid N := fun _ hy ↦ A99N18.locate hn (hu hy)
  have total : (∑ x ∈ grid N, ((fiber U x).card:ℝ)) = (U.card:ℝ) := by
    simpa [fiber] using sum_fiberwise_of_maps_to hs (fun _ ↦ (1:ℝ))
  rw [← total,mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have e := pair_exact hu x
  have i := A99N18.pair_count hu x
  have h : ((fiber U x).card:ℝ) + (cross U x).card ≤ 3 * (fiber U x).card := by
    exact_mod_cast (show (fiber U x).card + (cross U x).card ≤ 3 * (fiber U x).card by omega)
  have hw : 0 ≤ weight x := by unfold weight; positivity
  linarith only [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_right (B95N16.weight_le hn hx)
      (Nat.cast_nonneg (α:=ℝ) (fiber U x).card)]

private theorem moment {α : Type} (G : Finset α) (w f : α → ℝ)
    (hw : ∀ x ∈ G, 0 < w x) (c : ℝ) (hc : 0 < c)
    (hh : (∑ x ∈ G, 1 / w x) ≤ c) :
    (∑ x ∈ G, f x)^2 ≤ c * ∑ x ∈ G, w x * (f x)^2 := by
  let t := ∑ x ∈ G, f x
  have h : ∀ x ∈ G, 2*c*t*f x ≤ c^2 * (w x * (f x)^2) + t^2 * (1 / w x) := by
    intro x hx
    have hp := hw x hx
    rw [← mul_le_mul_iff_right₀ hp,mul_add,← mul_assoc _ (t^2),mul_one_div,
      mul_div_cancel_left₀ _ hp.ne']
    linarith only [sq_nonneg (c * w x * f x - t)]
  have a := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at a
  apply (mul_le_mul_iff_right₀ hc).mp
  unfold t at *
  linarith only [a,mul_le_mul_of_nonneg_left hh (sq_nonneg (∑ x ∈ G, f x))]

theorem four_moment (hn : threshold ≤ N) (hu : U ⊆ actual N) :
    (U.card:ℝ)^2 ≤ 0.993648 * (energy U (grid N) + correction U (grid N)) := by
  have hs : ∀ y ∈ U, pins y ∈ grid N := fun _ hy ↦ A99N18.locate hn (hu hy)
  have total : (∑ x ∈ grid N, ((fiber U x).card:ℝ)) = (U.card:ℝ) := by
    simpa [fiber] using sum_fiberwise_of_maps_to hs (fun _ ↦ (1:ℝ))
  rw [corrected hu,← total]
  refine moment _ _ _ ?_ _ (by norm_num) (B95N16.harmonic hn)
  intro x hx
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  exact mul_pos (Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hp).1).2.pos)
    (Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hq).1).2.pos)

def bucket (N : ℕ) (B : Block) (s : ℕ) := (high N B).filter fun m ↦ key m = s
def mass (N : ℕ) (B : Block) : ℝ :=
  ∑ s ∈ S N, (s:ℝ) * ((bucket N B s).card:ℝ)^2

theorem high_moment (hn : threshold ≤ N) (hb : B ∈ cuts N) :
    ((high N B).card:ℝ)^2 ≤ 0.711 * mass N B := by
  have hs : ∀ m ∈ high N B, key m ∈ S N := fun _ hm ↦ (least_pair hn hb hm).1
  have total : (∑ s ∈ S N, ((bucket N B s).card:ℝ)) = ((high N B).card:ℝ) := by
    simpa [bucket] using sum_fiberwise_of_maps_to hs (fun _ ↦ (1:ℝ))
  rw [← total]
  exact moment (S N) (fun s ↦ (s:ℝ)) (fun s ↦ (bucket N B s).card)
    (fun _ h ↦ Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp (A95N10.info hn h).1).1))
    _ (by norm_num) (A95N10.half hn)

#print axioms correction_le
#print axioms four_moment
#print axioms high_moment

def keys (N : ℕ) (B : Block) := (high N B).image key

private theorem log_band : log (0.416667 / d) ≤ 0.91630 := by
  rw [Real.log_le_iff_le_exp (by norm_num [d])]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.91630) 12)
  norm_num [sum_range_succ,Nat.factorial,d]

theorem harmonic (hn : threshold ≤ N) (hb : B ∈ cuts N) :
    (∑ s ∈ keys N B, (1:ℝ)/s) ≤ 0.41981 := by
  let R := band N ×ˢ band N
  let f := A95N10.prod
  let T := R.filter fun x ↦ f x ∈ keys N B
  have h : 2 * (∑ s ∈ keys N B, (1:ℝ)/s) ≤ ∑ x ∈ T, (1:ℝ)/f x := by
    rw [mul_sum,← sum_fiberwise_of_maps_to (g:=f) (t:=keys N B)
      (fun x hx ↦ (mem_filter.mp hx).2) (fun x ↦ (1:ℝ)/f x)]
    refine sum_le_sum fun s hs ↦ ?_
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
    obtain ⟨_,a,b,c,l,_,hab,_,hk,_,ha,hb',_⟩ := least_pair hn hb hm
    have he : f (a,b) = key m := hk.symm
    have he' : f (b,a) = key m := (Nat.mul_comm b a).trans hk.symm
    have hkm : key m ∈ keys N B := mem_image_of_mem _ hm
    have hsub : {(a,b),(b,a)} ⊆ T.filter (fun x ↦ f x = key m) := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb'⟩,he.symm ▸ hkm⟩,he⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb',ha⟩,he'.symm ▸ hkm⟩,he'⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity))
    rw [sum_insert (by simp [hab.ne]),sum_singleton,he,he',two_mul]
  have hh : (∑ p ∈ band N, (1:ℝ)/p) ≤ 0.916301 := by
    unfold band
    linarith only [A95N10.reciprocal hn (by norm_num [d] : d ≤ 0.416667),log_band]
  have hq := mul_le_mul hh hh (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  have hd : (∑ x ∈ R, (1:ℝ)/f x) ≤ 0.916301 * 0.916301 := by
    unfold R f A95N10.prod
    rw [sum_product]
    rw [sum_mul] at hq
    refine le_trans ?_ hq
    refine sum_le_sum fun p _ ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun q _ ↦ by simp [one_div,mul_comm]
  have ht : T ⊆ R := filter_subset _ _
  have k := h.trans (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ by positivity))
  linarith only [k,hd]

theorem sharp (hn : threshold ≤ N) (hb : B ∈ cuts N) :
    ((high N B).card:ℝ)^2 ≤ 0.41981 * mass N B := by
  have hs : ∀ m ∈ high N B, key m ∈ keys N B := fun _ hm ↦ mem_image_of_mem _ hm
  have sub : keys N B ⊆ S N := by
    intro s h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact (least_pair hn hb hm).1
  have total : (∑ s ∈ keys N B, ((bucket N B s).card:ℝ)) = ((high N B).card:ℝ) := by
    simpa [bucket] using sum_fiberwise_of_maps_to hs (fun _ ↦ (1:ℝ))
  rw [← total]
  refine (moment (keys N B) (fun s ↦ (s:ℝ)) (fun s ↦ (bucket N B s).card)
    (fun _ h ↦ Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp (A95N10.info hn (sub h)).1).1))
    _ (by norm_num) (harmonic hn hb)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)) (by norm_num)

#print axioms harmonic
#print axioms sharp

open private Article169.B95N16.tiny from B95N16

theorem dirty_tiny (hn : threshold ≤ N) (hb : B ∈ cuts N) :
    ((dirty N B).card:ℝ) ≤ H N / 10^150 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  refine (dirty_bound hn hb).trans (le_trans ?_ (Sector.tiny_bound hn))
  apply Article169.B95N16.tiny hn (by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hp.ne',log_rpow hp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),Grid80.tall hn]

def bound (N : ℕ) (B : Block) : ℝ :=
  Real.sqrt (0.993648 * (energy (low N B) (grid N) + correction (low N B) (grid N))) +
  Real.sqrt (0.41981 * mass N B) + H N / 10^150

theorem local_upper (hn : threshold ≤ N) (hb : B ∈ cuts N) :
    ((survivors N B).card:ℝ) ≤ bound N B := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (split hn hb)
  push_cast at h
  have hl := four_moment hn (show low N B ⊆ actual N from filter_subset _ _)
  refine h.trans (add_le_add (add_le_add ?_ ?_) (dirty_tiny hn hb))
  · simpa only [Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) (low N B).card)] using
      Real.sqrt_le_sqrt hl
  simpa only [Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) (high N B).card)] using
    Real.sqrt_le_sqrt (sharp hn hb)

theorem simultaneous (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (∀ B ∈ cuts N, demand N B + A99N12.Fine.shellCash N / 2 +
        (A93N10.hits N).card + (A95N18.supplement N).card <
        bound N B + (3439258/10^12 + 1.101e-219) * H N) ∧
    0.765 * (H N)^2 + 1.7559 * H N *
      A97N18.gain N (A97N18.band N (1/6) A97N18.top) < energy (actual N) (grid N) := by
  refine ⟨?_,A99N18.required_full hn he hd⟩
  intro B hb
  linarith only [local_upper hn hb,Local99.local_count hn he hb,hd]

theorem article
    (h : ∀ N : ℕ, Even N → threshold ≤ N → ∃ B ∈ cuts N,
      bound N B + (3439258/10^12 + 1.101e-219) * H N ≤
        demand N B + A99N12.Fine.shellCash N / 2 +
        (A93N10.hits N).card + (A95N18.supplement N).card) : Statement312 := by
  intro N he hn
  obtain ⟨B,hb,hm⟩ := h N he hn
  linarith only [local_upper hn hb,Local99.local_count hn he hb,hm]

#print axioms local_upper
#print axioms simultaneous
#print axioms article

/-- Ordered pairs of distinct high-rank residues with the same two least primes. -/
def collisions (N : ℕ) (B : Block) : ℝ :=
  ∑ s ∈ S N, (s:ℝ) * ((bucket N B s).offDiag.card:ℝ)

theorem off_diagonal (hn : threshold ≤ N) (hb : B ∈ cuts N) :
    ((high N B).card:ℝ)^2 ≤
      0.41981 * (collisions N B + (H N / 10^150) * (high N B).card) := by
  have hs : ∀ m ∈ high N B, key m ∈ S N := fun _ hm ↦ (least_pair hn hb hm).1
  have total : (∑ s ∈ S N, ((bucket N B s).card:ℝ)) = ((high N B).card:ℝ) := by
    simpa [bucket] using sum_fiberwise_of_maps_to hs (fun _ ↦ (1:ℝ))
  refine (sharp hn hb).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold mass collisions
  rw [← total,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s h ↦ ?_
  have hi := A95N10.info hn h
  have hpos : 0 < (s:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hi.1).1)
  have hw : (s:ℝ) ≤ H N / 10^150 := by
    refine (Article169.B95N16.tiny hn hpos ?_).trans (Sector.tiny_bound hn)
    have hi' := hi.2.2.1
    unfold A95N10.u d at hi'
    have hh : size N s ≤ 0.92 := by linarith only [hi']
    exact (div_le_iff₀ (logpos hn)).mp hh
  have hq : ((bucket N B s).card:ℝ)^2 ≤
      ((bucket N B s).offDiag.card:ℝ) + (bucket N B s).card := by
    have hle := le_refl (bucket N B s).offDiag.card
    rw [offDiag_card] at hle
    rw [sq,offDiag_card]
    exact_mod_cast Nat.sub_le_iff_le_add.mp hle
  refine (mul_le_mul_of_nonneg_left hq hpos.le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (by positivity))

#print axioms off_diagonal
end Article169.A100N18
