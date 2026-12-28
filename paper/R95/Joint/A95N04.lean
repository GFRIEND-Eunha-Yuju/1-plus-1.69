import Square94

/-! Switch each squarefree four-prime product to a triple product and a
distinguished large prime. The complement need only survive the sieve.
The three remaining log sizes lie in a simplex. Cumulative Mertens bounds
control its weighted volume, with the endpoint errors absorbed in d. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A95N04
open Finset Real
open A88N05 (region partners PrimeBand)
open A90N09.Joint (payment weight cutPrimes)
open GoldbachBelowTwo.Sieve
open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
local notation "ω" => Article169.BE13.w
variable {N p q r m : ℕ}
def a : ℝ := 0.16666666666666666666
def z (N p : ℕ) := log p / log N
def B (N : ℕ) := (range (N+1)).filter fun p : ℕ => p.Prime ∧ a ≤ z N p
def S (N : ℕ) := (range (N+1)).filter fun m : ℕ =>
  (∏ p ∈ m.primeFactors, p) = m ∧ m.primeFactors.card = 3 ∧ m.primeFactors ⊆ B N

private theorem lp (hn : threshold ≤ N) : 0 < log N := by linarith [Grid80.tall hn]
private theorem wn (N p : ℕ) : 0 ≤ ω N p :=
  div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) (log_natCast_nonneg _)

def d : ℝ := 0.166666666665
private theorem mass (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ B N)
    {b : ℝ} (hb : d ≤ b) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, ω N p) ≤ b-d := by
  rcases s.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · rw [sum_empty]; exact sub_nonneg.mpr hb
  have hL := lp hn
  have h0 : 0 ≤ (0.166666666666:ℝ)*log N := by positivity
  have hab := ((mem_filter.mp (hs hp)).2.2).trans (hu p hp)
  unfold a at hab
  have h1 := mul_le_mul_of_nonneg_right (show (0.166666666666:ℝ) ≤ b by linarith only [hab]) hL.le
  have hsub : s ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N 0.166666666666 := by
    intro p hp
    obtain ⟨_,hp',hl⟩ := mem_filter.mp (hs hp)
    rw [mem_sdiff,Article169.BE13.cut_mem hp',Article169.BE13.cut_mem hp']
    refine ⟨(div_le_iff₀ hL).mp (hu p hp),not_le.mpr ((lt_div_iff₀ hL).mp ?_)⟩
    exact lt_of_lt_of_le (by norm_num [a] : (0.166666666666:ℝ) < a) hl
  have hm : Article169.BE13.cut N 0.166666666666 ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h1))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => wn N p)).trans ?_
  rw [sum_sdiff_eq_sub hm]
  simp only [Article169.BE13.w,← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (0.166666666666*log N)) / log N ≤ _
  rw [div_le_iff₀ hL]
  unfold d
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans h1)).2,Grid80.tall hn]

/-- Integrate the decreasing affine and quadratic kernels by adding a
largest prime last. The unfilled interval is retained in the induction. -/
private theorem moments (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ B N)
    {b : ℝ} (_hb : d ≤ b) (hu : ∀ p ∈ s, z N p ≤ b) :
    2*(∑ p ∈ s, ω N p * (b-z N p)) + (b-d-∑ p ∈ s, ω N p)^2 ≤ (b-d)^2 ∧
    3*(∑ p ∈ s, ω N p * (b-z N p)^2) + (b-d-∑ p ∈ s, ω N p)^3 ≤ (b-d)^3 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|h
    · simp
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) h
    obtain ⟨h1,h2⟩ := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      (fun _ h => hu _ (mem_of_mem_erase h))
    have ha : d ≤ z N p := le_trans (by norm_num [d,a] : d ≤ a) (mem_filter.mp (hs hp)).2.2
    have ht := mass hn s hs ha hmax
    rw [← add_sum_erase s (ω N) hp] at ht
    let r := b-d-(ω N p + ∑ q ∈ s.erase p, ω N q)
    have hr : b-z N p ≤ r := by unfold r; linarith only [ht]
    have hz := sub_nonneg.mpr (hu p hp)
    have hw := wn N p
    have hr' := hz.trans hr
    have hq := pow_le_pow_left₀ hz hr 2
    have eq : b-d-(∑ q ∈ s.erase p, ω N q) = r + ω N p := by unfold r; ring
    rw [eq] at h1 h2
    rw [← add_sum_erase s (ω N) hp,← add_sum_erase s (fun p => ω N p * (b-z N p)) hp,
      ← add_sum_erase s (fun p => ω N p * (b-z N p)^2) hp]
    rw [show b-d-(ω N p + ∑ q ∈ s.erase p, ω N q) = r from rfl]
    constructor
    · linarith only [h1,mul_le_mul_of_nonneg_left hr hw,sq_nonneg (ω N p)]
    linarith only [h2,mul_le_mul_of_nonneg_left hq hw,
      mul_nonneg hr' (sq_nonneg (ω N p)),pow_nonneg hw 3]


def slice (N : ℕ) (b : ℝ) := (B N).filter fun p => z N p ≤ b
def A (_N : ℕ) := 1-3*d
def D (N p : ℕ) := 1-2*d-z N p
def E (N p q : ℕ) := 1-d-z N p-z N q

private theorem large (hp : p ∈ B N) : d ≤ z N p :=
  le_trans (by norm_num [a,d] : d ≤ a) (mem_filter.mp hp).2.2

theorem simplex (hn : threshold ≤ N) :
    (∑ p ∈ slice N (A N), ∑ q ∈ slice N (D N p), ∑ r ∈ slice N (E N p q),
      ω N p * (ω N q * ω N r)) ≤ (1-4*d)^3/6 := by
  have h1 : ∀ p ∈ slice N (A N), (∑ q ∈ slice N (D N p), ∑ r ∈ slice N (E N p q),
      ω N p * (ω N q * ω N r)) ≤ ω N p * (A N-z N p)^2 / 2 := by
    intro p hp
    have hb := (mem_filter.mp hp).2
    have hd : d ≤ D N p := by unfold D; unfold A at hb; linarith only [hb]
    have h := (moments hn (slice N (D N p)) (filter_subset _ _) hd
      (fun _ h => (mem_filter.mp h).2)).1
    have hq : (∑ q ∈ slice N (D N p), ∑ r ∈ slice N (E N p q), ω N q * ω N r) ≤
        ∑ q ∈ slice N (D N p), ω N q * (D N p-z N q) := by
      refine sum_le_sum fun q hq => ?_
      have hu := (mem_filter.mp hq).2
      have he : d ≤ E N p q := by unfold E; unfold D at hu; linarith only [hu]
      rw [← mul_sum,show D N p-z N q = E N p q-d by unfold D E; ring]
      exact mul_le_mul_of_nonneg_left (mass hn _ (filter_subset _ _) he
        (fun _ h => (mem_filter.mp h).2)) (wn N q)
    simp only [← mul_sum] at hq ⊢
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (wn N p)
    rw [show A N-z N p = D N p-d by unfold A D; ring]
    linarith only [hq,h,sq_nonneg (D N p-d-∑ q ∈ slice N (D N p), ω N q)]
  have hb : d ≤ A N := by norm_num [d,A]
  have h := (moments hn (slice N (A N)) (filter_subset _ _) hb
    (fun _ h => (mem_filter.mp h).2)).2
  have hs := mass hn (slice N (A N)) (filter_subset _ _) hb (fun _ h => (mem_filter.mp h).2)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_div,show 1-4*d = A N-d by unfold A; ring]
  linarith only [h,pow_nonneg (sub_nonneg.mpr hs) 3]

private theorem floor4 {x y t u : ℝ} (hx : d ≤ x) (hy : d ≤ y) (ht : d ≤ t) (hu : d ≤ u)
    (hs : x+y+t+u = 1) : 1.00002 ≤ 432.008641 * (x*y*t*u) := by
  have hd : 0 ≤ d := by norm_num [d]
  have e : d*(x+y-d) ≤ x*y := by linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have f : d*(x+y+t-2*d) ≤ (x+y-d)*t := by
    linarith only [mul_nonneg (show 0 ≤ x+y-d-d by linarith only [hx,hy]) (sub_nonneg.mpr ht)]
  have g : d*(1-3*d) ≤ (x+y+t-2*d)*u := by
    rw [← hs]
    linarith only [mul_nonneg (show 0 ≤ x+y+t-2*d-d by linarith only [hx,hy,ht]) (sub_nonneg.mpr hu)]
  have he := mul_le_mul_of_nonneg_right e (mul_nonneg (hd.trans ht) (hd.trans hu))
  have hf := mul_le_mul_of_nonneg_right f (mul_nonneg hd (hd.trans hu))
  have hg := mul_le_mul_of_nonneg_right g (sq_nonneg d)
  unfold d at he hf hg
  linarith only [he,hf,hg]

def C (N m : ℕ) := ((partners (B N) N m).card:ℝ)
def K (N : ℕ) := 432.008641 * ((N:ℝ)/log N)

theorem row (hn : threshold ≤ N) (hp : p ∈ B N) (hq : q ∈ B N) (hr : r ∈ B N)
    (hc : (partners (B N) N (p*q*r)).Nonempty) :
    p ∈ slice N (A N) ∧ q ∈ slice N (D N p) ∧ r ∈ slice N (E N p q) ∧
    C N (p*q*r) ≤ K N * (ω N p * (ω N q * ω N r)) := by
  have hL := lp hn
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.1.pos
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hq).2.1.pos
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hr).2.1.pos
  let X := (N:ℝ)/((p:ℝ)*q*r)
  have hx : 0 < X := by unfold X; positivity
  have hu (t : ℕ) (ht : t ∈ partners (B N) N (p*q*r)) : t.Prime ∧ (t:ℝ) ≤ X := by
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    refine ⟨(mem_filter.mp h).2.1,(le_div_iff₀ (by positivity : (0:ℝ)<(p:ℝ)*q*r)).mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h'
  obtain ⟨t,ht⟩ := hc
  have hv : d ≤ log X/log N := (large (mem_filter.mp ht).1).trans
    (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (hu t ht).1.pos) (hu t ht).2) hL.le)
  have hs : z N p+z N q+z N r+log X/log N = 1 := by
    unfold z X
    rw [log_div hN.ne' (by positivity),log_mul (by positivity) hr'.ne',log_mul hp'.ne' hq'.ne']
    field_simp
    ring
  have h1 := large hp
  have h2 := large hq
  have h3 := large hr
  refine ⟨mem_filter.mpr ⟨hp,?_⟩,mem_filter.mpr ⟨hq,?_⟩,mem_filter.mpr ⟨hr,?_⟩,?_⟩
  · unfold A; linarith only [hs,h2,h3,hv]
  · unfold D; linarith only [hs,h3,hv]
  · unfold E; linarith only [hs,hv]
  have ht' := (le_div_iff₀ hL).mp hv
  unfold d at ht'
  have hl : 10^38 ≤ log X := by linarith only [ht',Grid80.tall hn]
  have hu' := A86N16.prime_count (by linarith only [hl,log_le_sub_one_of_pos hx] : 2 ≤ X) hl _ hu
  have hh := mul_le_mul_of_nonneg_right (floor4 h1 h2 h3 hv hs) hx.le
  apply le_of_mul_le_mul_right _ (show 0 < log X by linarith only [hl])
  refine (hu'.trans hh).trans_eq ?_
  unfold K z Article169.BE13.w
  change 432.008641 * (_ * _ * _ * (log X / log N)) * ((N:ℝ)/((p:ℝ)*q*r)) = _
  ring

def triples (N : ℕ) := B N ×ˢ B N ×ˢ B N
def mul3 (x : ℕ × ℕ × ℕ) := x.1*x.2.1*x.2.2

theorem six (hm : m ∈ S N) : 6 ≤ ((triples N).filter fun x => mul3 x = m).card := by
  obtain ⟨_,he,hc,hs⟩ := mem_filter.mp hm
  obtain ⟨i,j,k,hij,hik,hjk,ht⟩ := card_eq_three.mp hc
  rw [ht] at hs he
  have hi := hs (show i ∈ ({i,j,k}:Finset ℕ) by simp)
  have hj := hs (show j ∈ ({i,j,k}:Finset ℕ) by simp)
  have hk := hs (show k ∈ ({i,j,k}:Finset ℕ) by simp)
  simp [hij,hik,hjk] at he
  let f : Finset (ℕ × ℕ × ℕ) := {(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)}
  have h6 : f.card = 6 := by
    simp [f,hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  rw [← h6]
  refine card_le_card fun x hx => ?_
  simp only [f,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [triples,mul3,hi,hj,hk,← he,mul_comm,mul_left_comm]

theorem ordered (N : ℕ) :
    6 * ((region (S N) (B N) N).card:ℝ) ≤ ∑ x ∈ triples N, C N (mul3 x) := by
  have h : (region (S N) (B N) N).card = ∑ m ∈ S N, (partners (B N) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [h,Nat.cast_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x => mul3 x ∈ S N) (triples N)) (fun _ _ _ => Nat.cast_nonneg _))
  rw [← sum_fiberwise_eq_sum_filter]
  refine sum_le_sum fun m hm => ?_
  have he : (∑ x ∈ triples N with mul3 x = m, C N (mul3 x)) =
      ∑ _x ∈ triples N with mul3 _x = m, C N m :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast six hm) (Nat.cast_nonneg _)

theorem volume (hn : threshold ≤ N) :
    6 * ((region (S N) (B N) N).card:ℝ) ≤ K N * ((1-4*d)^3/6) := by
  refine (ordered N).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (simplex hn)
    (show 0 ≤ K N from mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (lp hn).le))))
  simp only [triples,mul3,sum_product,mul_sum,slice,sum_filter]
  refine sum_le_sum fun p hp => ?_
  have push (P : Prop) [Decidable P] (f : ℕ → ℝ) :
      (if P then ∑ i ∈ B N, f i else 0) = ∑ i ∈ B N, if P then f i else 0 := by
    by_cases h : P <;> simp [h]
  simp only [push,← ite_and,mul_sum]
  refine sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
  rcases (partners (B N) N (p*q*r)).eq_empty_or_nonempty with h|h
  · rw [C,h,card_empty,Nat.cast_zero]
    have hK : 0 ≤ K N := mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (lp hn).le)
    apply mul_nonneg hK
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (wn N p) (mul_nonneg (wn N q) (wn N r))
  obtain ⟨h₁,h₂,h₃,hh⟩ := row hn hp hq hr h
  simpa only [(mem_filter.mp h₁).2,(mem_filter.mp h₂).2,(mem_filter.mp h₃).2,true_and,ite_true] using hh

open GoldbachBelowTwo.Lower170
private theorem eligible (hn : threshold ≤ N) (hp : p ∈ B N) :
    Product85.w N < p ∧ ∀ q, weight N q ≠ 0 → p.Coprime q :=
  A90N09.Joint.Flex.eligible hn (mem_filter.mp hp).2.1
    ((le_div_iff₀ (lp hn)).mp (mem_filter.mp hp).2.2)

private theorem band (hn : threshold ≤ N) : PrimeBand (B N) N := by
  constructor
  · intro t ht
    obtain ⟨h,hp,hl⟩ := mem_filter.mp ht
    refine ⟨hp,Nat.le_of_lt_succ (mem_range.mp h),?_⟩
    exact (le_div_iff₀ (lp hn)).mp ((show (0.166633:ℝ) ≤ a by norm_num [a]).trans hl)
  intro i hi j hj t ht hil hlu
  exact mem_filter.mpr ⟨mem_range.mpr (hlu.trans_lt (mem_range.mp (mem_filter.mp hj).1)),ht,
    (mem_filter.mp hi).2.2.trans (div_le_div_of_nonneg_right (log_le_log
      (Nat.cast_pos.mpr (mem_filter.mp hi).2.1.pos) (Nat.cast_le.mpr hil)) (lp hn).le)⟩

def box (N : ℕ) := region (S N) (B N) N
def pay (N : ℕ) := ∑ x ∈ box N, payment N (weight N) x

theorem switched (hn : threshold ≤ N) (he : Even N) :
    pay N ≤ ((8.000000000000000015 + 8.000000000000000015 * (1/10^40)) *
      CN N / log N) * (box N).card + H N / 10^241 := by
  apply A90N09.Joint.Flex.switched _ _ hn he (band hn)
  · intro m hm
    obtain ⟨hu,_,hc,hs⟩ := mem_filter.mp hm
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < m.primeFactors.card by omega)
    obtain ⟨_,hd,hz⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Ioc.mpr ⟨(eligible hn (hs hp)).1.trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd),Nat.le_of_lt_succ (mem_range.mp hu)⟩
  intro q hw
  refine ⟨?_,fun t ht => (eligible hn ht).2 q hw⟩
  intro m hm
  obtain ⟨_,heq,_,hs⟩ := mem_filter.mp hm
  exact heq ▸ (show (∏ p ∈ m.primeFactors, p).Coprime q from
    Nat.Coprime.prod_left fun _ hp => (eligible hn (hs hp)).2 q hw)

private theorem survives (hn : threshold ≤ N) (hm : m ∈ Distinct94.composites N) :
    siftInd (cutPrimes N) (N-m) = 1 := by
  have h : ∃ x ∈ region (Annulus94.support N) (Annulus94.support N) N, C86N05.rem N x = m := by
    rcases mem_union.mp (Ceiling94.cover N hm) with hw|hw
    · obtain ⟨x,hx,e⟩ := mem_image.mp hw
      exact ⟨x,Composite94.wide_sub hn (mem_filter.mp hx).1,e⟩
    obtain ⟨x,hx,e⟩ := mem_image.mp hw
    exact ⟨x,Composite94.shell_sub hn (mem_filter.mp (mem_filter.mp hx).1).1,e⟩
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  rw [C86N05.rem,Nat.sub_sub_self (mem_filter.mp hx).2,siftInd,ite_eq_left]
  intro t ht hd
  have pr := (mem_filter.mp (mem_filter.mp ht).1).2
  have hl := (div_lt_iff₀ (lp hn)).mp (mem_filter.mp ht).2.1
  have no (u : ℕ) (hu : u ∈ Annulus94.support N) (h : t ∣ u) : False := by
    obtain ⟨_,pu,ht'⟩ := mem_filter.mp hu
    have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    have hlog := log_lt_log (rpow_pos_of_pos hN _) ht'
    rw [log_rpow hN,← (Nat.prime_dvd_prime_iff_eq pr pu).mp h] at hlog
    linarith only [hl,hlog,lp hn]
  exact (pr.dvd_mul.mp hd).elim (no _ hp) (no _ hq)

def splitAt (m t : ℕ) := (∏ p ∈ m.primeFactors.erase t, p, t)

private theorem split_mul (hs : Squarefree m) (ht : p ∈ m.primeFactors) :
    (splitAt m p).1 * (splitAt m p).2 = m :=
  (prod_erase_mul _ (fun x => x) ht).trans (Nat.prod_primeFactors_of_squarefree hs)

open Square94 (part)

theorem four (hn : threshold ≤ N) (hm : m ∈ part N 4) :
    (4:ℝ) ≤ ∑ x ∈ box N with x.1*x.2 = m, payment N (weight N) x := by
  obtain ⟨hrest,h4⟩ := mem_filter.mp hm
  obtain ⟨hc,hs⟩ := mem_filter.mp hrest
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  obtain ⟨hl,_,hshape⟩ := Distinct94.shape hn ha
  obtain ⟨hm',_,hb⟩ := hshape.resolve_left hp
  have hd : m.primeFactors.card = 4 := by
    rw [Nat.primeFactors,List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList (by omega : m ≠ 0)).mp hs),h4]
  have hsub : m.primeFactors ⊆ B N := by
    intro t ht
    obtain ⟨pr,hdiv,_⟩ := Nat.mem_primeFactors.mp ht
    have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    have hlog := log_le_log (rpow_pos_of_pos hN _)
      (hb t (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp ht))
    rw [log_rpow hN] at hlog
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd (by omega) hdiv).trans hl.le)),pr,(le_div_iff₀ (lp hn)).mpr hlog⟩
  have into (t : ℕ) (ht : t ∈ m.primeFactors) : splitAt m t ∈ box N := by
    have he := split_mul hs ht
    have hv : (splitAt m t).1 ≤ N :=
      (Nat.le_mul_of_pos_right _ (Nat.prime_of_mem_primeFactors ht).pos).trans (he.trans_le hl.le)
    have hfac : (splitAt m t).1.primeFactors = m.primeFactors.erase t :=
      Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_of_mem_erase h)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hv),?_,?_,?_⟩,
      hsub ht⟩,he.trans_le hl.le⟩
    · rw [hfac]; rfl
    · rw [hfac,card_erase_of_mem ht,hd]
    · rw [hfac]; exact (erase_subset _ _).trans hsub
  rw [show (4:ℝ) = ∑ _ ∈ m.primeFactors, (1:ℝ) by simp [hd]]
  refine sum_le_sum_of_injOn (splitAt m) ?_ ?_ ?_ ?_
  · intro i _ j _ e
    exact congrArg Prod.snd e
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨into t ht,split_mul hs ht⟩
  · intro t ht
    have h := A90N09.Joint.Flex.dominates (S N) (B N) hn (into t ht)
    rw [split_mul hs ht,survives hn hc] at h
    exact h
  · exact fun x hx _ => A90N09.pay_nn hn (mem_filter.mp hx).1

theorem multiplicity (hn : threshold ≤ N) : 4 * ((part N 4).card:ℝ) ≤ pay N := by
  have h := sum_le_sum (s:=part N 4) fun _ hm => four hn hm
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_fiberwise_eq_sum_filter] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hx _ =>
    A90N09.pay_nn hn hx)

/-- Count all four choices of the distinguished prime and all six
orderings in the analytic majorant. Only one transfer error is incurred. -/
theorem part_four (hn : threshold ≤ N) (he : Even N) :
    ((Square94.part N 4).card:ℝ) < 0.88890667 * H N := by
  let e : ℝ := 8.000000000000000015 + 8.000000000000000015 * (1/10^40)
  have hn' : 0 ≤ e * CN N / log N :=
    div_nonneg (mul_nonneg (by unfold e; norm_num) (by linarith only [Sector.cn N])) (lp hn).le
  have hv := mul_le_mul_of_nonneg_left (volume hn) hn'
  have hid : e * CN N / log N * (K N * ((1-4*d)^3/6)) =
      (e * 432.008641 * (1-4*d)^3/6) * H N := by unfold K H; ring
  rw [hid] at hv
  change e * CN N / log N * (6 * ((box N).card:ℝ)) ≤ _ at hv
  unfold d e at hv
  linarith only [hv,switched hn he,multiplicity hn,P13.hpos (above hn)]

/-- Remove the fourth part from the original signed margin. -/
theorem remaining (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (6.0578670035346388861498 * H N + Composite94.credit N / 2 -
      ∑ k ∈ (Icc 2 6).erase 4, ((part N k).card:ℝ)) < (Article169.D b170 N:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,← add_sum_erase (Icc 2 6) (fun k => ((part N k).card:ℝ))
    (show 4 ∈ Icc (2:ℕ) 6 by decide)] at h
  unfold Square94.limit at h
  linarith only [h,part_four hn he]

#print axioms simplex
#print axioms volume
#print axioms switched
#print axioms multiplicity
#print axioms part_four
#print axioms remaining
end Article169.A95N04
