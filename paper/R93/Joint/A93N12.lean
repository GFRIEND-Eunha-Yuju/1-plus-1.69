import Pooled92
import A92N05
import Best92


/-! R93 task 12. Sharper central switch. Retain the exact prime strips,
and diagonal of E90N02. Tighten the endpoint and prime errors. Use
eleven powers of the full deficit and integrate all mixed terms. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A93N12
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A88N05 (region abovePrimes partners)
open A88N10 (W_nn top)
open A90N18 (core Y)
variable {N r s : ℕ} {x y u v : ℝ}

open private Article169.E90N02.ys Article169.E90N02.count Article169.E90N02.row
  Article169.E90N02.reduction
  Article169.E90N02.A Article169.E90N02.A_nonneg
  Article169.E90N02.deficit Article169.E90N02.step Article169.E90N02.pair_mono from E90N02
open E90N02
/- Adapt the argument of E90N02 to the smaller error budgets. -/
section PrimeEstimate
open scoped LSeries.notation
open ArithmeticFunction hiding log id
private theorem prime_count {x : ℝ} (hx : 2 ≤ x) (hl : 10^38 ≤ log x)
    (s : Finset ℕ) (hs : ∀ t ∈ s, t.Prime ∧ (t:ℝ) ≤ x) :
    (s.card:ℝ) * log x ≤ 1.00000000000000000000000000000000001 * x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hl0 : 0 < log x := by linarith only [hl]
  let y := x / (10^36 * log x)
  have hy : 0 < y := by unfold y; positivity
  have hy' : log x ≤ 1.0000000000000000000000000000000000078 * log y := by
    have h := log_le_sub_one_of_pos (div_pos hl0 (by norm_num : (0:ℝ) < 10^36))
    rw [log_div hl0.ne' (by norm_num),log_pow] at h
    unfold y
    rw [log_div hx0.ne' (by positivity),log_mul (by norm_num) hl0.ne',log_pow]
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith only [h,hl,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hs1 : (∑ t ∈ s, Λ t) ≤ 1.000000000000000000000000000000000001 * x := by
    have sub : s ⊆ Ioc 0 ⌊x⌋₊ := fun t ht =>
      mem_Ioc.mpr ⟨(hs t ht).1.pos,Nat.le_floor (hs t ht).2⟩
    have hv := (le_abs_self _).trans (A81N11.psi_fourteen hx hl)
    have hp : (10:ℝ)^36 ≤ log x ^ 14 :=
      le_trans (by norm_num : (10:ℝ)^36 ≤ 1000^14)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hl] : (1000:ℝ) ≤ log x) _)
    have h := div_le_div_of_nonneg_left hx0.le (by norm_num : (0:ℝ) < 10^36) hp
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    change Chebyshev.psi x ≤ _
    linarith only [hv,h]
  have hs2 : (∑ t ∈ s, if (t:ℝ) ≤ y then log x else 0) ≤ x / 10^36 := by
    have sub : s.filter (fun t : ℕ => (t:ℝ) ≤ y) ⊆ Ioc 0 ⌊y⌋₊ := by
      intro t ht
      exact mem_Ioc.mpr ⟨(hs t (mem_filter.mp ht).1).1.pos,Nat.le_floor (mem_filter.mp ht).2⟩
    have h := card_le_card sub
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans (Nat.floor_le hy.le)) hl0.le).trans_eq ?_
    unfold y
    field_simp
  have hs3 : ∑ _ ∈ s, log x ≤ ∑ t ∈ s, (1.0000000000000000000000000000000000078 * Λ t + if (t:ℝ) ≤ y then log x else 0) := by
    refine sum_le_sum fun t ht => ?_
    split
    · exact le_add_of_nonneg_left (mul_nonneg (by norm_num) vonMangoldt_nonneg)
    · rename_i h
      rw [add_zero,vonMangoldt_apply_prime (hs t ht).1]
      exact hy'.trans (mul_le_mul_of_nonneg_left (log_le_log hy ((lt_of_not_ge h).le)) (by norm_num))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hs3
  linarith only [hs1,hs2,hs3,hx0]

/- The triangle gives log(N/(rs)) ≥ log(N)/3 independently of the cutoff. -/
private lemma per_product (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (h0 : 1/3 ≤ 1-size N r-size N s) :
    Article169.E90N02.count N (r*s) ≤
      1.00000000000000000000000000000000001 * (N:ℝ) / (r*s:ℕ) / ((1-size N r-size N s) * log N) := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hn0 : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hn0.ne',Nat.cast_mul,log_mul hr0.ne' hs0.ne',size,size,
      sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
    ring
  have hz : 0 < 1-size N r-size N s := by linarith only [h0]
  have hlog : (1/3:ℝ) * log N ≤ log ((N:ℝ)/(r*s:ℕ)) :=
    (mul_le_mul_of_nonneg_right h0 hL.le).trans_eq eq
  unfold Article169.E90N02.count
  have hlt := Grid80.tall hn
  rw [le_div_iff₀ (mul_pos hz hL),eq,mul_div_assoc]
  apply prime_count
    (by linarith only [hlt,hlog,log_le_sub_one_of_pos (div_pos hN hn0)])
    (by linarith only [hlt,hlog])
  intro i hi
  obtain ⟨hi,hri⟩ := mem_filter.mp hi
  refine ⟨(mem_filter.mp hi).2.1,(le_div_iff₀ hn0).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hri

end PrimeEstimate

/- The proof of C89N04.strip_mass_low and A88N10.fall with the
   endpoint loss evaluated using Grid80.tall. -/
variable {a b : ℝ}
private def eps : ℝ := 1/10^38
open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
open private Article169.BG06.large from Route57.G06

private theorem strip_mass (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ strip N a b, W N r ≤ b-a+eps := by
  unfold eps
  have hL := log_pos (Article169.BG06.large hn)
  let c := a - 1/log N
  have hc : c * log N = a*log N-1 := by
    unfold c; rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  have h0 : 0 ≤ c * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right ha hL.le,Grid80.tall hn]
  have hc' : c * log N ≤ b * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right hab hL.le]
  have hsub : strip N a b ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N c := by
    intro p hp
    obtain ⟨h,hl,hu⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp h).2
    rw [mem_sdiff,Article169.BE13.cut_mem hpr,Article169.BE13.cut_mem hpr]
    exact ⟨(div_le_iff₀ hL).mp hu,not_le.mpr
      (by linarith only [hc,(le_div_iff₀ hL).mp hl])⟩
  have mono : Article169.BE13.cut N c ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hc'))
  have heq (p : ℕ) : W N p = log p / (p:ℝ) / log N := by unfold W size; ring
  simp_rw [heq]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub mono]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (c*log N)) / log N ≤ _
  rw [div_le_iff₀ hL]
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans hc')).2,hc,Grid80.tall hn]

private lemma mass (hn : threshold ≤ N) {S : Finset ℕ} (ha : 0.10 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) : ∑ r ∈ S, W N r ≤ b-a+eps :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => W_nn _ _)).trans (strip_mass hn ha hab)

private lemma fall (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b)
    (f F : ℝ → ℝ) (h0 : 0 ≤ f b)
    (ht : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      f v ≤ f u ∧ (v-u)*f v ≤ F v-F u) :
    (∑ r ∈ strip N a b, W N r * f (size N r)) ≤ F b-F a+eps*f a := by
  suffices ∀ S : Finset ℕ, ∀ l, a ≤ l → l ≤ b → S ⊆ strip N a l →
      (∑ r ∈ S, W N r * f (size N r)) + (l-a+eps-∑ r ∈ S, W N r)*f l ≤ F l-F a+eps*f a by
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (mass hn ha hab (Subset.refl _))) h0)).trans
      (this _ b hab le_rfl (Subset.refl _))
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro l hl hb hs
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hh := ht a l le_rfl hl hb
      linarith only [hh.2,mul_le_mul_of_nonneg_left hh.1 (by norm_num [eps] : 0 ≤ eps)]
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (size N) hne
    obtain ⟨_,hlp,hpb⟩ := mem_filter.mp (hs hp)
    have sub : S ⊆ strip N a (size N p) := by
      intro r hr
      obtain ⟨hm,hu,_⟩ := mem_filter.mp (hs hr)
      exact mem_filter.mpr ⟨hm,hu,hmax r hr⟩
    have hi := ih (S.erase p) (erase_ssubset hp) _ hlp (hpb.trans hb) ((erase_subset p S).trans sub)
    have hh := ht (size N p) l hlp hpb hb
    have hd := mul_nonneg (sub_nonneg.mpr (mass hn ha hlp sub)) (sub_nonneg.mpr hh.1)
    rw [← add_sum_erase S (W N) hp] at hd ⊢
    rw [← add_sum_erase S (fun r => W N r * f (size N r)) hp]
    linarith only [hd,hi,hh.2]


/- The last coefficient is rounded up from 27^(n+1)/(1-27*0.00011).
After multiplying by 1/27-d, only the last coefficient needs a bound. -/
private def P (d : ℝ) := 27 + 729*d^1 + 19683*d^2 + 531441*d^3 + 14348907*d^4 + 387420489*d^5 + 10460353203*d^6 + 282429536481*d^7 + 7625597484987*d^8 + 205891132094649*d^9 + 5559060566555523*d^10 + 150541744277503306*d^11
private def K (x z : ℝ) := P (Article169.E90N02.A x + x*z^2)

private lemma P_mono (hu : 0 ≤ u) (huv : u ≤ v) : P u ≤ P v := by
  unfold P
  linarith only [pow_le_pow_left₀ hu huv 1,
    pow_le_pow_left₀ hu huv 2,
    pow_le_pow_left₀ hu huv 3,
    pow_le_pow_left₀ hu huv 4,
    pow_le_pow_left₀ hu huv 5,
    pow_le_pow_left₀ hu huv 6,
    pow_le_pow_left₀ hu huv 7,
    pow_le_pow_left₀ hu huv 8,
    pow_le_pow_left₀ hu huv 9,
    pow_le_pow_left₀ hu huv 10,
    pow_le_pow_left₀ hu huv 11]

private lemma reciprocal (hu : 0 ≤ u) (hv : u ≤ 0.00011) :
    1 / (1/27-u) ≤ P u := by
  rw [div_le_iff₀ (by linarith only [hv] : 0 < 1/27-u),P]
  have h : 0 ≤ 150541744277503306*(1/27-u)-5559060566555523 := by linarith only [hv]
  linarith only [mul_nonneg h (pow_nonneg hu 11)]

private lemma kernel_bound (ha : 371/1149 ≤ x) (hb : x ≤ 1/3)
    (hl : x ≤ y) (hu : y ≤ top x) :
    1 / (x*y*(1-x-y)) ≤ K x (top x-y) := by
  have hx : 0 ≤ x := by linarith only [ha]
  have he : x*y*(1-x-y) = 1/27-(Article169.E90N02.A x + x*(top x-y)^2) := by unfold Article169.E90N02.A top; ring
  rw [he]
  exact reciprocal (add_nonneg (Article169.E90N02.A_nonneg hb) (mul_nonneg hx (sq_nonneg _)))
    (Article169.E90N02.deficit ha hb hl hu)

/- Expand P(Article169.E90N02.A + x z²) in z and integrate with x fixed. -/
private def G (x z : ℝ) :=
  (27 + 729*(Article169.E90N02.A x)^1 + 19683*(Article169.E90N02.A x)^2 + 531441*(Article169.E90N02.A x)^3 + 14348907*(Article169.E90N02.A x)^4 + 387420489*(Article169.E90N02.A x)^5 + 10460353203*(Article169.E90N02.A x)^6 + 282429536481*(Article169.E90N02.A x)^7 + 7625597484987*(Article169.E90N02.A x)^8 + 205891132094649*(Article169.E90N02.A x)^9 + 5559060566555523*(Article169.E90N02.A x)^10 + 150541744277503306*(Article169.E90N02.A x)^11) * z^1 / 1 +
  (729 + 39366*(Article169.E90N02.A x)^1 + 1594323*(Article169.E90N02.A x)^2 + 57395628*(Article169.E90N02.A x)^3 + 1937102445*(Article169.E90N02.A x)^4 + 62762119218*(Article169.E90N02.A x)^5 + 1977006755367*(Article169.E90N02.A x)^6 + 61004779879896*(Article169.E90N02.A x)^7 + 1853020188851841*(Article169.E90N02.A x)^8 + 55590605665555230*(Article169.E90N02.A x)^9 + 1655959187052536366*(Article169.E90N02.A x)^10)*x^1 * z^3 / 3 +
  (19683 + 1594323*(Article169.E90N02.A x)^1 + 86093442*(Article169.E90N02.A x)^2 + 3874204890*(Article169.E90N02.A x)^3 + 156905298045*(Article169.E90N02.A x)^4 + 5931020266101*(Article169.E90N02.A x)^5 + 213516729579636*(Article169.E90N02.A x)^6 + 7412080755407364*(Article169.E90N02.A x)^7 + 250157725494998535*(Article169.E90N02.A x)^8 + 8279795935262681830*(Article169.E90N02.A x)^9)*x^2 * z^5 / 5 +
  (531441 + 57395628*(Article169.E90N02.A x)^1 + 3874204890*(Article169.E90N02.A x)^2 + 209207064060*(Article169.E90N02.A x)^3 + 9885033776835*(Article169.E90N02.A x)^4 + 427033459159272*(Article169.E90N02.A x)^5 + 17294855095950516*(Article169.E90N02.A x)^6 + 667087267986662760*(Article169.E90N02.A x)^7 + 24839387805788045490*(Article169.E90N02.A x)^8)*x^3 * z^7 / 7 +
  (14348907 + 1937102445*(Article169.E90N02.A x)^1 + 156905298045*(Article169.E90N02.A x)^2 + 9885033776835*(Article169.E90N02.A x)^3 + 533791823949090*(Article169.E90N02.A x)^4 + 25942282643925774*(Article169.E90N02.A x)^5 + 1167402718976659830*(Article169.E90N02.A x)^6 + 49678775611576090980*(Article169.E90N02.A x)^7)*x^4 * z^9 / 9 +
  (387420489 + 62762119218*(Article169.E90N02.A x)^1 + 5931020266101*(Article169.E90N02.A x)^2 + 427033459159272*(Article169.E90N02.A x)^3 + 25942282643925774*(Article169.E90N02.A x)^4 + 1400883262771991796*(Article169.E90N02.A x)^5 + 69550285856206527372*(Article169.E90N02.A x)^6)*x^5 * z^11 / 11 +
  (10460353203 + 1977006755367*(Article169.E90N02.A x)^1 + 213516729579636*(Article169.E90N02.A x)^2 + 17294855095950516*(Article169.E90N02.A x)^3 + 1167402718976659830*(Article169.E90N02.A x)^4 + 69550285856206527372*(Article169.E90N02.A x)^5)*x^6 * z^13 / 13 +
  (282429536481 + 61004779879896*(Article169.E90N02.A x)^1 + 7412080755407364*(Article169.E90N02.A x)^2 + 667087267986662760*(Article169.E90N02.A x)^3 + 49678775611576090980*(Article169.E90N02.A x)^4)*x^7 * z^15 / 15 +
  (7625597484987 + 1853020188851841*(Article169.E90N02.A x)^1 + 250157725494998535*(Article169.E90N02.A x)^2 + 24839387805788045490*(Article169.E90N02.A x)^3)*x^8 * z^17 / 17 +
  (205891132094649 + 55590605665555230*(Article169.E90N02.A x)^1 + 8279795935262681830*(Article169.E90N02.A x)^2)*x^9 * z^19 / 19 +
  (5559060566555523 + 1655959187052536366*(Article169.E90N02.A x)^1)*x^10 * z^21 / 21 +
  (150541744277503306)*x^11 * z^23 / 23

private lemma G_deriv (x z : ℝ) : HasDerivAt (G x) (K x z) z := by
  have h1 := ((hasDerivAt_pow 1 z).const_mul ((27 + 729*(Article169.E90N02.A x)^1 + 19683*(Article169.E90N02.A x)^2 + 531441*(Article169.E90N02.A x)^3 + 14348907*(Article169.E90N02.A x)^4 + 387420489*(Article169.E90N02.A x)^5 + 10460353203*(Article169.E90N02.A x)^6 + 282429536481*(Article169.E90N02.A x)^7 + 7625597484987*(Article169.E90N02.A x)^8 + 205891132094649*(Article169.E90N02.A x)^9 + 5559060566555523*(Article169.E90N02.A x)^10 + 150541744277503306*(Article169.E90N02.A x)^11))).div_const 1
  have h3 := ((hasDerivAt_pow 3 z).const_mul ((729 + 39366*(Article169.E90N02.A x)^1 + 1594323*(Article169.E90N02.A x)^2 + 57395628*(Article169.E90N02.A x)^3 + 1937102445*(Article169.E90N02.A x)^4 + 62762119218*(Article169.E90N02.A x)^5 + 1977006755367*(Article169.E90N02.A x)^6 + 61004779879896*(Article169.E90N02.A x)^7 + 1853020188851841*(Article169.E90N02.A x)^8 + 55590605665555230*(Article169.E90N02.A x)^9 + 1655959187052536366*(Article169.E90N02.A x)^10)*x^1)).div_const 3
  have h5 := ((hasDerivAt_pow 5 z).const_mul ((19683 + 1594323*(Article169.E90N02.A x)^1 + 86093442*(Article169.E90N02.A x)^2 + 3874204890*(Article169.E90N02.A x)^3 + 156905298045*(Article169.E90N02.A x)^4 + 5931020266101*(Article169.E90N02.A x)^5 + 213516729579636*(Article169.E90N02.A x)^6 + 7412080755407364*(Article169.E90N02.A x)^7 + 250157725494998535*(Article169.E90N02.A x)^8 + 8279795935262681830*(Article169.E90N02.A x)^9)*x^2)).div_const 5
  have h7 := ((hasDerivAt_pow 7 z).const_mul ((531441 + 57395628*(Article169.E90N02.A x)^1 + 3874204890*(Article169.E90N02.A x)^2 + 209207064060*(Article169.E90N02.A x)^3 + 9885033776835*(Article169.E90N02.A x)^4 + 427033459159272*(Article169.E90N02.A x)^5 + 17294855095950516*(Article169.E90N02.A x)^6 + 667087267986662760*(Article169.E90N02.A x)^7 + 24839387805788045490*(Article169.E90N02.A x)^8)*x^3)).div_const 7
  have h9 := ((hasDerivAt_pow 9 z).const_mul ((14348907 + 1937102445*(Article169.E90N02.A x)^1 + 156905298045*(Article169.E90N02.A x)^2 + 9885033776835*(Article169.E90N02.A x)^3 + 533791823949090*(Article169.E90N02.A x)^4 + 25942282643925774*(Article169.E90N02.A x)^5 + 1167402718976659830*(Article169.E90N02.A x)^6 + 49678775611576090980*(Article169.E90N02.A x)^7)*x^4)).div_const 9
  have h11 := ((hasDerivAt_pow 11 z).const_mul ((387420489 + 62762119218*(Article169.E90N02.A x)^1 + 5931020266101*(Article169.E90N02.A x)^2 + 427033459159272*(Article169.E90N02.A x)^3 + 25942282643925774*(Article169.E90N02.A x)^4 + 1400883262771991796*(Article169.E90N02.A x)^5 + 69550285856206527372*(Article169.E90N02.A x)^6)*x^5)).div_const 11
  have h13 := ((hasDerivAt_pow 13 z).const_mul ((10460353203 + 1977006755367*(Article169.E90N02.A x)^1 + 213516729579636*(Article169.E90N02.A x)^2 + 17294855095950516*(Article169.E90N02.A x)^3 + 1167402718976659830*(Article169.E90N02.A x)^4 + 69550285856206527372*(Article169.E90N02.A x)^5)*x^6)).div_const 13
  have h15 := ((hasDerivAt_pow 15 z).const_mul ((282429536481 + 61004779879896*(Article169.E90N02.A x)^1 + 7412080755407364*(Article169.E90N02.A x)^2 + 667087267986662760*(Article169.E90N02.A x)^3 + 49678775611576090980*(Article169.E90N02.A x)^4)*x^7)).div_const 15
  have h17 := ((hasDerivAt_pow 17 z).const_mul ((7625597484987 + 1853020188851841*(Article169.E90N02.A x)^1 + 250157725494998535*(Article169.E90N02.A x)^2 + 24839387805788045490*(Article169.E90N02.A x)^3)*x^8)).div_const 17
  have h19 := ((hasDerivAt_pow 19 z).const_mul ((205891132094649 + 55590605665555230*(Article169.E90N02.A x)^1 + 8279795935262681830*(Article169.E90N02.A x)^2)*x^9)).div_const 19
  have h21 := ((hasDerivAt_pow 21 z).const_mul ((5559060566555523 + 1655959187052536366*(Article169.E90N02.A x)^1)*x^10)).div_const 21
  have h23 := ((hasDerivAt_pow 23 z).const_mul ((150541744277503306)*x^11)).div_const 23
  refine (((((((((((h1.add h3).add h5).add h7).add h9).add h11).add h13).add h15).add h17).add h19).add h21).add h23).congr_deriv ?_
  unfold K P
  norm_num
  ring

private lemma inner_step (ha : 371/1149 ≤ x) (hb : x ≤ 1/3)
    (huv : u ≤ v) (hv : v ≤ top x) :
    K x (top x-v) ≤ K x (top x-u) ∧
    (v-u)*K x (top x-v) ≤ -G x (top x-v) - -G x (top x-u) := by
  have hx : 0 ≤ x := by linarith only [ha]
  have h := Article169.E90N02.step (K x) (G x) (G_deriv x) (sub_le_sub_left huv (top x)) (by
    intro t ht _
    exact P_mono (add_nonneg (Article169.E90N02.A_nonneg hb) (mul_nonneg hx (sq_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hv) ht 2) hx)))
  exact ⟨h.1,by linarith only [h.2]⟩


/- Collect in h = 1/3-x before expanding powers. Each successive
positive/negative pair is increasing on the required interval. -/
private def R (h : ℝ) :=
  28*eps + 81/2*h +
  (2187/4*h^3 - 2187/4*h^4) +
  (177147/20*h^5 - 118098/5*h^6) +
  (52022169/280*h^7 - 43046721/56*h^8) +
  (1324882413/280*h^9 - 1318505121/56*h^10) +
  (414152502741/3080*h^11 - 316953006723/440*h^12) +
  (162007152371199/40040*h^13 - 3197381295717/143*h^14) +
  (915302988230373/7280*h^15 - 56492379930309723/80080*h^16) +
  (5429409310827164583/1361360*h^17 - 6148467379253484423/272272*h^18) +
  (3321075905158419015129/25865840*h^19 - 245779191300691334457/335920*h^20) +
  (108146900531783062536417/25865840*h^21 - 11260330660825892090631/470288*h^22) +
  (1075946267878623686466477/7827820*h^23 - 18096868636397159475203727/22881320*h^24) +
  (2114416523290251564397749/499928*h^25 - 796710322747109329967769381/42493880*h^26) +
  (247488937568379936895570101/3863080*h^27 - 48674826775359578272252583241/297457160*h^28) +
  (18316641192389820297129625137/59491432*h^29 - 3123881256194169810157514583/7436429*h^30) +
  (3006495630384528945449254635/7436429*h^31 - 910494775101013650872973/3496*h^32) +
  (5995233546482323103769291/59432*h^33 - 1056704245604747788436565/59432*h^34)

private def F (h : ℝ) :=
  28*eps*h + 81/2*h^2/2 +
  (2187/4*h^4/4 - 2187/4*h^5/5) +
  (177147/20*h^6/6 - 118098/5*h^7/7) +
  (52022169/280*h^8/8 - 43046721/56*h^9/9) +
  (1324882413/280*h^10/10 - 1318505121/56*h^11/11) +
  (414152502741/3080*h^12/12 - 316953006723/440*h^13/13) +
  (162007152371199/40040*h^14/14 - 3197381295717/143*h^15/15) +
  (915302988230373/7280*h^16/16 - 56492379930309723/80080*h^17/17) +
  (5429409310827164583/1361360*h^18/18 - 6148467379253484423/272272*h^19/19) +
  (3321075905158419015129/25865840*h^20/20 - 245779191300691334457/335920*h^21/21) +
  (108146900531783062536417/25865840*h^22/22 - 11260330660825892090631/470288*h^23/23) +
  (1075946267878623686466477/7827820*h^24/24 - 18096868636397159475203727/22881320*h^25/25) +
  (2114416523290251564397749/499928*h^26/26 - 796710322747109329967769381/42493880*h^27/27) +
  (247488937568379936895570101/3863080*h^28/28 - 48674826775359578272252583241/297457160*h^29/29) +
  (18316641192389820297129625137/59491432*h^30/30 - 3123881256194169810157514583/7436429*h^31/31) +
  (3006495630384528945449254635/7436429*h^32/32 - 910494775101013650872973/3496*h^33/33) +
  (5995233546482323103769291/59432*h^34/34 - 1056704245604747788436565/59432*h^35/35)

private lemma row_identity (x : ℝ) :
    G x (top x-x) + 28*eps = R (1/3-x) := by
  have eq : top x-x = 3/2*(1/3-x) := by unfold top; ring
  rw [eq]
  unfold G Article169.E90N02.A
  generalize he : 1/3-x = h
  rw [show x = 1/3-h by linarith only [he]]
  unfold R
  ring

private lemma inner (hn : threshold ≤ N) (ha : 371/1149 ≤ x) (hb : x ≤ 1/3) :
    (∑ s ∈ strip N x (top x), W N s * K x (top x-size N s)) ≤ R (1/3-x) := by
  have ht : x ≤ top x := by unfold top; linarith only [hb]
  have hx : 0 ≤ x := by linarith only [ha]
  have hA := Article169.E90N02.A_nonneg hb
  have h := fall hn (by linarith only [ha] : 0.10 ≤ x) ht
    (fun y => K x (top x-y)) (fun y => -G x (top x-y))
    (by unfold K P; positivity) (fun _ _ _ huv hv => inner_step ha hb huv hv)
  have hK : K x (top x-x) ≤ 28 :=
    (P_mono (add_nonneg hA (mul_nonneg hx (sq_nonneg _)))
      (Article169.E90N02.deficit ha hb le_rfl ht)).trans (by norm_num [P])
  refine h.trans ?_
  rw [sub_self,show G x 0 = 0 by simp [G],← row_identity]
  linarith only [mul_le_mul_of_nonneg_left hK (show 0 ≤ eps by norm_num [eps])]

private lemma F_deriv (t : ℝ) : HasDerivAt F (R t) t := by
  have h1 := (hasDerivAt_id' t).const_mul (28*eps)
  have h2 := ((hasDerivAt_pow 2 t).const_mul (81/2)).div_const 2
  have h4 := ((hasDerivAt_pow 4 t).const_mul (2187/4)).div_const 4
  have h5 := ((hasDerivAt_pow 5 t).const_mul (2187/4)).div_const 5
  have h6 := ((hasDerivAt_pow 6 t).const_mul (177147/20)).div_const 6
  have h7 := ((hasDerivAt_pow 7 t).const_mul (118098/5)).div_const 7
  have h8 := ((hasDerivAt_pow 8 t).const_mul (52022169/280)).div_const 8
  have h9 := ((hasDerivAt_pow 9 t).const_mul (43046721/56)).div_const 9
  have h10 := ((hasDerivAt_pow 10 t).const_mul (1324882413/280)).div_const 10
  have h11 := ((hasDerivAt_pow 11 t).const_mul (1318505121/56)).div_const 11
  have h12 := ((hasDerivAt_pow 12 t).const_mul (414152502741/3080)).div_const 12
  have h13 := ((hasDerivAt_pow 13 t).const_mul (316953006723/440)).div_const 13
  have h14 := ((hasDerivAt_pow 14 t).const_mul (162007152371199/40040)).div_const 14
  have h15 := ((hasDerivAt_pow 15 t).const_mul (3197381295717/143)).div_const 15
  have h16 := ((hasDerivAt_pow 16 t).const_mul (915302988230373/7280)).div_const 16
  have h17 := ((hasDerivAt_pow 17 t).const_mul (56492379930309723/80080)).div_const 17
  have h18 := ((hasDerivAt_pow 18 t).const_mul (5429409310827164583/1361360)).div_const 18
  have h19 := ((hasDerivAt_pow 19 t).const_mul (6148467379253484423/272272)).div_const 19
  have h20 := ((hasDerivAt_pow 20 t).const_mul (3321075905158419015129/25865840)).div_const 20
  have h21 := ((hasDerivAt_pow 21 t).const_mul (245779191300691334457/335920)).div_const 21
  have h22 := ((hasDerivAt_pow 22 t).const_mul (108146900531783062536417/25865840)).div_const 22
  have h23 := ((hasDerivAt_pow 23 t).const_mul (11260330660825892090631/470288)).div_const 23
  have h24 := ((hasDerivAt_pow 24 t).const_mul (1075946267878623686466477/7827820)).div_const 24
  have h25 := ((hasDerivAt_pow 25 t).const_mul (18096868636397159475203727/22881320)).div_const 25
  have h26 := ((hasDerivAt_pow 26 t).const_mul (2114416523290251564397749/499928)).div_const 26
  have h27 := ((hasDerivAt_pow 27 t).const_mul (796710322747109329967769381/42493880)).div_const 27
  have h28 := ((hasDerivAt_pow 28 t).const_mul (247488937568379936895570101/3863080)).div_const 28
  have h29 := ((hasDerivAt_pow 29 t).const_mul (48674826775359578272252583241/297457160)).div_const 29
  have h30 := ((hasDerivAt_pow 30 t).const_mul (18316641192389820297129625137/59491432)).div_const 30
  have h31 := ((hasDerivAt_pow 31 t).const_mul (3123881256194169810157514583/7436429)).div_const 31
  have h32 := ((hasDerivAt_pow 32 t).const_mul (3006495630384528945449254635/7436429)).div_const 32
  have h33 := ((hasDerivAt_pow 33 t).const_mul (910494775101013650872973/3496)).div_const 33
  have h34 := ((hasDerivAt_pow 34 t).const_mul (5995233546482323103769291/59432)).div_const 34
  have h35 := ((hasDerivAt_pow 35 t).const_mul (1056704245604747788436565/59432)).div_const 35
  refine (((((((((((((((((h1.add h2).add (h4.sub h5)).add (h6.sub h7)).add (h8.sub h9)).add (h10.sub h11)).add (h12.sub h13)).add (h14.sub h15)).add (h16.sub h17)).add (h18.sub h19)).add (h20.sub h21)).add (h22.sub h23)).add (h24.sub h25)).add (h26.sub h27)).add (h28.sub h29)).add (h30.sub h31)).add (h32.sub h33)).add (h34.sub h35)).congr_deriv ?_
  unfold R
  norm_num
  ring

private lemma R_mono (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 0.011) :
    R u ≤ R v := by
  unfold R
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left huv (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 2 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 4 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 6 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 8 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 10 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 12 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 14 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 16 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 18 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 20 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 22 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 24 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 26 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 28 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 30 (by norm_num) (by norm_num)))
    (Article169.E90N02.pair_mono hu huv hv _ _ 32 (by norm_num) (by norm_num)))

private lemma integral (hn : threshold ≤ N) :
    (∑ r ∈ strip N (371/1149) (1/3), W N r * R (1/3-size N r)) ≤
      0.002210369060996852296828533334271130717451 := by
  have h := fall hn (by norm_num : (0.10:ℝ) ≤ 371/1149)
    (by norm_num : (371:ℝ)/1149 ≤ 1/3)
    (fun x => R (1/3-x)) (fun x => -F (1/3-x))
    (by norm_num [R,eps]) (by
      intro u v hu huv hv
      have hh := Article169.E90N02.step R F F_deriv (sub_le_sub_left huv (1/3)) (by
        intro t ht ht'
        exact R_mono (sub_nonneg.mpr hv) ht (by linarith only [hu,ht']))
      exact ⟨hh.1,by linarith only [hh.2]⟩)
  exact h.trans (by norm_num [F,R,eps])

private lemma pointwise (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (ha : 371/1149 ≤ size N r) (hb : size N r ≤ 1/3)
    (hl : size N r ≤ size N s) (hu : size N s ≤ top (size N r)) :
    Article169.E90N02.count N (r*s) ≤ (1.00000000000000000000000000000000001 * (N:ℝ) / log N) *
      (W N r * (W N s * K (size N r) (top (size N r)-size N s))) := by
  have hx : 0 < size N r := by linarith only [ha]
  have hy : 0 < size N s := hx.trans_le hl
  have he : 1/3 ≤ 1-size N r-size N s := by unfold top at hu; linarith only [hb,hu]
  have hz : 0 < 1-size N r-size N s := by linarith only [he]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (per_product hn pr ps he).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kernel_bound ha hb hl hu)
      (W_nn N s)) (W_nn N r)) (by positivity))
  rw [W,W,Nat.cast_mul]
  field_simp

/-- Unconditional volume of the switched core, including the diagonal r = s. -/
theorem region_count (hn : threshold ≤ N) :
    ((A88N05.region (S N) (A88N05.abovePrimes N (371/1149)) N).card : ℝ) ≤
      0.002210369060996852296828533334271130739555 * (N:ℝ) / Real.log N := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hp : 0 ≤ 1.00000000000000000000000000000000001 * (N:ℝ) / log N := by positivity
  refine (Article169.E90N02.reduction N).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left (integral hn) hp).trans ?_))
  · rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hr,ha,hb⟩ := mem_filter.mp hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inner hn ha hb) (W_nn _ _)) hp)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hs,hl,hu⟩ := mem_filter.mp hs
    exact pointwise hn (mem_filter.mp hr).2 (mem_filter.mp hs).2 ha hb hl hu
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [Nat.cast_nonneg (α:=ℝ) N]) hL.le


theorem core_cap (hn : threshold ≤ N) (he : Even N) :
    ((core N Y).card:ℝ) ≤
      (8.000000000000000016 * 0.002210369060996852296828533334271130739555 + 1/10^99) * H N :=
  Precision91.core_bound hn he E90N02.cover (region_count hn)

theorem core_credit (hn : threshold ≤ N) (he : Even N) :
    ((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N) ≤
      (A92N05.coeff * 0.002210369060996852296828533334271130739555 + 1/10^99) * H N := by
  apply A92N05.cap hn he (A92N05.core_sub hn)
  rw [← mul_div_assoc]
  exact region_count hn

theorem improvement (hn : threshold ≤ N) (he : Even N) :
    ((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N) + 8.7909627582102387e-14 * H N <
      (8.000000000000000016 * 0.002210369061007841 + 1/10^99) * H N := by
  have h := core_credit hn he
  unfold A92N05.coeff at h
  linarith only [h,P13.hpos (above hn)]

#print axioms region_count
#print axioms core_cap
#print axioms core_credit
#print axioms improvement

/- Propagate only this new central volume through the Best92 estimate.
Each central point is charged twice before the final division by two. -/
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
open A90N09.Coupled (pairWave)

def extra (N : ℕ) : ℝ :=
  A92N05.credit N (E90N02.S N) + 2.97614037911739442 * (H N / log N)

theorem extra_nn (hn : threshold ≤ N) : 0 ≤ extra N :=
  add_nonneg (A92N05.credit_nn hn _) (mul_nonneg (by norm_num)
    (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)))

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.766485823663082482178582 * H N + Best92.reserve N + extra N) +
      2 * H N / 10^107 < Reverse92.score N := by
  unfold Reverse92.score Best92.reserve extra
  have h := Best92.anchor hn he
  unfold A92N18.scored at h
  linarith only [h, A92N06.boost hn he, Union92.combined hn, Union92.crowded_le hn,
    A92N08.short_bound hn he, B90N08.cross_lower hn he, A92N16.wing_bound hn he,
    improvement hn he, A92N16.tail_bound hn he, (B89N19.moments hn he).2, P13.hpos (above hn)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.766485823663082482178582 * H N + Best92.reserve N + extra N + paid N Y / 2 <
      ((cleanTwo N).card:ℝ) := by
  have h := lower hn he
  unfold Reverse92.score at h
  linarith only [h,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.766485823663082482178582 * H N + Best92.reserve N + extra N +
      ((spare N).card:ℝ) < (D12 N:ℝ) := by
  have h := lower hn he
  unfold Reverse92.score at h
  rw [← B90N16.two_split N,Nat.cast_add]
  linarith only [h,B90N16.fresh_cut hn Y,Clip90.split N Y]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766485823663082482178582 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,Best92.reserve_nn hn,extra_nn hn,
    Nat.cast_nonneg (α:=ℝ) (spare N).card]

/-- The residual at the requested exponent with the full central saving. -/
theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close92.limit N + 7.03277020656e-13 * H N + 8 * extra N +
      4 * paid N Y + A92N11.correction N < pairWave N 4 + 8 * Close86.gap N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [P01.split b170,Nat.cast_add,Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  have hw := B90N09.corrected hn
  rw [B90N09.spill_four hn] at hw
  unfold Close92.limit A92N11.correction Close86.gap
  linarith only [h,clean hn he,hw]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Close92.limit N + 7.03277020656e-13 * H N + 8 * extra N +
      4 * paid N Y + A92N11.correction N < pairWave N 4 := by
  have h := wave hn he
  unfold Close86.gap at h
  linarith only [h,hd]

private theorem log_cut :
    log ((1-0.47606573163064921430979)/0.47606573163064921430979) ≤
      0.09581029805063531004 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.47606573163064921430979) (by norm_num) 14
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

/-- Unconditional count at the exponent reached by the new integral. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D 0.9086363698108856228 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.9086363698108856228,Nat.cast_add] at h
  have hb := A90N09.bad_with_refund hn he (b:=0.9086363698108856228)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,hb,A90N09.refund_nn hn 0.47606573163064921430979,P13.hpos (above hn)]

#print axioms lower
#print axioms clean
#print axioms signed
#print axioms chen
#print axioms wave
#print axioms forced
#print axioms count

/- Analytic sharpness on this same triangle. This concerns the majorant
integral only. It is not a lower bound for a discrete prime count. -/
private lemma close_kernel (ha : 371/1149 ≤ x) (hb : x ≤ 1/3)
    (hl : x ≤ y) (hu : y ≤ top x) :
    K x (top x-y) - 1.28e-29 ≤ 1 / (x*y*(1-x-y)) := by
  let d := Article169.E90N02.A x + x*(top x-y)^2
  have hd : 0 ≤ d := add_nonneg (Article169.E90N02.A_nonneg hb)
    (mul_nonneg (by linarith only [ha]) (sq_nonneg _))
  have hd' : d ≤ 0.00011 := Article169.E90N02.deficit ha hb hl hu
  have eq : x*y*(1-x-y) = 1/27-d := by unfold d Article169.E90N02.A top; ring
  rw [eq]
  change P d - _ ≤ _
  have hb' : P d - 447108980504185*d^11 ≤ 1 / (1/27-d) := by
    rw [le_div_iff₀ (by linarith only [hd'] : 0 < 1/27-d),P]
    linarith only [pow_nonneg hd 12]
  linarith only [hb',pow_le_pow_left₀ hd hd' 11]

private lemma compare {a b : ℝ} (hab : a < b) (f g df dg : ℝ → ℝ)
    (hf : ∀ t, a ≤ t → t ≤ b → HasDerivAt f (df t) t)
    (hg : ∀ t, a ≤ t → t ≤ b → HasDerivAt g (dg t) t)
    (hle : ∀ t, a < t → t < b → df t ≤ dg t) :
    f b - f a ≤ g b - g a := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun s => g s - f s) (dg t - df t) t :=
    (hg t ht.1 ht.2).sub (hf t ht.1 ht.2)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => g s - f s)
    (fun s => dg s - df s) hab (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)
  have hp := (sub_nonneg.mpr (hle t ht.1 ht.2)).trans_eq he
  have hh := (le_div_iff₀ (sub_pos.mpr hab)).mp hp
  linarith only [hh]

/-- Every twice-integrated majorant of the same reciprocal kernel has
at least this volume. Coordinates are h=1/3-x and z=top(x)-y. -/
theorem volume_floor (J j : ℝ → ℝ → ℝ) (L : ℝ → ℝ)
    (hj : ∀ h, 0 < h → h < 1/3-371/1149 → ∀ z, 0 ≤ z → z ≤ 3/2*h →
      HasDerivAt (J h) (j h z) z)
    (hbound : ∀ h, 0 < h → h < 1/3-371/1149 → ∀ z, 0 < z → z < 3/2*h →
      1 / ((1/3-h)*(1/3+h/2-z)*(1/3+h/2+z)) ≤ j h z)
    (hL : ∀ h, 0 ≤ h → h ≤ 1/3-371/1149 →
      HasDerivAt L (J h (3/2*h) - J h 0) h) :
    0.0022103690609968522968285333342689 < L (1/3-371/1149) - L 0 := by
  let f := fun h : ℝ => F h - (28*eps + 2.048e-31)*h
  have hcomp := compare (show (0:ℝ) < 1/3-371/1149 by norm_num)
    f L (fun h => R h - (28*eps + 2.048e-31)) (fun h => J h (3/2*h) - J h 0)
    (fun h _ _ => by
      exact ((F_deriv h).sub ((hasDerivAt_id' h).const_mul (28*eps + 2.048e-31))).congr_deriv (by simp))
    hL (by
      intro h ha hb
      let x := 1/3-h
      have hx : 371/1149 ≤ x := by unfold x; linarith only [hb]
      have hx' : x ≤ 1/3 := by unfold x; linarith only [ha]
      have hrow := compare (show 0 < 3/2*h by positivity)
        (fun z => G x z - 1.28e-29*z) (J h) (fun z => K x z - 1.28e-29) (j h)
        (fun z _ _ => by
          exact ((G_deriv x z).sub ((hasDerivAt_id' z).const_mul 1.28e-29)).congr_deriv (by simp))
        (hj h ha hb) (by
          intro z hz hz'
          have he := close_kernel hx hx' (y:=top x-z)
            (by unfold top x; linarith only [hz']) (by linarith only [hz])
          rw [sub_sub_cancel] at he
          refine he.trans ?_
          rw [show top x-z = 1/3+h/2-z by unfold top x; ring,
            show 1-x-(1/3+h/2-z) = 1/3+h/2+z by unfold x; ring]
          exact hbound h ha hb z hz hz')
      have hid := row_identity x
      rw [show 1/3-x = h by unfold x; ring,show top x-x = 3/2*h by unfold top x; ring] at hid
      rw [show G x 0 = 0 by simp [G]] at hrow
      linarith only [hid,hrow,hb])
  exact lt_of_lt_of_le (by norm_num [f,F,eps]) hcomp

#print axioms volume_floor

end Article169.A93N12
