import Route57.Base57

/-! Extend the sieve on the prime coordinate only. A congruent auxiliary
target merges the two residue classes at every additional prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.BG14
open Finset Real Sift Y15 Selberg
open J18a (front harmonicPairs)
variable {N M u v z D d : ℕ} {x y b : ℝ}

private theorem nest (h : u ≤ v) : primes u ⊆ primes v :=
  fun _ hp => mem_filter.mpr ⟨mem_range.mpr
    ((mem_range.mp (mem_filter.mp hp).1).trans_le h), (mem_filter.mp hp).2⟩

private theorem mono (hn : threshold ≤ N) (h : x ≤ y) : Cut.z N x ≤ Cut.z N y :=
  Nat.ceil_mono (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) (above hn)) : (1:ℝ) ≤ N) h)

private def fits (M N z v : ℕ) :=
  (∀ p ∈ primes z, M ≡ N [MOD p]) ∧ (∀ p ∈ primes v \ primes z, p ∣ M)

private theorem choose_target (he : Even N) (hz : 3 ≤ z) (v : ℕ) :
    ∃ M, Even M ∧ fits M N z v := by
  have hc : Nat.Coprime (modulus (primes z)) (modulus (primes v \ primes z)) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (mem_filter.mp hp).2
        (mem_filter.mp (mem_sdiff.mp hq).1).2).mpr ?_
    rintro rfl
    exact (mem_sdiff.mp hq).2 hp
  obtain ⟨M,h,k⟩ := Nat.chineseRemainder hc N 0
  have hs : ∀ p ∈ primes z, M ≡ N [MOD p] :=
    fun _ hp => h.of_dvd (dvd_prod_of_mem (fun p => p) hp)
  have ht : 2 ∈ primes z := mem_filter.mpr ⟨mem_range.mpr hz,Nat.prime_two⟩
  exact ⟨M, even_iff_two_dvd.mpr (((hs _ ht).dvd_iff dvd_rfl).mpr
    (even_iff_two_dvd.mp he)), hs, fun _ hp =>
      Nat.modEq_zero_iff_dvd.mp (k.of_dvd (dvd_prod_of_mem (fun p => p) hp))⟩

private theorem same (hf : fits M N z v) (d : ℕ) : G M z d = G N z d := by
  refine sum_congr rfl fun t ht => prod_congr rfl fun p hp => ?_
  rw [a, a, if_congr ((hf.1 p (allowed ht hp)).dvd_iff dvd_rfl) rfl rfl]

/-- A single prime from a fresh interval gives a disjoint copy of the
smaller family. Only one residue class is removed at this prime. -/
theorem insert_band (he : Even M) (hzu : z ≤ u) (huv : u ≤ v) (hd : v*d ≤ D)
    (hm : ∀ p ∈ primes v \ primes u, p ∣ M) :
    G M u D + (∑ p ∈ primes v \ primes u, Z13.a p) * G M z d ≤ G M v D := by
  let P := primes v \ primes u
  let S := P ×ˢ family z d
  let f : ℕ × Finset ℕ → Finset ℕ := fun x => insert x.1 x.2
  have out {p t} (h : p ∈ P) (ht : t ∈ family z d) : p ∉ t :=
    fun k => (mem_sdiff.mp h).2 (nest hzu (allowed ht k))
  have inj : Set.InjOn f (↑S) := by
    rintro ⟨p,t⟩ hx ⟨q,s⟩ hy h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨_,h₄⟩ := mem_product.mp hy
    change insert p t = insert q s at h
    have hpq := (mem_insert.mp (h ▸ mem_insert_self p t : p ∈ insert q s)).resolve_right
      (out h₁ h₄)
    subst q
    have ht := congrArg (fun r : Finset ℕ => r.erase p) h
    simp only [erase_insert (out h₁ h₂),erase_insert (out h₁ h₄)] at ht
    exact Prod.ext rfl ht
  have sub : family u D ∪ S.image f ⊆ family v D := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_family.mpr ⟨(allowed h).trans (nest huv),(mem_family.mp h).2⟩
    obtain ⟨⟨p,r⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    have hv := (mem_sdiff.mp h₁).1
    refine mem_family.mpr ⟨insert_subset hv ((allowed h₂).trans (nest (hzu.trans huv))),?_⟩
    change modulus (insert p r) ≤ D
    rw [modulus,prod_insert (out h₁ h₂)]
    exact (Nat.mul_le_mul (mem_range.mp (mem_filter.mp hv).1).le (mem_family.mp h₂).2).trans hd
  have disj : Disjoint (family u D) (S.image f) := by
    rw [disjoint_left]
    intro t ht hx
    obtain ⟨⟨p,r⟩,hy,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (mem_product.mp hy).1).2 (allowed ht (mem_insert_self p r))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Y05.g (a M)) sub
    (fun _ ht _ => (Y05.g_pos (a_bounds he v D _ ht)).le))
  rw [sum_union disj,sum_image inj]
  refine add_le_add le_rfl ?_
  unfold S
  rw [sum_product,sum_mul]
  refine sum_le_sum fun p h => ?_
  rw [G,mul_sum]
  refine sum_le_sum fun t ht => ?_
  change _ ≤ Y05.g (a M) (insert p t)
  rw [Y05.g,Y05.g,prod_insert (out h ht)]
  have hp := (mem_filter.mp (mem_sdiff.mp h).1).2
  have hpos : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < p - 1 := by linarith
  have ha := (a_mem_Ioo he hp).2
  rw [a,ite_eq_left (hm p h)] at ha ⊢
  apply le_of_eq
  congr 1
  rw [Z13.a]
  field_simp

private theorem sift (hf : fits M N z v) (he : Even M) (hd : 1 ≤ D) :
    ((K05.base N z).card:ℝ) ≤ v + ((N:ℝ) / G M v D + Selberg.norm M D v ^ 2) := by
  let s := (K05.base N z).filter fun p => v ≤ p
  have hsub : K05.base N z ⊆ range v ∪ s := fun p hp =>
    if h : v ≤ p then mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    else mem_union_left _ (mem_range.mpr (lt_of_not_ge h))
  have hc : (K05.base N z).card ≤ v + s.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_range]))
  have ht := sub_le_iff_le_add'.mp (le_of_abs_le (K06.test_Ioc_error he hd v 0 N))
  rw [Nat.sub_zero] at ht
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add]
  refine add_le_add le_rfl (le_trans ?_ ht)
  have data {p : ℕ} (hp : p ∈ s) : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  rw [show (s.card : ℝ) = ∑ _ ∈ s, (1:ℝ) by simp]
  refine le_trans (b := ∑ p ∈ s, Quadratic.test M 1 p (family v D) (weight M v D) ^ 2)
    (sum_le_sum fun p hp => ?_) (sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_Ioc.mpr ⟨(mem_filter.mp (data hp)).2.pos,
        (mem_range.mp (mem_filter.mp (data hp)).1).le⟩) (fun _ _ _ => sq_nonneg _))
  have hv := (mem_filter.mp hp).2
  obtain ⟨hlt,hpr⟩ := mem_filter.mp (data hp)
  rw [Quadratic.test, sum_eq_single_of_mem ∅ (empty_mem v hd)]
  · have hu : weight M v D ∅ = 1 := (plan he hd v).unit
    simp [Quadratic.hit,hu]
  intro t ht hne
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hne
  have hqv := allowed ht hq
  obtain ⟨hq',hprime⟩ := mem_filter.mp hqv
  have nd : ¬q ∣ p := fun h => ((mem_range.mp hq').trans_le hv).ne
    ((Nat.prime_dvd_prime_iff_eq hprime hpr).mp h)
  apply ite_eq_right
  intro hit
  have hmod := (hit q hq).resolve_left nd
  rw [one_mul] at hmod
  by_cases h : q ∈ primes z
  · exact (mem_filter.mp (mem_filter.mp hp).1).2 q h
      ((Q10.dvd_sub_iff_modEq (mem_range.mp hlt).le).mpr (hmod.trans (hf.1 q h)))
  exact nd ((hmod.dvd_iff dvd_rfl).mpr (hf.2 _ (mem_sdiff.mpr ⟨hqv,h⟩)))

private def strip (N : ℕ) (x y : ℝ) := primes (Cut.z N y) \ primes (Cut.z N x)

private theorem first (hn : threshold ≤ N) (hx : 0.01 ≤ x) :
    x * log N - 2 ≤ Window.B (Cut.z N x - 1) ∧
    Window.B (Cut.z N x - 1) ≤ x * log N + 6 := by
  let m := Cut.z N x - 1
  have hz := R51.three_le_z hn hx
  have hm : 2 ≤ m := by unfold m; omega
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl := log_le_log hp (Nat.cast_le.mpr (Nat.sub_le (Cut.z N x) 1))
  have hu := log_le_log (by exact_mod_cast (show 0 < Cut.z N x by omega) : (0:ℝ) < Cut.z N x)
    (by exact_mod_cast (show Cut.z N x ≤ 2*m by unfold m; omega) : (Cut.z N x:ℝ) ≤ 2*m)
  rw [log_mul (by norm_num) hp.ne'] at hu
  obtain ⟨h₁,h₂⟩ := R51.log_z hn hx
  obtain ⟨h₃,h₄⟩ := Window.bracket hm
  change x*log N-2 ≤ Window.B m ∧ Window.B m ≤ x*log N+6
  constructor <;> linarith only [hl,hu,h₁,h₂,h₃,h₄,log_two_lt_d9]

private theorem reciprocal (hn : threshold ≤ N) (hx : 0.01 ≤ x) (hxy : x ≤ y) :
    (y-x-0.000001)/y ≤ ∑ p ∈ strip N x y, Z13.a p ∧
    (∑ p ∈ strip N x y, Z13.a p) ≤ (y-x+0.000001)/x := by
  have hl := Sector.at_tower hn
  have hL : 0 < log N := by linarith only [hl]
  have h₀ : 0 < x := by linarith only [hx]
  have h₁ := h₀.trans_le hxy
  have hsum : (∑ p ∈ strip N x y, log p / ((p:ℝ)-1)) =
      Window.B (Cut.z N y - 1) - Window.B (Cut.z N x - 1) := by
    rw [strip,sum_sdiff_eq_sub (nest (mono hn hxy)),Window.B,Window.B,
      show primes (Cut.z N y) = _ from Nat.primesBelow_eq_primesLE_sub_one (Cut.z N y),
      show primes (Cut.z N x) = _ from Nat.primesBelow_eq_primesLE_sub_one (Cut.z N x)]
  have point (p : ℕ) (hp : p ∈ strip N x y) :
      x * log N * Z13.a p ≤ log p / ((p:ℝ)-1) ∧
      log p / ((p:ℝ)-1) ≤ y * log N * Z13.a p := by
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hp
    obtain ⟨ht,pr⟩ := mem_filter.mp hm
    have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) (above hn))
    have hp' : (0:ℝ) < p := by exact_mod_cast pr.pos
    have hnd : (0:ℝ) ≤ p-1 := sub_nonneg.mpr (by exact_mod_cast pr.one_le)
    have hu : (p:ℝ) < (N:ℝ)^y := Nat.lt_ceil.mp (mem_range.mp ht)
    have hd : (N:ℝ)^x ≤ p := Nat.ceil_le.mp (le_of_not_gt fun h =>
      ho (mem_filter.mpr ⟨mem_range.mpr h,pr⟩))
    have ha := log_le_log (rpow_pos_of_pos hN _) hd
    have hb := log_le_log hp' hu.le
    rw [log_rpow hN] at ha hb
    rw [Z13.a,mul_one_div,mul_one_div]
    exact ⟨div_le_div_of_nonneg_right ha hnd,div_le_div_of_nonneg_right hb hnd⟩
  have ha := sum_le_sum fun p hp => (point p hp).1
  have hb := sum_le_sum fun p hp => (point p hp).2
  rw [← mul_sum,hsum] at ha hb
  obtain ⟨hx₁,hx₂⟩ := first hn hx
  obtain ⟨hy₁,hy₂⟩ := first hn (hx.trans hxy)
  constructor
  · rw [div_le_iff₀ h₁]
    apply le_of_mul_le_mul_right _ hL
    linarith only [hb,hx₂,hy₁,hl]
  · rw [le_div_iff₀ h₀]
    apply le_of_mul_le_mul_right _ hL
    linarith only [ha,hx₁,hy₂,hl]

private def lost (N : ℕ) (d : ℕ) (x : ℝ) :=
  ∑ p ∈ strip N 0.16 x, 2 * harmonicPairs (d/p) / p

private def panel (b x y : ℝ) := (b-x)^2 * ((y-x+0.000001)/x)

private theorem panel_le (hn : threshold ≤ N) (hd : log d + 2 ≤ b * log N)
    (hx : 0.16 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    lost N d y ≤ lost N d x + panel b x y * (log N)^2 := by
  have hl := Sector.at_tower hn
  have hL : 0 < log N := by linarith only [hl]
  have hb := sub_nonneg.mpr (hxy.trans hy)
  rw [← sub_le_iff_le_add',lost,lost,strip,strip,
    sum_sdiff_eq_sub (nest (mono hn (hx.trans hxy))),sum_sdiff_eq_sub (nest (mono hn hx)),
    sub_sub_sub_cancel_right,← sum_sdiff_eq_sub (nest (mono hn hxy))]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (reciprocal hn
    (by linarith only [hx] : 0.01 ≤ x) hxy).2 (sq_nonneg ((b-x)*log N))).trans_eq
      (by unfold panel; ring))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hm,ho⟩ := mem_sdiff.mp hp
  have pr := (mem_filter.mp hm).2
  have hp' : (0:ℝ) < p := by exact_mod_cast pr.pos
  have hp1 : (0:ℝ) < p-1 := sub_pos.mpr (by exact_mod_cast pr.one_lt)
  rw [Z13.a,mul_one_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) hp1 (sub_le_self _ zero_le_one))
  apply div_le_div_of_nonneg_right _ hp'.le
  by_cases h : p ≤ d
  · have hdp : (0:ℝ) < d := by exact_mod_cast pr.pos.trans_le h
    have hh : (1:ℝ) ≤ (↑(d/p):ℝ) := by exact_mod_cast Nat.div_pos h pr.pos
    have hq := log_le_log (zero_lt_one.trans_le hh) (Nat.cast_div_le (m:=d) (n:=p) (α:=ℝ))
    rw [log_div hdp.ne' hp'.ne'] at hq
    have he : Cut.z N x ≤ p := le_of_not_gt fun k => ho (mem_filter.mpr ⟨mem_range.mpr k,pr⟩)
    have hz := R51.three_le_z hn (by linarith only [hx] : 0.01 ≤ x)
    have ht := (R51.log_z hn (by linarith only [hx] : 0.01 ≤ x)).1.trans
      (log_le_log (by exact_mod_cast (show 0 < Cut.z N x by omega)) (Nat.cast_le.mpr he))
    exact (BL15.harmonic_upper _).trans (pow_le_pow_left₀
      (by linarith only [log_nonneg hh]) (by linarith only [hq,ht,hd]) 2)
  rw [Nat.div_eq_of_lt (lt_of_not_ge h),show harmonicPairs 0 = 0 by simp [harmonicPairs,J18a.pairs],
    mul_zero]
  exact sq_nonneg _

private def loss (b : ℝ) :=
  let t := (b-0.16)/4
  panel b 0.16 (0.16+t) + panel b (0.16+t) (0.16+2*t) +
    panel b (0.16+2*t) (0.16+3*t) + panel b (0.16+3*t) b

private theorem residual (hn : threshold ≤ N) (he : Even N) {l : ℝ}
    (hl : 0.01 ≤ l) (hb : 0.16 ≤ b) (hlb : l + 0.000001 ≤ b) :
    (l^2/2 - loss b) * (log N)^2 ≤
      2.006 * CN N * G N (Cut.high N) (modulus front * Cut.z N l) := by
  let d := Cut.z N l
  let r := Cut.high N
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hL := K15.huge hn
  have hd : 3 ≤ d := R51.three_le_z hn hl
  have hlog : l * log N ≤ log d ∧ log d ≤ l * log N + 1 := R51.log_z hn hl
  have hz : 0.16 * log N ≤ log r :=
    (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.16)).1
  have hr : 3 ≤ r := R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.16)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hfront : front ⊆ primes r := by
    have h : 97 < r := by
      have hh : log (97 : ℝ) < log r := by
        linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 97), hz, hL]
      exact_mod_cast (log_lt_log_iff (by norm_num) hr').mp hh
    have hu : ∀ p ∈ front, p ≤ 97 ∧ p.Prime := by decide +kernel
    exact fun p hp => mem_filter.mpr
      ⟨mem_range.mpr ((hu p hp).1.trans_lt h), (hu p hp).2⟩
  have htop : log d + 2 ≤ b * log N := by
    linarith only [hlog.2,hL,mul_le_mul_of_nonneg_right hlb (by linarith only [hL] : 0 ≤ log N)]
  have hs : harmonicPairs d ≤ BL15.mass r d + lost N d b := by
    refine BL15.loss _ (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2) ?_
    intro p hp h₁ h₂
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hu := (R51.log_z hn (by linarith only [hb] : 0.01 ≤ b)).1
    have hh : p < Cut.z N b := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      exact lt_of_not_ge fun h => by
        have h3 := R51.three_le_z hn (by linarith only [hb] : 0.01 ≤ b)
        linarith only [htop,hu,log_le_log hp' (Nat.cast_le.mpr h₂),
          log_le_log (by exact_mod_cast (show 0 < Cut.z N b by omega)) h]
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hh,hp⟩,
      fun h => h₁.not_gt (mem_range.mp (mem_filter.mp h).1)⟩
  have hloss : lost N d b ≤ loss b * (log N)^2 := by
    let t := (b-0.16)/4
    have h₁ : 0.16 ≤ 0.16+t := by unfold t; linarith
    have h₂ : 0.16+t ≤ 0.16+2*t := by unfold t; linarith
    have h₃ : 0.16+2*t ≤ 0.16+3*t := by unfold t; linarith
    have h₄ : 0.16+3*t ≤ b := by unfold t; linarith
    have h₀ : lost N d 0.16 = 0 := by simp [lost,strip]
    change _ ≤ (panel b 0.16 (0.16+t) + panel b (0.16+t) (0.16+2*t) +
      panel b (0.16+2*t) (0.16+3*t) + panel b (0.16+3*t) b) * (log N)^2
    linarith only [h₀,panel_le hn htop le_rfl h₁ (h₂.trans (h₃.trans h₄)),
      panel_le hn htop h₁ h₂ (h₃.trans h₄),panel_le hn htop (h₁.trans h₂) h₃ h₄,
      panel_le hn htop (h₁.trans (h₂.trans h₃)) h₄ le_rfl]
  have hx : 0 ≤ l * log N := mul_nonneg (by linarith only [hl]) (by linarith only [hL])
  change _ ≤ 2.006 * CN N * G N r (modulus front * d)
  linarith only [hs,hloss, J18a.harmonic_lower (by omega : 1 ≤ d),
    BL15.kept_le hN.ne' he hfront (le_refl (modulus front * d)),pow_le_pow_left₀ hx hlog.1 2]

private def main (N M : ℕ) (x : ℝ) := CN N * G M (Cut.z N x) (M68.limit N)

private theorem step (hn : threshold ≤ N) (he : Even N) (hm : Even M)
    (hf : fits M N (Cut.high N) (Cut.z N 0.46)) (x y l b c : ℝ)
    (h : 0.16 ≤ x ∧ x + 0.000001 ≤ y ∧ y ≤ 0.46 ∧ 0.01 ≤ l ∧ 0.16 ≤ b ∧
      l + 0.000001 ≤ b ∧ y + l ≤ 0.48999 ∧
      2.006 * c ≤ ((y-x-0.000001)/y) * (l^2/2-loss b)) :
    main N M x + c * (log N)^2 ≤ main N M y := by
  obtain ⟨hx,hxy,hy,hl,hb,hlb,hd,hc⟩ := h
  let t := modulus front * Cut.z N l
  have hL := K15.huge hn
  have hp : 0 < log N := by linarith only [hL]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_trans (by decide) (above hn))
  have hx' : 0.01 ≤ x := by linarith
  have hy' : 0.01 ≤ y := by linarith
  have hxy' : x ≤ y := by linarith
  have hmod : 1 ≤ modulus front ∧ modulus front ≤ 10^40 := by decide +kernel
  have hv := R51.three_le_z hn hy'
  have hz := R51.three_le_z hn hl
  have ht : 1 ≤ t := Nat.mul_pos hmod.1 (by omega : 0 < Cut.z N l)
  have prod : Cut.z N y * t ≤ M68.limit N := by
    have hm' : (0 : ℝ) < modulus front := by exact_mod_cast hmod.1
    have hmu := log_le_sub_one_of_pos hm'
    have hmax : (modulus front : ℝ) ≤ 10^40 := by exact_mod_cast hmod.2
    have hv' : (0:ℝ) < Cut.z N y := by exact_mod_cast (show 0 < Cut.z N y by omega)
    have hz' : (0:ℝ) < Cut.z N l := by exact_mod_cast (show 0 < Cut.z N l by omega)
    apply Nat.le_floor
    unfold t
    rw [Nat.cast_mul,Nat.cast_mul,← log_le_log_iff (by positivity) (rpow_pos_of_pos hN _),
      log_mul hv'.ne' (by positivity),log_mul hm'.ne' hz'.ne',log_rpow hN]
    linarith only [hL,(R51.log_z hn hy').2,(R51.log_z hn hl).2,hmu,hmax,
      mul_le_mul_of_nonneg_right hd hp.le]
  have hu : Cut.high N ≤ Cut.z N x := mono hn hx
  have hgain := insert_band hm hu (mono hn hxy') prod (fun p h => hf.2 p (mem_sdiff.mpr
    ⟨nest (mono hn hy) (mem_sdiff.mp h).1, fun k => (mem_sdiff.mp h).2 (nest hu k)⟩))
  rw [same hf] at hgain
  have hn0 : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hw := mul_le_mul_of_nonneg_right (reciprocal hn hx' hxy').1
    (mul_nonneg hn0 (G_pos he ht (Cut.high N)).le)
  have hr := mul_le_mul_of_nonneg_left (residual hn he hl hb hlb)
    (div_nonneg (by linarith only [hxy]) (by linarith only [hy']) : 0 ≤ (y-x-0.000001)/y)
  change _ ≤ _ * (2.006 * CN N * G N (Cut.high N) t) at hr
  unfold main
  unfold strip at hw
  linarith only [mul_le_mul_of_nonneg_left hgain hn0,hw,hr,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (log N))]

/-- The norm estimate depends on the length of the interval, while the target
used for the residue classes may be any even integer. -/
private theorem endpoint (hn : threshold ≤ N) (he : Even M) :
    (Cut.z N 0.46:ℝ) + Selberg.norm M (M68.limit N) (Cut.z N 0.46) ^ 2 ≤ H N / 10^150 := by
  let z := Cut.z N 0.46
  obtain ⟨hd,hl,hu⟩ := M68.limit_bounds hn
  have hL := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hL]
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd' : 0 < (M68.limit N:ℝ) := by exact_mod_cast (by omega : 0 < M68.limit N)
  have h : Selberg.norm M (M68.limit N) z ≤ (M68.limit N:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_right (show log (M68.limit N) ≤ log N by linarith only [hu,hp]) 1) hd'.le)
    refine le_trans ?_ (Y09.aggregate (D := M68.limit N) (T := family z (M68.limit N))
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (weight_le he hs)
  have hz : 3 ≤ z := R51.three_le_z hn (by norm_num)
  have hz' : (z:ℝ) ≤ ((M68.limit N:ℝ) * (1 + log N))^2 := by
    apply (log_le_log_iff (by exact_mod_cast (show 0 < z by omega)) (by positivity)).mp
    rw [log_pow,log_mul hd'.ne' (by positivity),Nat.cast_ofNat]
    have ht : log z ≤ 0.46 * log N + 1 := (R51.log_z hn (by norm_num)).2
    linarith only [ht,hl,hL,log_nonneg (show 1 ≤ 1 + log N by linarith)]
  refine (add_le_add hz' (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) h 2)).trans ?_
  refine le_trans ?_ (Sector.tiny_bound hn)
  rw [← two_mul,Sector.tiny]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_pow,log_mul hd'.ne' (by positivity),
    log_div hN.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hu,hL,Sector.log_cut hL,log_two_lt_d9]

private theorem segment0 (hn : threshold ≤ N) (he : Even N) (hm : Even M)
    (hf : fits M N (Cut.high N) (Cut.z N 0.46)) :
    main N M 0.16 + 0.00499676573771 * (log N)^2 ≤ main N M 0.21 := by
  linarith only [
    step hn he hm hf 0.16 0.17 0.31999 0.319991 0.00119110204297 (by norm_num [loss,panel]),
    step hn he hm hf 0.17 0.18 0.30999 0.309991 0.00108775387674 (by norm_num [loss,panel]),
    step hn he hm hf 0.18 0.19 0.29999 0.299991 0.00099230109111 (by norm_num [loss,panel]),
    step hn he hm hf 0.19 0.20 0.28999 0.289991 0.00090386607766 (by norm_num [loss,panel]),
    step hn he hm hf 0.20 0.21 0.27999 0.279991 0.00082174264923 (by norm_num [loss,panel])]

private theorem segment1 (hn : threshold ≤ N) (he : Even N) (hm : Even M)
    (hf : fits M N (Cut.high N) (Cut.z N 0.46)) :
    main N M 0.21 + 0.00306291368993 * (log N)^2 ≤ main N M 0.26 := by
  linarith only [
    step hn he hm hf 0.21 0.22 0.26999 0.269991 0.00074535742289 (by norm_num [loss,panel]),
    step hn he hm hf 0.22 0.23 0.25999 0.259991 0.00067424131424 (by norm_num [loss,panel]),
    step hn he hm hf 0.23 0.24 0.24999 0.249991 0.00060800819924 (by norm_num [loss,panel]),
    step hn he hm hf 0.24 0.25 0.23999 0.239991 0.00054633874287 (by norm_num [loss,panel]),
    step hn he hm hf 0.25 0.26 0.22999 0.229991 0.00048896801069 (by norm_num [loss,panel])]

private theorem segment2 (hn : threshold ≤ N) (he : Even N) (hm : Even M)
    (hf : fits M N (Cut.high N) (Cut.z N 0.46)) :
    main N M 0.26 + 0.00172126509622 * (log N)^2 ≤ main N M 0.31 := by
  linarith only [
    step hn he hm hf 0.26 0.27 0.21999 0.219991 0.00043567589096 (by norm_num [loss,panel]),
    step hn he hm hf 0.27 0.28 0.20999 0.209991 0.00038627963448 (by norm_num [loss,panel]),
    step hn he hm hf 0.28 0.29 0.19999 0.199991 0.00034062801267 (by norm_num [loss,panel]),
    step hn he hm hf 0.29 0.30 0.18999 0.189991 0.00029859673046 (by norm_num [loss,panel]),
    step hn he hm hf 0.30 0.31 0.17999 0.179991 0.00026008482765 (by norm_num [loss,panel])]

private theorem segment3 (hn : threshold ≤ N) (he : Even N) (hm : Even M)
    (hf : fits M N (Cut.high N) (Cut.z N 0.46)) :
    main N M 0.31 + 0.00083976328128 * (log N)^2 ≤ main N M 0.36 := by
  linarith only [
    step hn he hm hf 0.31 0.32 0.16999 0.169991 0.00022501187363 (by norm_num [loss,panel]),
    step hn he hm hf 0.32 0.33 0.15999 0.16 0.00019331581331 (by norm_num [loss,panel]),
    step hn he hm hf 0.33 0.34 0.14999 0.16 0.00016490785291 (by norm_num [loss,panel]),
    step hn he hm hf 0.34 0.35 0.13999 0.16 0.00013954736063 (by norm_num [loss,panel]),
    step hn he hm hf 0.35 0.36 0.12999 0.16 0.00011698038080 (by norm_num [loss,panel])]

private theorem segment4 (hn : threshold ≤ N) (he : Even N) (hm : Even M)
    (hf : fits M N (Cut.high N) (Cut.z N 0.46)) :
    main N M 0.36 + 0.00032956823776 * (log N)^2 ≤ main N M 0.41 := by
  linarith only [
    step hn he hm hf 0.36 0.37 0.11999 0.16 0.00009698041241 (by norm_num [loss,panel]),
    step hn he hm hf 0.37 0.38 0.10999 0.16 0.00007934479666 (by norm_num [loss,panel]),
    step hn he hm hf 0.38 0.39 0.09999 0.16 0.00006389166027 (by norm_num [loss,panel]),
    step hn he hm hf 0.39 0.40 0.08999 0.16 0.00005045731729 (by norm_num [loss,panel]),
    step hn he hm hf 0.40 0.41 0.07999 0.16 0.00003889405113 (by norm_num [loss,panel])]

private theorem segment5 (hn : threshold ≤ N) (he : Even N) (hm : Even M)
    (hf : fits M N (Cut.high N) (Cut.z N 0.46)) :
    main N M 0.41 + 0.00007781170311 * (log N)^2 ≤ main N M 0.46 := by
  linarith only [
    step hn he hm hf 0.41 0.42 0.06999 0.16 0.00002906821345 (by norm_num [loss,panel]),
    step hn he hm hf 0.42 0.43 0.05999 0.16 0.00002085858830 (by norm_num [loss,panel]),
    step hn he hm hf 0.43 0.44 0.04999 0.16 0.00001415497937 (by norm_num [loss,panel]),
    step hn he hm hf 0.44 0.45 0.03999 0.16 0.00000885698559 (by norm_num [loss,panel]),
    step hn he hm hf 0.45 0.46 0.02999 0.16 0.00000487293640 (by norm_num [loss,panel])]

private theorem extended_mass (hn : threshold ≤ N) (he : Even N) (hm : Even M)
    (hf : fits M N (Cut.high N) (Cut.z N 0.46)) :
    (log N)^2 ≤ 23.328461 * CN N * G M (Cut.z N 0.46) (M68.limit N) := by
  have h : (log N)^2 ≤ 31.409 * main N M 0.16 := by
    change _ ≤ 31.409 * (CN N * G M (Cut.high N) (M68.limit N))
    rw [same hf,← mul_assoc]
    exact BL15.mass_lower hn he
  rw [mul_assoc]
  change _ ≤ 23.328461 * main N M 0.46
  linarith only [h,sq_nonneg (log N),segment0 hn he hm hf,segment1 hn he hm hf,
    segment2 hn he hm hf,segment3 hn he hm hf,segment4 hn he hm hf,segment5 hn he hm hf]

/-- The additional primes are imposed on the prime coordinate alone, without
changing the required roughness of the complement. -/
theorem high_upper (hn : threshold ≤ N) (he : Even N) :
    ((K05.base N (Cut.high N)).card : ℝ) ≤ 23.328462 * H N := by
  obtain ⟨M,hm,hf⟩ := choose_target he
    (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.16)) (Cut.z N 0.46)
  have hd : 1 ≤ M68.limit N := le_trans (by decide) (M68.limit_bounds hn).1
  have hu : (N:ℝ) / G M (Cut.z N 0.46) (M68.limit N) ≤ 23.328461 * H N := by
    have hl : 0 < log N := by linarith only [Sector.at_tower hn]
    rw [H,← mul_div_assoc,div_le_div_iff₀ (G_pos hm hd _) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (extended_mass hn he hm hf) (Nat.cast_nonneg N)]
  have hs := sift hf hm hd
  change ((K05.base N (Cut.z N 0.16)).card:ℝ) ≤ _
  linarith only [hs,hu,endpoint hn hm,P13.hpos (above hn)]

/-- Finite joint bound with the original weighted moment on the late primes. -/
theorem improved (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 895.113791 * H N := by
  have h := (BE14.weighted_moment hn he BE12.rate (fun i _ => BE12.rate_nonneg i)).trans
    (mul_le_mul_of_nonneg_right Balance56.finite_numeric (P13.hpos (above hn)).le)
  linarith only [BE12.weighted hn,h,high_upper hn he,P13.hpos (above hn)]

end Article169.BG14
