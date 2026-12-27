import Fine89

/-! R90. Switched wing at 371/1149. An exact logarithmic primitive for the inner sum
and an affine majorant at each midpoint of the outer mesh. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.E90N01
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A88N05 (region abovePrimes partners)
open A88N10 (eps W_nn)
open private Article169.C89N04.strip_mass_low from C89N04
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15

variable {N m r s i : ℕ} {a b x y : ℝ}

def S (N : ℕ) : Finset ℕ :=
  (((primes N) ×ˢ (primes N)).filter fun p =>
    100/1149 ≤ size N p.1 ∧ size N p.1 < 371/1149 ∧
    371/1149 ≤ size N p.2 ∧ size N p.1 + 2 * size N p.2 < 1 ∧
    p.1 * p.2 ≤ N).image fun p => p.1 * p.2

theorem mem_S :
    m ∈ S N ↔ ∃ r s, r ∈ primes N ∧ s ∈ primes N ∧
      100/1149 ≤ size N r ∧ size N r < 371/1149 ∧
      371/1149 ≤ size N s ∧ size N r + 2 * size N s < 1 ∧
      r*s ≤ N ∧ r*s = m := by
  constructor
  · intro h
    obtain ⟨⟨r,s⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨h,ha,hb,hc,hd,hN⟩ := mem_filter.mp hp
    exact ⟨r,s,(mem_product.mp h).1,(mem_product.mp h).2,ha,hb,hc,hd,hN,he⟩
  rintro ⟨r,s,hr,hs,ha,hb,hc,hd,hN,he⟩
  exact mem_image.mpr ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,ha,hb,hc,hd,hN⟩,he⟩

theorem cover (hr : r ∈ primes N) (hs : s ∈ primes N)
    (ha : 100/1149 ≤ size N r) (hb : size N r < 371/1149)
    (hc : 371/1149 ≤ size N s) (hd : size N r + 2 * size N s < 1)
    (hN : r*s ≤ N) : r*s ∈ S N :=
  mem_S.mpr ⟨r,s,hr,hs,ha,hb,hc,hd,hN,rfl⟩

#print axioms mem_S
#print axioms cover

/-- Enlarge the set of pairs to closed logarithmic strips for the upper sum. -/
private def ys (N r : ℕ) := strip N (371/1149) ((1 - size N r)/2)
private def count (N m : ℕ) : ℝ := (partners (abovePrimes N (371/1149)) N m).card
private def row (N r : ℕ) : ℝ := ∑ s ∈ ys N r, count N (r*s)

private lemma row_nonneg (N r : ℕ) : 0 ≤ row N r :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

section
open scoped LSeries.notation
open ArithmeticFunction hiding log id

private theorem prime_count {x : ℝ} (hx : 2 ≤ x) (hl : 10^38 ≤ log x)
    (s : Finset ℕ) (hs : ∀ t ∈ s, t.Prime ∧ (t:ℝ) ≤ x) :
    (s.card:ℝ) * log x ≤ 1.000000000001 * x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hl0 : 0 < log x := by linarith only [hl]
  let y := x / (10^14 * log x)
  have hy : 0 < y := by unfold y; positivity
  have hy' : log x ≤ 1.0000000000001 * log y := by
    have h := log_le_sub_one_of_pos (div_pos hl0 (by norm_num : (0:ℝ) < 10^14))
    rw [log_div hl0.ne' (by norm_num),log_pow] at h
    unfold y
    rw [log_div hx0.ne' (by positivity),log_mul (by norm_num) hl0.ne',log_pow]
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith only [h,hl,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hs1 : (∑ t ∈ s, Λ t) ≤ 1.00000000000001 * x := by
    have sub : s ⊆ Ioc 0 ⌊x⌋₊ := fun t ht =>
      mem_Ioc.mpr ⟨(hs t ht).1.pos,Nat.le_floor (hs t ht).2⟩
    have hv := (le_abs_self _).trans (A81N11.psi_fourteen hx hl)
    have hp : (10:ℝ)^14 ≤ log x ^ 14 :=
      le_trans (by norm_num : (10:ℝ)^14 ≤ 10^14)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hl] : (10:ℝ) ≤ log x) _)
    have h := div_le_div_of_nonneg_left hx0.le (by norm_num : (0:ℝ) < 10^14) hp
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    change Chebyshev.psi x ≤ _
    linarith only [hv,h]
  have hs2 : (∑ t ∈ s, if (t:ℝ) ≤ y then log x else 0) ≤ x / 10^14 := by
    have sub : s.filter (fun t : ℕ => (t:ℝ) ≤ y) ⊆ Ioc 0 ⌊y⌋₊ := by
      intro t ht
      exact mem_Ioc.mpr ⟨(hs t (mem_filter.mp ht).1).1.pos,Nat.le_floor (mem_filter.mp ht).2⟩
    have h := card_le_card sub
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans (Nat.floor_le hy.le)) hl0.le).trans_eq ?_
    unfold y
    field_simp
  have hs3 : ∑ _ ∈ s, log x ≤ ∑ t ∈ s, (1.0000000000001 * Λ t + if (t:ℝ) ≤ y then log x else 0) := by
    refine sum_le_sum fun t ht => ?_
    split
    · exact le_add_of_nonneg_left (mul_nonneg (by norm_num) vonMangoldt_nonneg)
    · rename_i h
      rw [add_zero,vonMangoldt_apply_prime (hs t ht).1]
      exact hy'.trans (mul_le_mul_of_nonneg_left (log_le_log hy ((lt_of_not_ge h).le)) (by norm_num))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hs3
  linarith only [hs1,hs2,hs3,hx0]

end

/- A lower bound for the remaining log size suffices for prime_count.
The partner band may be arbitrary, provided all its members are prime. -/
private lemma per_row (hn : threshold ≤ N) {B : Finset ℕ}
    (hB : ∀ t ∈ B, Nat.Prime t) (pr : r.Prime) (ps : s.Prime)
    (h0 : 0.3 ≤ 1-size N r-size N s) :
    ((partners B N (r*s)).card:ℝ) ≤
      1.000000000001 * (N:ℝ) / (r*s:ℕ) / ((1-size N r-size N s) * log N) := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hn0 : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hn0.ne',Nat.cast_mul,log_mul hr0.ne' hs0.ne',size,size,
      sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
    ring
  have hlog : 10^38 ≤ log ((N:ℝ)/(r*s:ℕ)) := by
    linarith only [Grid80.tall hn,eq,mul_le_mul_of_nonneg_right h0 hL.le]
  have hz : 0 < 1-size N r-size N s := by linarith only [h0]
  rw [le_div_iff₀ (mul_pos hz hL),eq,mul_div_assoc]
  apply prime_count
    (by linarith only [hlog,log_le_sub_one_of_pos (div_pos hN hn0)]) hlog
  intro t ht
  obtain ⟨hb,hprod⟩ := mem_filter.mp ht
  refine ⟨hB t hb,(le_div_iff₀ hn0).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hprod

/- Keep the lower endpoint 100/1149, without rounding it down. -/
private lemma reduction (N : ℕ) :
    ((region (S N) (abovePrimes N (371/1149)) N).card : ℝ) ≤
      ∑ r ∈ strip N (100/1149) (371/1149), row N r := by
  have heq : (region (S N) (abovePrimes N (371/1149)) N).card =
      ∑ m ∈ S N, (partners (abovePrimes N (371/1149)) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  let T := (strip N (100/1149) (371/1149)).sigma (ys N)
  have hsub : S N ⊆ T.image C86N05.mulPair := by
    intro m hm
    obtain ⟨r,s,hr,hs,ha,hb,hc,hd,_,rfl⟩ := mem_S.mp hm
    refine mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_filter.mpr ⟨hr,ha,hb.le⟩
    · exact mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hd]⟩
  change (∑ m ∈ S N, count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := count N)
    (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold T
  rw [sum_sigma]
  exact le_rfl


private def D (x : ℝ) := x*(1-x)
private def L (x : ℝ) := log ((778/1149-x)/(371/1149))
private def G (x : ℝ) := L x / D x
private def scale (N : ℕ) := 1.000000000001 * (N:ℝ) / log N

private lemma scale_nn (N : ℕ) : 0 ≤ scale N :=
  div_nonneg (by positivity) (log_natCast_nonneg _)

private lemma D_low (ha : 0.087 ≤ x) (hb : x ≤ 371/1149) : 0.075 ≤ D x := by
  unfold D
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-0.087-x by linarith only [hb])]

private def f (x t : ℝ) := (1-x) / (t * (1-x-t))
private def F (x t : ℝ) := log t - log (1-x-t)

private lemma falling (ha : 371/1149 ≤ a) (hab : a ≤ b) (hb : b ≤ (1-x)/2) :
    f x b ≤ f x a := by
  have h1 : 0 < a := by linarith only [ha]
  have h2 : 0 < 1-x-a := by linarith only [ha,hab,hb]
  apply div_le_div_of_nonneg_left (by linarith only [ha,hab,hb]) (mul_pos h1 h2)
  linarith only [mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 1-x-b-a by linarith only [hab,hb])]

private lemma deriv {t : ℝ} (ha : 371/1149 ≤ t) (hb : t ≤ (1-x)/2) :
    HasDerivAt (F x) (f x t) t := by
  have h1 : 0 < t := by linarith only [ha]
  have h2 : 0 < 1-x-t := by linarith only [ha,hb]
  have hd := ((hasDerivAt_id' t).log h1.ne').sub
    (((hasDerivAt_id' t).const_sub (1-x)).log h2.ne')
  convert hd using 1
  · rfl
  unfold f
  field_simp
  ring

private lemma increment (ha : 371/1149 ≤ a) (hab : a ≤ b) (hb : b ≤ (1-x)/2) :
    f x b ≤ f x a ∧ (b-a)*f x b ≤ F x b-F x a := by
  refine ⟨falling ha hab hb,?_⟩
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (F x) (f x) h
    (fun t ht => (deriv (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht => deriv (ha.trans ht.1.le) (ht.2.le.trans hb))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp
    ((falling (ha.trans ht.1.le) ht.2.le hb).trans hd.le)

private lemma inner (hn : threshold ≤ N) (hb : size N r ≤ 371/1149) :
    (∑ s ∈ ys N r, W N s * f (size N r) (size N s)) ≤ L (size N r) + eps*10 := by
  let x := size N r
  have ht : 371/1149 ≤ (1-x)/2 := by unfold x; linarith only [hb]
  have h1 : 0 < 1-x := by linarith only [ht]
  have h2 : 0 < 1-x-371/1149 := by linarith only [ht]
  have h0 : 0 ≤ f x ((1-x)/2) := by
    unfold f
    rw [show 1-x-(1-x)/2 = (1-x)/2 by ring]
    positivity
  have h := A88N10.fall hn (by norm_num : (0.10:ℝ) ≤ 371/1149) ht (f x) (F x) h0
    (fun _ _ hl huv hv => increment hl huv hv)
  have he : F x ((1-x)/2)-F x (371/1149) = L x := by
    unfold F L
    rw [show 1-x-(1-x)/2 = (1-x)/2 by ring,
        show 778/1149-x = 1-x-371/1149 by ring,log_div h2.ne' (by norm_num)]
    ring
  have hs : f x (371/1149) ≤ 10 := by
    unfold f
    apply (div_le_iff₀ (mul_pos (by norm_num) h2)).mpr
    linarith only [ht]
  rw [he] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num [eps])))

private lemma row_bound (hn : threshold ≤ N) (hr : r ∈ primes N)
    (ha : 0.087 ≤ size N r) (hb : size N r ≤ 371/1149) :
    row N r ≤ scale N * (W N r * ((L (size N r)+eps*10)/D (size N r))) := by
  have pr := (mem_filter.mp hr).2
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hd : 0 < D (size N r) := lt_of_lt_of_le (by norm_num) (D_low ha hb)
  unfold row
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (inner hn hb) hd.le) (W_nn N r)) (scale_nn N))
  rw [sum_div,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hlo,ht⟩ := mem_filter.mp hs
  have ps := (mem_filter.mp hs).2
  have hz : 0.3 ≤ 1-size N r-size N s := by linarith only [hb,ht]
  refine (per_row hn (B := abovePrimes N (371/1149)) (fun _ h => (mem_filter.mp h).2.1)
    pr ps hz).trans_eq ?_
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have h1 : 0 < size N r := by linarith only [ha]
  have h2 : 0 < size N s := by linarith only [hlo]
  have h3 : 0 < 1-size N r := by linarith only [hb]
  have h4 : 0 < 1-size N r-size N s := by linarith only [hz]
  rw [Nat.cast_mul,W,W,scale,D,f]
  field_simp

#print axioms row_bound

private lemma mass (hn : threshold ≤ N) {S : Finset ℕ} (ha : 0.087 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) : ∑ r ∈ S, W N r ≤ b-a+eps :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => W_nn _ _)).trans (Article169.C89N04.strip_mass_low hn ha hab)

private lemma fall (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hab : a ≤ b)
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

private def X (i : ℕ) := 10000 + i
private def node (i : ℕ) : ℝ := (X i : ℝ) / 114900
private lemma grid_cover (N : ℕ) :
    ∑ r ∈ strip N (100/1149) (371/1149), row N r ≤
      ∑ i ∈ range 27100, ∑ r ∈ strip N (node i) (node (i+1)), row N r := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (row_nonneg N)
    node (strip N) hsub 27100 (by decide)
  rw [show node 0 = 100/1149 by norm_num [node,X],
      show node 27100 = 371/1149 by norm_num [node,X]] at h
  exact h

private lemma node_bounds (hi : i < 27100) :
    0.087 ≤ node i ∧ node i ≤ node (i+1) ∧ node (i+1) ≤ 371/1149 := by
  have h : (i:ℝ) ≤ 27099 := by exact_mod_cast (show i ≤ 27099 by omega)
  unfold node X
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) i]
  constructor <;> linarith only [h]

/- The line at the midpoint is lifted by a uniform quadratic remainder.
The log tangent handles the numerator. The denominator is exactly quadratic. -/
private def J (z : ℝ) :=
  (1/(778/1149-z) + G z*(1-2*z)) / D z

private def line (z x : ℝ) := G z - J z*(x-z) + 0.00000007
private def integral (z x : ℝ) := (G z + 0.00000007)*x - J z*(x-z)^2/2

variable {z : ℝ}

private lemma L_nn (hb : x ≤ 371/1149) : 0 ≤ L x := by
  unfold L
  exact log_nonneg ((le_div_iff₀ (by norm_num : (0:ℝ) < 371/1149)).mpr
    (by linarith only [hb]))

private lemma G_bounds (ha : 0.087 ≤ x) (hb : x ≤ 371/1149) : 0 ≤ G x ∧ G x ≤ 14 := by
  have hd := D_low ha hb
  have hd0 : 0 < D x := by linarith only [hd]
  have hu : 0 < (778/1149-x)/(371/1149) := by
    apply div_pos _ (by norm_num)
    linarith only [hb]
  have hl : L x ≤ 1 := by
    unfold L
    linarith only [log_le_sub_one_of_pos hu,ha]
  unfold G
  exact ⟨div_nonneg (L_nn hb) hd0.le,(div_le_iff₀ hd0).mpr (by linarith only [hl,hd])⟩

private lemma J_bounds (ha : 0.087 ≤ x) (hb : x ≤ 371/1149) : 0 ≤ J x ∧ J x ≤ 230 := by
  have hd := D_low ha hb
  have hd0 : 0 < D x := by linarith only [hd]
  have hp : 0 < 778/1149-x := by linarith only [hb]
  have h1 : 0 ≤ 1-2*x := by linarith only [hb]
  obtain ⟨hg,hg'⟩ := G_bounds ha hb
  have h2 : 1/(778/1149-x) ≤ 3 := (div_le_iff₀ hp).mpr (by linarith only [hb])
  unfold J
  refine ⟨by positivity,(div_le_iff₀ hd0).mpr ?_⟩
  linarith only [hd,h2,hg',mul_nonneg hg (show 0 ≤ x by linarith only [ha])]

private lemma log_line (hx : x ≤ 371/1149) (hz : z ≤ 371/1149) :
    L x ≤ L z - (1/(778/1149-z))*(x-z) := by
  have hx' : 0 < 778/1149-x := by linarith only [hx]
  have hz' : 0 < 778/1149-z := by linarith only [hz]
  have h := log_le_sub_one_of_pos (div_pos hx' hz')
  rw [log_div hx'.ne' hz'.ne'] at h
  have e : (778/1149-x)/(778/1149-z)-1 = -(1/(778/1149-z))*(x-z) := by
    linear_combination (div_self hz'.ne')
  rw [e] at h
  unfold L
  rw [log_div hx'.ne' (by norm_num),log_div hz'.ne' (by norm_num)]
  linarith only [h]

private lemma major (ha : 0.087 ≤ z) (hb : z ≤ 371/1149)
    (hx : 0.087 ≤ x) (hy : x ≤ 371/1149) (hl : -(1/229800) ≤ x-z) (hu : x-z ≤ 1/229800) :
    (L x + eps*10)/D x ≤ line z x := by
  have hd := D_low hx hy
  have hz : 0 < D z := lt_of_lt_of_le (by norm_num) (D_low ha hb)
  have hg : G z * D z = L z := div_mul_cancel₀ _ hz.ne'
  have hj : J z * D z = 1/(778/1149-z) + G z*(1-2*z) := div_mul_cancel₀ _ hz.ne'
  have he : line z x * D x =
      L z - (1/(778/1149-z))*(x-z) - (G z + J z*(1-x-z))*(x-z)^2 + 0.00000007*D x := by
    rw [← hg,show 1/(778/1149-z) = J z * D z - G z*(1-2*z) by linarith only [hj]]
    unfold line D
    ring
  have hsq : (x-z)^2 ≤ (1/229800:ℝ)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  obtain ⟨hj0,hj1⟩ := J_bounds ha hb
  have hq : G z + J z*(1-x-z) ≤ 244 := by
    linarith only [(G_bounds ha hb).2,hj1,
      mul_nonneg hj0 (show 0 ≤ x+z by linarith only [ha,hx])]
  apply (div_le_iff₀ (show 0 < D x by linarith only [hd])).mpr
  rw [he,eps]
  linarith only [log_line hy hb,hd,mul_le_mul_of_nonneg_right hq (sq_nonneg (x-z)),hsq]

private lemma strip_bound (hn : threshold ≤ N)
    (ha : 0.087 ≤ a) (hb : b ≤ 371/1149) (hab : b-a = 1/114900) (hm : z = (a+b)/2) :
    (∑ r ∈ strip N a b, row N r) ≤ scale N * (G z / 114900 + 8/10^13) := by
  have h1 : a ≤ z := by linarith only [hab,hm]
  have h2 : z ≤ b := by linarith only [hab,hm]
  have hz := ha.trans h1
  have hz' := h2.trans hb
  have hdx (t : ℝ) (ht : a ≤ t) (ht' : t ≤ b) :=
    major hz hz' (ha.trans ht) (ht'.trans hb)
      (by linarith only [ht,hab,hm]) (by linarith only [ht',hab,hm])
  have h0 : 0 ≤ line z b := by
    have hd : 0 ≤ D b := le_trans (by norm_num) (D_low (ha.trans (h1.trans h2)) hb)
    exact (div_nonneg (add_nonneg (L_nn hb) (by norm_num [eps])) hd).trans (hdx b (h1.trans h2) le_rfl)
  obtain ⟨hj,hj'⟩ := J_bounds hz hz'
  have h := fall hn ha (h1.trans h2) (line z) (integral z) h0 (by
    intro u v _ huv _
    unfold integral line
    constructor
    · linarith only [mul_nonneg hj (sub_nonneg.mpr huv)]
    linarith only [mul_nonneg hj (sq_nonneg (v-u))])
  have he : integral z b - integral z a = (G z + 0.00000007)/114900 := by
    unfold integral
    rw [show a-z = -(b-z) by linarith only [hm],neg_sq]
    linarith only [congrArg (fun t : ℝ => (G z + 0.00000007)*t) hab]
  have hl : line z a ≤ 15 := by
    unfold line
    rw [show a-z = -(1/229800) by linarith only [hab,hm]]
    linarith only [(G_bounds hz hz').2,hj']
  rw [he,eps] at h
  have hu : ∑ r ∈ strip N a b, W N r * line z (size N r) ≤ G z / 114900 + 8/10^13 := by
    linarith only [h,hl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (scale_nn N))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  exact (row_bound hn hr (ha.trans hl) (hu.trans hb)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdx _ hl hu) (W_nn _ _)) (scale_nn N))

#print axioms strip_bound
/- Midpoints are represented with denominator 229800.
At a midpoint z, R/V = (1-z-2*(371/1149))/(1-z).
The polynomial uses the common denominator for odd degrees 1 to 19. -/
private def Z (i : ℕ) := 20001 + 2*i
private def V (i : ℕ) := 229800 - Z i
private def R (i : ℕ) := 81400 - Z i
private def center (i : ℕ) := (Z i:ℝ)/229800

private def numerator (r v : ℕ) :=
  4*229800*10^16 * (
      14549535*r^1*v^18 +
      4849845*r^3*v^16 +
      2909907*r^5*v^14 +
      2078505*r^7*v^12 +
      1616615*r^9*v^10 +
      1322685*r^11*v^8 +
      1119195*r^13*v^6 +
      969969*r^15*v^4 +
      855855*r^17*v^2 +
      765765*r^19*v^0)
private def price (i : ℕ) :=
  numerator (R i) (V i) / (14549535 * Z i * (V i)^20) + 1

/- A finite atanh expansion with an explicit two-sided tail bound. -/
private def poly (t : ℝ) := ∑ j ∈ range 10, t^(2*j+1) / (2*(j:ℝ)+1)

private lemma log_poly {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.3) :
    log ((1+t)/(1-t)) ≤ 2 * poly t + 24/10^12 := by
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le (x := t)
    (by rw [abs_of_nonneg ht]; linarith only [hu]) 10)).2
  rw [abs_of_nonneg ht] at h
  have h2 := pow_le_pow_left₀ ht hu 2
  have he : t^(2*10+1) / (1-t^2) ≤ 12/10^12 := by
    apply (div_le_iff₀ (by linarith only [h2] : 0 < 1-t^2)).mpr
    linarith only [h2,pow_le_pow_left₀ ht hu (2*10+1)]
  unfold poly
  linarith only [h,he]

private lemma expand {r v u p : ℝ} (hv : 0 < v) (hu : 0 < u)
    (h : 4*229800*10^16 * (
      14549535*r^1*v^18 +
      4849845*r^3*v^16 +
      2909907*r^5*v^14 +
      2078505*r^7*v^12 +
      1616615*r^9*v^10 +
      1322685*r^11*v^8 +
      1119195*r^13*v^6 +
      969969*r^15*v^4 +
      855855*r^17*v^2 +
      765765*r^19*v^0) ≤ 14549535 * u * v^20 * p) :
    2 * poly (r/v) / (u/229800 * (v/229800)) / 114900 ≤ p/10^16 := by
  norm_num [poly,sum_range_succ]
  field_simp
  linarith only [h]

private lemma rounded (hi : i < 27100) :
    2 * poly ((R i:ℝ)/V i) / ((Z i:ℝ)/229800 * ((V i:ℝ)/229800)) / 114900 ≤
      (price i:ℝ)/10^16 := by
  have hu : 0 < Z i := by unfold Z; omega
  have hv : 0 < V i := by unfold V Z; omega
  have hd : 0 < 14549535 * Z i * (V i)^20 := by positivity
  have hq : numerator (R i) (V i) ≤ 14549535 * Z i * (V i)^20 * price i :=
    (Nat.lt_mul_div_succ _ hd).le
  have h := (Nat.cast_le (α:=ℝ)).mpr hq
  unfold numerator at h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at h
  exact expand (Nat.cast_pos.mpr hv) (Nat.cast_pos.mpr hu) h

private lemma center_eq (i : ℕ) : center i = (node i+node (i+1))/2 := by
  unfold center Z node X
  push_cast
  ring

private lemma value (hi : i < 27100) :
    G (center i) / 114900 + 8/10^13 ≤ ((price i:ℝ) + 8100)/10^16 := by
  obtain ⟨ha,hab,hb⟩ := node_bounds hi
  have hx : 0.087 ≤ center i := by rw [center_eq]; linarith only [ha,hab]
  have hy : center i ≤ 371/1149 := by rw [center_eq]; linarith only [hb,hab]
  have hv : Z i ≤ 229800 := by unfold Z; omega
  have hr : Z i ≤ 81400 := by unfold Z; omega
  have hV : (V i:ℝ) = 229800*(1-center i) := by
    unfold V center
    rw [Nat.cast_sub hv,Nat.cast_ofNat]
    ring
  have hR : (R i:ℝ) = 229800*(407/1149-center i) := by
    unfold R center
    rw [Nat.cast_sub hr,Nat.cast_ofNat]
    ring
  let t := (R i:ℝ)/V i
  have hv0 : 0 < (V i:ℝ) := by linarith only [hy,hV]
  have h0 : 0 ≤ t := by unfold t; positivity
  have h3 : t ≤ 0.3 := (div_le_iff₀ hv0).mpr (by linarith only [hx,hR,hV])
  have he : (1+t)/(1-t) = (778/1149-center i)/(371/1149) := by
    apply (div_eq_div_iff (by linarith only [h3] : 1-t ≠ 0) (by norm_num)).mpr
    have ht : t * (V i:ℝ) = (R i:ℝ) := div_mul_cancel₀ _ hv0.ne'
    rw [hV,hR] at ht
    linarith only [ht]
  have hl := log_poly h0 h3
  rw [he] at hl
  have hd := D_low hx hy
  have hs : G (center i) ≤ 2 * poly t / D (center i) + 4/10^10 := by
    have hdp : 0 < D (center i) := by linarith only [hd]
    unfold G L
    rw [div_le_iff₀ hdp,add_mul,div_mul_cancel₀ _ hdp.ne']
    linarith only [hl,hd]
  have h := rounded hi
  rw [show (Z i:ℝ)/229800 * ((V i:ℝ)/229800) = D (center i) by
    rw [hV]; unfold D center; ring] at h
  unfold t at hs
  linarith only [h,hs]

#print axioms value

set_option maxHeartbeats 130000000 in
private theorem price_sum : A88N15.accumulate price 27100 = 6598996507407293 := by
  decide +kernel

#print axioms price_sum

private lemma cell_bound (hn : threshold ≤ N) (hi : i < 27100) :
    ∑ r ∈ strip N (node i) (node (i+1)), row N r ≤
      scale N * (((price i:ℝ) + 8100)/10^16) := by
  obtain ⟨ha,_,hb⟩ := node_bounds hi
  have step : node (i+1)-node i = 1/114900 := by unfold node X; push_cast; ring
  exact (strip_bound hn ha hb step (center_eq i)).trans
    (mul_le_mul_of_nonneg_left (value hi) (scale_nn N))

/-- Unconditional switched wing volume, with no parity hypothesis. -/
theorem region_count (hn : threshold ≤ N) :
    ((A88N05.region (S N) (A88N05.abovePrimes N (371/1149)) N).card : ℝ) ≤
      0.6598996726923891996726917293 * (N:ℝ) / Real.log N := by
  refine ((reduction N).trans (grid_cover N)).trans ?_
  have h := sum_le_sum (s := range 27100) fun i hi => cell_bound hn (mem_range.mp hi)
  rw [← mul_sum,← sum_div,sum_add_distrib,Article169.A88N15.sum_acc,price_sum,
    sum_const,card_range,nsmul_eq_mul] at h
  refine h.trans_eq ?_
  unfold scale
  norm_num
  ring

#print axioms region_count
end Article169.E90N01
