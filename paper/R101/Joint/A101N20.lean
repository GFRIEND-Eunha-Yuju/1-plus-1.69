import A100N20
/-! R101. Order the two anchor primes and put them in disjoint intervals.
A nested cutoff on the larger anchor keeps the payments disjoint. The
three-prime lower sieve and fourth-prime cost vary with the product bound.
Analytic estimates and the side-prime tally extend A100N20. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
open scoped Classical
namespace Article169.A101N20
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.first Article169.BQ14.side_sub Article169.BQ14.support
  Article169.BQ14.row_hits from Route60.Q14
open private Article169.Next75A19.mass Article169.Next75A19.strip_mass Article169.Next75A19.sub
  Article169.Next75A19.dis from Next75A19
open private Article169.BD11.inside from Route55.D11
open private Article169.BG17.fits Article169.BG17.early_facts from Route57.G17
open private Article169.R66A01.constant_lower from R66A01
attribute [local irreducible] Mertens52.eps
variable {N p r : ℕ} {t : Finset ℕ} {S : Finset ℕ}
local notation "anchors" => J12a.band
private def scale (N : ℕ) := T09.X N * Q11.density (small N ordinary)
local notation "rows" => Article169.BQ14.rows
local notation "pack" => Article169.BQ14.pack

open private Article169.Next75A19.strip from Next75A19
local notation "strip" => Article169.Next75A19.strip

local notation "mu" => Article169.Next75A19.mass

structure Panel where
  x : ℝ
  a : ℝ
  b : ℝ
  lo : ℝ
  hi : ℝ
  xl : ordinary ≤ x
  xa : x ≤ a
  ab' : a ≤ b
  xu : b ≤ 0.105
  al : 0.105 ≤ lo
  ab : lo ≤ hi
  bu : hi ≤ Range52.edge (1+1)
  be : hi ≤ 1
  cap : hi + b + x ≤ 0.2897
  xp : 0 ≤ mu ordinary x
  mp : 0 ≤ mu a b
  yp : 0 ≤ mu lo hi

variable (d : Panel)
def slack := 0.2897 - (d.hi + d.b + d.x)
private theorem dn : 0 ≤ slack d := sub_nonneg.mpr d.cap
private theorem du : slack d ≤ 0.0107 := by
  unfold slack
  linarith only [d.al,d.ab,d.xl,d.xa,d.ab',show (0.087:ℝ) ≤ ordinary by norm_num [ordinary]]

def left (N : ℕ) := strip N ordinary d.x
def right (N : ℕ) := strip N d.a d.b
def low (N : ℕ) := strip N ordinary d.b
def side (N : ℕ) := strip N d.lo d.hi
private theorem stripSub {a b : ℝ} {i : ℕ} (hn : threshold ≤ N) (hi : i < 16)
    (ha : Range52.edge i = a) (hb : b ≤ Range52.edge (i+1)) :
    strip N a b ⊆ anchors N i := by
  rw [BD11.band_eq hn hi,ha]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N b ≤ Cut.z N (Range52.edge (i+1)) :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hb)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  obtain ⟨hu,hp'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp'⟩,g⟩,hd⟩


theorem low_sub (hn : threshold ≤ N) : low d N ⊆ anchors N 0 :=
  stripSub hn (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])
    (d.xu.trans (by norm_num [Range52.edge,Tables.edges,List.getD]))
theorem side_sub (hn : threshold ≤ N) : side d N ⊆ anchors N 1 := by
  refine Subset.trans ?_ (stripSub (a:=0.105) hn (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) d.bu)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N 0.105 ≤ Cut.z N d.lo :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN d.al)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,fun h' ↦ g ?_⟩,hd⟩
  obtain ⟨hu,hp'⟩ := mem_filter.mp h'
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp'⟩

private theorem inc {a b : ℝ} (hn : threshold ≤ N) (h : a ≤ b) :
    primes (Cut.z N a) ⊆ primes (Cut.z N b) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N a ≤ Cut.z N b := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  intro r hr
  obtain ⟨hu,hp⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp⟩

private theorem left_sub (hn : threshold ≤ N) : left d N ⊆ low d N := by
  intro r hr
  obtain ⟨h,h'⟩ := mem_filter.mp hr
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨inc hn (d.xa.trans d.ab') ha,hb⟩,h'⟩

private theorem right_sub (hn : threshold ≤ N) : right d N ⊆ low d N := by
  intro r hr
  obtain ⟨h,h'⟩ := mem_filter.mp hr
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun hh ↦ hb (inc hn (d.xl.trans d.xa) hh)⟩,h'⟩

private theorem apart (hn : threshold ≤ N) {r s : ℕ} (hr : r ∈ left d N)
    (hs : s ∈ right d N) : r ≠ s := by
  rintro rfl
  exact (mem_sdiff.mp (mem_filter.mp hs).1).2
    (inc hn d.xa (mem_sdiff.mp (mem_filter.mp hr).1).1)

private def duo (z : ℕ × ℕ) : Finset ℕ := {z.1,z.2}
def pairs (N : ℕ) := (left d N ×ˢ right d N).image duo
private theorem inj (hn : threshold ≤ N) : Set.InjOn duo ↑(left d N ×ˢ right d N) := by
  rintro ⟨r,s⟩ h ⟨u,v⟩ g e
  obtain ⟨hr,hs⟩ := mem_product.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp g
  change ({r,s} : Finset ℕ) = {u,v} at e
  have h₁ : r ∈ ({u,v} : Finset ℕ) := e ▸ mem_insert_self _ _
  have h₂ : s ∈ ({u,v} : Finset ℕ) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  exact Prod.ext (h₁.resolve_right (apart d hn hr hv)) (h₂.resolve_left (apart d hn hu hs).symm)
private theorem pair_sub (hn : threshold ≤ N) : pairs d N ⊆ (low d N).powersetCard 2 := by
  intro u hu
  obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hu
  obtain ⟨hr,hs⟩ := mem_product.mp h
  apply mem_powersetCard.mpr
  change ({r,s} : Finset ℕ) ⊆ low d N ∧ _
  exact ⟨insert_subset (left_sub d hn hr) (singleton_subset_iff.mpr (right_sub d hn hs)),
    by simp [duo,apart d hn hr hs]⟩

def triples (N : ℕ) := (side d N ×ˢ pairs d N).image pack
private theorem rows_sub (hn : threshold ≤ N) :
    side d N ×ˢ pairs d N ⊆ rows (side d N) (low d N) :=
  product_subset_product (Subset.refl _) (pair_sub d hn)
def mass3 (N : ℕ) := ∑ t ∈ triples d N, 1 / ((modulus t).totient:ℝ)
def actual (N : ℕ) (t : Finset ℕ) := V04.restricted N ordinary (fun _ ↦ 1) (modulus t)
def raw (N : ℕ) := ∑ t ∈ triples d N, actual N t


private theorem side_early (hn : threshold ≤ N) : side d N ⊆ early N :=
  (side_sub d hn).trans ((Article169.Next75A19.sub N).trans (Article169.BQ14.side_sub N))
private theorem low_early (hn : threshold ≤ N) : low d N ⊆ early N :=
  (low_sub d hn).trans (Article169.BQ14.first N)
private theorem dis (hn : threshold ≤ N) : Disjoint (side d N) (low d N) :=
  (Article169.Next75A19.dis N).symm.mono (side_sub d hn) (low_sub d hn)
private theorem support (hn : threshold ≤ N) : triples d N ⊆ (early N).powersetCard 3 :=
  (image_mono pack (rows_sub d hn)).trans
    (Article169.BQ14.support (side_early d hn) (low_early d hn) (dis d hn))
private theorem prime0 (hq : r ∈ anchors N 0) : r.Prime :=
  BD05.early_prime N r (Article169.BQ14.first N hq)



def volume := mu d.lo d.hi * (mu ordinary d.x * mu d.a d.b)
private theorem cross_mass (hn : threshold ≤ N) :
    mu ordinary d.x * mu d.a d.b ≤ ∑ u ∈ pairs d N, 1 / ((modulus u).totient : ℝ) := by
  have hx := Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) d.xl
    (d.xa.trans (d.ab'.trans (d.xu.trans (by norm_num))))
  have hm := Article169.Next75A19.strip_mass hn
    (le_trans (by norm_num [ordinary]) (d.xl.trans d.xa)) d.ab' (d.xu.trans (by norm_num))
  refine (mul_le_mul hx hm d.mp (d.xp.trans hx)).trans_eq ?_
  change Z10.mass (left d N) * Z10.mass (right d N) = _
  rw [pairs,sum_image (inj d hn),sum_product,Z10.mass,Z10.mass,sum_mul]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pr := prime0 (low_sub d hn (left_sub d hn hr))
  have pu := prime0 (low_sub d hn (right_sub d hn hu))
  have ne := apart d hn hr hu
  have eq : modulus (duo (r,u)) = r * u := by simp [duo,modulus,ne]
  rw [eq,Nat.totient_mul ((Nat.coprime_primes pr pu).mpr ne),Nat.totient_prime pr,
    Nat.totient_prime pu,Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_sub pu.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

theorem mass_lower (hn : threshold ≤ N) : volume d ≤ mass3 d N := by
  have hd := dis d hn
  have hy : mu d.lo d.hi ≤ Z10.mass (side d N) :=
    Article169.Next75A19.strip_mass hn (le_trans (by norm_num) d.al) d.ab d.be

  refine (mul_le_mul hy (cross_mass d hn) (mul_nonneg d.xp d.mp) (d.yp.trans hy)).trans_eq ?_
  rw [mass3,triples,sum_image ((Article169.BQ14.unique hd).mono
    (fun _ h ↦ rows_sub d hn h)),sum_product,Z10.mass,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := BD05.early_prime N q (side_early d hn hq)
  have su := (mem_powersetCard.mp (pair_sub d hn hu)).1
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (su h)
  have co : Nat.Coprime q (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pq (BD05.early_prime N a
      (low_early d hn (su ha)))).mpr
        (fun h ↦ nq (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert q u)).totient : ℝ)
  rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
    Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

private theorem prod_le (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    (modulus t:ℝ) ≤ (N:ℝ)^(0.2897-slack d:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (pair_sub d hn hu)
  have hd := dis d hn
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (hs h)
  have ql : (q:ℝ) < (N:ℝ)^d.hi := Nat.lt_ceil.mp
    (Article169.BD11.inside (mem_filter.mp hq).1).2.2
  change (modulus (insert q u):ℝ) ≤ _

  obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.mp hu
  obtain ⟨hr,hv⟩ := mem_product.mp hrs
  have h₁ : (r:ℝ) < (N:ℝ)^d.x := Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp hr).1).2.2
  have h₂ : (s:ℝ) < (N:ℝ)^d.b := Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp hv).1).2.2
  have eq : modulus (duo (r,s)) = r*s := by simp [duo,modulus,apart d hn hr hv]
  rw [show modulus (insert q (duo (r,s))) = q * modulus (duo (r,s)) from prod_insert nq,
    eq,Nat.cast_mul,Nat.cast_mul,show 0.2897-slack d = d.hi + (d.x+d.b) by unfold slack; ring,
    rpow_add (zero_lt_one.trans hN),rpow_add (zero_lt_one.trans hN)]
  exact mul_le_mul ql.le (mul_le_mul h₁.le h₂.le (by positivity) (by positivity)) (by positivity) (by positivity)

private theorem at_least (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    (N:ℝ)^(0.279:ℝ) ≤ (modulus t:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (pair_sub d hn hu)
  have nq : q ∉ u := fun h ↦ disjoint_left.mp (dis d hn) hq (hs h)
  have hq' : (N:ℝ)^(0.105:ℝ) ≤ (q:ℝ) := (rpow_le_rpow_of_exponent_le hN.le d.al).trans (Nat.le_of_ceil_le (Article169.BD11.inside (mem_filter.mp hq).1).2.1)
  change _ ≤ (modulus (insert q u):ℝ)
  rw [modulus,prod_insert nq,Nat.cast_mul,show (0.279:ℝ) = 0.105 + 0.087 * u.card by rw [hc]; norm_num,
    rpow_add (zero_lt_one.trans hN),Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
  refine mul_le_mul hq' ?_ (by positivity) (by positivity)
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ h ↦ ?_
  exact (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary] : (0.087:ℝ) ≤ ordinary)).trans
    (Nat.le_of_ceil_le (Article169.BD11.inside (mem_filter.mp (hs h)).1).2.1)

private theorem s_upper (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary) ≤ 2.539 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hm := lt_of_lt_of_le (by positivity) (at_least d hn ht)
  have htop : Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.220899:ℝ) := by
    refine max_le (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])) ?_
    rw [BE07.radius,div_le_iff₀ hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (at_least d hn ht) (by positivity))
    rw [← rpow_add h0]
    norm_num
  have h := log_le_log (lt_of_lt_of_le (by unfold Core53.z; positivity) (le_max_left _ _)) htop
  rw [log_rpow h0] at h
  rw [Core53.z,log_rpow h0,div_le_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
  refine h.trans ?_
  unfold ordinary
  linarith only [log_pos hN]

private theorem lower_factor (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    0.5121 + 8.59 * slack d ≤ Kernel53.factor false N ordinary (BE07.radius N t) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
  have hu : s ≤ 2.539 := s_upper d hn ht
  have hm : (0:ℝ) < modulus t := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
      (BD05.early_prime N p ((mem_powersetCard.mp (support d hn ht)).1 h)).pos)
  have hr : (N:ℝ)^(0.210199+slack d:ℝ) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left (prod_le d hn ht) (by positivity)).trans ?_
    rw [← rpow_add h0]

    apply le_of_eq
    congr 1
    ring
  have hl' : 2.41518 + 11.49 * slack d ≤ s := by
    have h := log_le_log (by positivity) hr
    rw [log_rpow h0] at h
    unfold s Core53.z
    rw [log_rpow h0,le_div_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
    unfold ordinary at h ⊢
    linarith only [h,log_pos hN]

  have hl : 2.41518 ≤ s := by linarith only [hl',dn d]
  have ht2 : 2 ≤ s := by linarith only [hl]
  have hk : (0.512101 + 8.59 * slack d) * s ≤ cBuchstab * log (s-1) := by
    have hh : 0.347256 ≤ log (s-1) := by
      have h := Real.sum_range_le_log_div (x:=0.41518/2.41518) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      exact le_trans (by linarith only [h] : 0.347256 ≤ log (1.41518:ℝ))
        (log_le_log (by norm_num) (by linarith only [hl]))

    let y := (s-2.41518)/(s+0.41518)
    have hp : 0 < s+0.41518 := by linarith only [hl]
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hp.le
    have hy1 : y < 1 := by unfold y; rw [div_lt_iff₀ hp]; linarith
    have hd := Real.sum_range_le_log_div hy hy1 1
    rw [show (1+y)/(1-y) = (s-1)/1.41518 by
      rw [div_eq_div_iff (by linarith : 1-y ≠ 0) (by norm_num : (1.41518:ℝ) ≠ 0)]
      unfold y
      field_simp
      ring, log_div (by linarith only [hl]) (by norm_num)] at hd
    norm_num [sum_range_succ] at hd
    have hstep : 0.677*(s-2.41518) ≤ 2*y := by
      unfold y
      rw [← mul_div_assoc,le_div_iff₀ hp]
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    have hconst : 0.347256 ≤ log (1.41518:ℝ) := by
      have h := Real.sum_range_le_log_div (x:=0.41518/2.41518) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      linarith only [h]
    linarith only [hl',dn d,mul_le_mul_of_nonneg_left hu (dn d),hd,hstep,hconst,mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower (by linarith only [hh] : 0 ≤ log (s-1))]
  have hs : 0 < s := by linarith only [hl]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  rw [buchstabf_eq_on_2_4 _ ht2 (by linarith only [hu])]
  linarith only [(le_div_iff₀ hs).mpr hk,Positive54.eps_small]

theorem raw_lower (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    (0.5121 + 8.59 * slack d) * scale N * mass3 d N - 1.00000000000001 * A85N12.fee a 3 ≤ raw d N := by
  have herr := A85N12.localized a (s:=triples d N) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht ↦ by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (support d hn ht); exact ⟨l,hl⟩)
    (fun _ ht ↦ (mem_powersetCard.mp (support d hn ht)).2)
    (fun _ ht ↦ BG17.support hn (support d hn ht)) false

  have hl : (0.5121 + 8.59 * slack d) * scale N * mass3 d N ≤
      ∑ t ∈ triples d N, Dual69.lowerPrice N t := by
    rw [mass3,mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    unfold Dual69.lowerPrice Ideal53.price scale
    convert mul_le_mul_of_nonneg_left (lower_factor d hn ht) hc using 1 <;> ring
  refine (sub_le_sub hl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold Dual69.lowerPrice
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _


open private Article169.Mix97.eligible from Mix97
private theorem level4 (hn : threshold ≤ N) (ht : t ∈ triples d N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) {u₀ K : ℝ} (hx : u₀ ≤ 0.105)
    (hp : (r:ℝ) ≤ (N:ℝ)^u₀) (hk : 2.49 ≤ K)
    (hk' : 3.5621452 ≤ (K-0.000001) * ((0.210199-u₀)*11.49)) (hu₀ : 0.087 ≤ u₀) :
    (modulus (insert r t):ℝ) * Kernel53.level N ordinary (BE07.radius N (insert r t)) ≤
        (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N (insert r t)) ≤ K - 18.5 * slack d := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  let u := insert r t
  have hm : (0:ℝ) < modulus u := by
    exact_mod_cast (show 0 < modulus u from prod_pos fun p h ↦
      (BD05.early_prime N p ((insert_subset (Article169.BQ14.first N hr)
        (mem_powersetCard.mp (support d hn ht)).1) h)).pos)
  have hprod : (modulus u:ℝ) ≤ (N:ℝ)^(u₀ + (0.2897-slack d):ℝ) := by
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    refine (mul_le_mul hp (prod_le d hn ht) (by positivity) (by positivity)).trans ?_
    rw [← rpow_add h0]
  have hradius : (N:ℝ)^(0.210199+slack d-u₀:ℝ) ≤ BE07.radius N u := by
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    rw [← rpow_add h0]
    apply le_of_eq
    congr 1
    ring
  have eq : Kernel53.level N ordinary (BE07.radius N u) = BE07.radius N u :=
    max_eq_right ((rpow_le_rpow_of_exponent_le hN.le
      (by unfold ordinary; linarith only [hx,dn d] : ordinary ≤ 0.210199+slack d-u₀)).trans hradius)
  constructor
  · rw [eq,BE07.radius,mul_div_cancel₀ _ hm.ne']
  have hsmall : BE07.radius N u ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    have ht0 : (0:ℝ) < modulus t := by
      exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
        (BD05.early_prime N p ((mem_powersetCard.mp (support d hn ht)).1 h)).pos)
    refine div_le_div_of_nonneg_left (by positivity) ht0 ?_
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    exact le_mul_of_one_le_left ht0.le (by exact_mod_cast (prime0 hr).one_le)
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z,log_rpow h0]
    exact mul_pos (by norm_num [ordinary]) hlog
  let s := log (Kernel53.level N ordinary (BE07.radius N u)) / log (Core53.z N ordinary)
  have hl : (0.210199+slack d-u₀)*11.49 ≤ s := by
    have h := log_le_log (by positivity) hradius
    rw [log_rpow h0] at h
    unfold s
    rw [eq,le_div_iff₀ hz,Core53.z,log_rpow h0]
    unfold ordinary
    linarith only [h,hlog]
  have hs : 0 < s := by linarith only [hl,hx,dn d]
  have hu : s ≤ 3 := by
    have hv := s_upper d hn ht
    unfold s
    rw [eq]
    exact (div_le_div_of_nonneg_right (log_le_log (lt_of_lt_of_le (by positivity) hradius)
      hsmall) hz.le).trans (hv.trans (by norm_num))
  simp only [Kernel53.factor,ite_true]
  rw [buchstabF_on_zero_three _ hs hu]


  have hk0 : 0 ≤ K - 18.5 * slack d - 0.000001 := by linarith only [hk,du d]
  have hk1 : 3.5621452 ≤ (K - 18.5 * slack d - 0.000001) * ((0.210199+slack d-u₀)*11.49) := by
    have hf : 0 ≤ K - 0.000001 - 18.5 * (0.210199 + slack d - u₀) := by
      linarith only [hk,du d,hu₀]
    linarith only [hk',mul_nonneg hf (dn d)]
  have hh : cBuchstab / s ≤ K - 18.5 * slack d - 0.000001 :=
    (div_le_iff₀ hs).mpr (BP15.constant_upper.trans (hk1.trans
      (mul_le_mul_of_nonneg_left hl hk0)))
  linarith only [hh,Positive54.eps_small]

private theorem all4 (hn : threshold ≤ N) (ht : t ∈ triples d N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) :
    (modulus (insert r t):ℝ) * Kernel53.level N ordinary (BE07.radius N (insert r t)) ≤
        (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (prime0 hr).pos
  have hp : (r:ℝ) ≤ (N:ℝ)^(0.105:ℝ) := by
    rw [← log_le_log_iff hr0 (by positivity),log_rpow h0]
    exact (div_le_iff₀ hlog).mp (BM19.band_size hr).2.le
  exact (level4 d hn ht hr ho le_rfl hp (K:=3) (by norm_num) (by norm_num) (by norm_num)).1
private def links (N : ℕ) (S : Finset ℕ) :=
  (triples d N ×ˢ S).filter (fun x ↦ x.2 ∉ x.1)
private def extend (x : Finset ℕ × ℕ) := insert x.2 x.1
def extra (N : ℕ) (S : Finset ℕ) := ∑ x ∈ links d N S, actual N (extend x)

private theorem link_sub (hn : threshold ≤ N) (hS : S ⊆ anchors N 0)
    (u : Finset ℕ) (hu : u ∈ (links d N S).image extend) :
    u ⊆ early N ∧ u.card = 4 ∧ (modulus u:ℝ)*Kernel53.level N ordinary (BE07.radius N u) ≤
        (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨⟨t,r⟩,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨h,o⟩ := mem_filter.mp hx
  obtain ⟨ht,hr⟩ := mem_product.mp h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (support d hn ht)
  have ho : r ∉ t := o
  refine ⟨insert_subset (Article169.BQ14.first N (hS hr)) hs,?_,all4 d hn ht (hS hr) ho⟩
  rw [extend,card_insert_of_notMem ho,hc]

private theorem mult (S : Finset ℕ) (u : Finset ℕ) :
    ((links d N S).filter fun x ↦ extend x = u).card ≤ u.card := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨t,r⟩ hx
    have e : insert r t = u := (mem_filter.mp hx).2
    rw [←e]
    exact mem_insert_self _ _
  rintro ⟨t,r⟩ hx ⟨v,s⟩ hy e
  change r = s at e
  subst s
  have he : insert r t = insert r v := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have ht : r ∉ t := (mem_filter.mp (mem_filter.mp hx).1).2
  have hv : r ∉ v := (mem_filter.mp (mem_filter.mp hy).1).2
  have eq := congrArg (fun w : Finset ℕ => w.erase r) he
  simp only [erase_insert ht,erase_insert hv] at eq
  exact Prod.ext eq rfl

private theorem charge (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N)
    (hS : S ⊆ anchors N 0) :
    extra d N S ≤ (∑ x ∈ links d N S, BG17.main N (extend x)) +
      4.00000000000004 * A85N12.fee a 4 := by
  let F := (links d N S).image extend
  let e := fun t => |Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) -
    Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)|
  have h := A85N12.localized a (s:=F) (k:=4) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun u hu ↦ Article169.Mix97.eligible hn (link_sub d hn hS u hu).1)
    (fun u hu ↦ (link_sub d hn hS u hu).2.1)
    (fun u hu ↦ (link_sub d hn hS u hu).2.2) true
  have hf : (∑ x ∈ links d N S, e (extend x)) ≤ 4 * (∑ u ∈ F, e u) := by
    rw [← sum_fiberwise_of_maps_to (g:=extend) (t:=F) (fun x hx => mem_image_of_mem _ hx),mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [sum_congr rfl (fun _ hx => congrArg e (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast (mult (N:=N) d S u).trans_eq (link_sub d hn hS u hu).2.1
  rw [← sub_le_iff_le_add',extra,←sum_sub_distrib]
  apply le_trans (b:=∑ x ∈ links d N S, e (extend x))
  · refine sum_le_sum fun x _ => ?_
    have h₁ := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (extend x)) (BE07.radius N (extend x))).2
    exact (sub_le_sub h₁ le_rfl).trans (le_abs_self _)
  change (∑ u ∈ F, e u) ≤ _ at h
  linarith only [hf,h]

private theorem scale_pos (hn : threshold ≤ N) (he : Even N) : 0 ≤ scale N :=
  (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (BG08.base_lower hn he)


private def main (N : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ links d N S, BG17.main N (extend x)

private def seg (N : ℕ) (u : ℝ) := strip N ordinary u
private theorem subseg (hn : threshold ≤ N) {u v : ℝ} (h : u ≤ v) : seg N u ⊆ seg N v := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N u ≤ Cut.z N v := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  obtain ⟨hu,hp'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp'⟩,g⟩,hd⟩

private theorem seg0 (hn : threshold ≤ N) : seg N 0.105 = anchors N 0 := by
  rw [BD11.band_eq hn (by decide)]
  rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD], show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary]]
  rfl

private theorem limit {u K : ℝ} (hn : threshold ≤ N) (he : Even N)
    (hu : u ≤ 0.105) (hsub : S ⊆ seg N u)
    (hk : 2.49 ≤ K) (hk' : 3.5621452 ≤ (K-0.000001) * ((0.210199-u)*11.49)) (hu0 : 0.087 ≤ u) :
    main d N S ≤ (K - 18.5 * slack d) * scale N * mass3 d N * Z10.mass S := by
  have hS := hsub.trans ((subseg hn hu).trans (seg0 hn).subset)
  have hk0 : 0 ≤ K - 18.5 * slack d := by linarith only [hk,du d]
  unfold main
  rw [mass3,Z10.mass,links,sum_filter,sum_product,mul_sum (a:=(K - 18.5 * slack d) * scale N),sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hpr := prime0 (hS hr)
  have h0 : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
  have hx := scale_pos hn he
  by_cases ho : r ∈ t
  · rw [ite_eq_right (not_not.mpr ho)]
    positivity
  rw [ite_eq_left ho]
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes hpr (BD05.early_prime N q
      ((mem_powersetCard.mp (support d hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have hp : (r:ℝ) ≤ (N:ℝ)^u := (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hsub hr)).1).2.2).le
  have h := mul_le_mul_of_nonneg_left (level4 d hn ht (hS hr) ho hu hp hk hk' hu0).2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,scale]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private def priced (N : ℕ) (u K D : ℝ) : Prop :=
  main d N (seg N u) ≤ (K - 18.5 * slack d) * scale N * mass3 d N * Z10.mass (seg N u) - D * scale N * mass3 d N

private theorem advance {u v K L D E : ℝ} (hn : threshold ≤ N) (he : Even N)
    (h : priced d N u K D) (hu : ordinary ≤ u) (huv : u ≤ v) (hv : v ≤ 0.105)
    (hkl : K ≤ L) (hl : 2.49 ≤ L)
    (hl' : 3.5621452 ≤ (L-0.000001) * ((0.210199-v)*11.49))
    (hd : E ≤ D + (L-K) * Article169.Next75A19.mass ordinary u) : priced d N v L E := by
  have sub := subseg hn huv
  have ss : links d N (seg N u) ⊆ links d N (seg N v) :=
    filter_subset_filter _ (product_subset_product (Subset.refl _) sub)
  have eq : links d N (seg N v \ seg N u) = links d N (seg N v) \ links d N (seg N u) := by
    ext x
    simp only [links,mem_filter,mem_sdiff,mem_product]
    tauto
  have hdiff := limit d hn he hv (show seg N v \ seg N u ⊆ seg N v from sdiff_subset) hl hl' (by unfold ordinary at hu; linarith only [hu,huv])
  have hm : Article169.Next75A19.mass ordinary u ≤ Z10.mass (seg N u) :=
    Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) hu (by linarith only [huv,hv])
  have hx : 0 ≤ scale N * mass3 d N := mul_nonneg (scale_pos hn he)
    (show 0 ≤ mass3 d N from sum_nonneg fun _ _ ↦ by positivity)
  have hy := mul_le_mul_of_nonneg_right (hd.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hkl)))) hx
  unfold priced at h ⊢
  unfold main Z10.mass at hdiff
  rw [eq,sum_sdiff_eq_sub ss,sum_sdiff_eq_sub sub] at hdiff
  unfold main Z10.mass at h ⊢
  unfold Z10.mass at hy
  linarith only [hy,hdiff,h]

theorem price (hn : threshold ≤ N) (he : Even N) :
    main d N (anchors N 0) ≤ (0.51057 - 3.47 * slack d) * scale N * mass3 d N := by
  have h1 : priced d N 0.0875 2.5266829 0.000000000 := by
    unfold priced
    rw [show (0.000000000:ℝ) = 0 by norm_num,zero_mul,zero_mul,sub_zero]
    exact limit d hn he (by norm_num) (Subset.refl _) (by norm_num) (by norm_num) (by norm_num)
  have h2 : priced d N 0.088 2.5370213 0.000055419 := by
    apply advance d hn he h1 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h3 : priced d N 0.0885 2.5474447 0.000170686 := by
    apply advance d hn he h2 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h4 : priced d N 0.089 2.5579540 0.000346443 := by
    apply advance d hn he h3 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h5 : priced d N 0.0895 2.5685504 0.000583349 := by
    apply advance d hn he h4 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h6 : priced d N 0.09 2.5792350 0.000882075 := by
    apply advance d hn he h5 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h7 : priced d N 0.0905 2.5900088 0.001243302 := by
    apply advance d hn he h6 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h8 : priced d N 0.091 2.6008730 0.001667730 := by
    apply advance d hn he h7 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h9 : priced d N 0.0915 2.6118288 0.002156073 := by
    apply advance d hn he h8 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h10 : priced d N 0.092 2.6228772 0.002709049 := by
    apply advance d hn he h9 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h11 : priced d N 0.0925 2.6340195 0.003327403 := by
    apply advance d hn he h10 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h12 : priced d N 0.093 2.6452569 0.004011891 := by
    apply advance d hn he h11 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h13 : priced d N 0.0935 2.6565906 0.004763281 := by
    apply advance d hn he h12 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h14 : priced d N 0.094 2.6680218 0.005582355 := by
    apply advance d hn he h13 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h15 : priced d N 0.0945 2.6795518 0.006469917 := by
    apply advance d hn he h14 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h16 : priced d N 0.095 2.6911819 0.007426785 := by
    apply advance d hn he h15 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h17 : priced d N 0.0955 2.7029134 0.008453792 := by
    apply advance d hn he h16 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h18 : priced d N 0.096 2.7147476 0.009551785 := by
    apply advance d hn he h17 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h19 : priced d N 0.0965 2.7266859 0.010721636 := by
    apply advance d hn he h18 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h20 : priced d N 0.097 2.7387297 0.011964232 := by
    apply advance d hn he h19 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h21 : priced d N 0.0975 2.7508803 0.013280466 := by
    apply advance d hn he h20 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h22 : priced d N 0.098 2.7631392 0.014671265 := by
    apply advance d hn he h21 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h23 : priced d N 0.0985 2.7755079 0.016137576 := by
    apply advance d hn he h22 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h24 : priced d N 0.099 2.7879878 0.017680348 := by
    apply advance d hn he h23 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h25 : priced d N 0.0995 2.8005805 0.019300571 := by
    apply advance d hn he h24 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h26 : priced d N 0.1 2.8132874 0.020999227 := by
    apply advance d hn he h25 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h27 : priced d N 0.1005 2.8261101 0.022777339 := by
    apply advance d hn he h26 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h28 : priced d N 0.101 2.8390503 0.024635963 := by
    apply advance d hn he h27 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h29 : priced d N 0.1015 2.8521095 0.026576144 := by
    apply advance d hn he h28 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h30 : priced d N 0.102 2.8652895 0.028598987 := by
    apply advance d hn he h29 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h31 : priced d N 0.1025 2.8785918 0.030705571 := by
    apply advance d hn he h30 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h32 : priced d N 0.103 2.8920181 0.032897022 := by
    apply advance d hn he h31 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h33 : priced d N 0.1035 2.9055704 0.035174534 := by
    apply advance d hn he h32 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h34 : priced d N 0.104 2.9192502 0.037539238 := by
    apply advance d hn he h33 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h35 : priced d N 0.1045 2.9330595 0.039992368 := by
    apply advance d hn he h34 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h36 : priced d N 0.105 2.9470000 0.042535124 := by
    apply advance d hn he h35 <;> norm_num [ordinary,Article169.Next75A19.mass]
  unfold priced at h36
  rw [seg0 hn] at h36
  have hm : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hx : 0 ≤ scale N * mass3 d N := mul_nonneg (scale_pos hn he)
    (show 0 ≤ mass3 d N from sum_nonneg fun _ _ ↦ by positivity)

  have hy := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (show 0 ≤ 2.9470000 - 18.5 * slack d by linarith only [du d]) hx)
  linarith only [h36,hy,hx,mul_nonneg (dn d) hx]

def credit := 12.9023388 * volume d * (0.00153 + 12.06 * slack d) - 0.000000000031
theorem lower (hn : threshold ≤ N) (he : Even N) :
    credit d * H N < raw d N - extra d N (anchors N 0) := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := raw_lower d a hn he
  have h₂ := charge d a hn he (Subset.refl (anchors N 0))
  have h₃ := price d hn he
  unfold main at h₃

  have hs := mul_le_mul_of_nonneg_right (BG08.base_lower hn he)
    (show 0 ≤ mass3 d N from sum_nonneg fun _ _ ↦ by positivity)
  change 12.9023388 * H N * mass3 d N ≤ scale N * mass3 d N at hs
  have hm := mul_le_mul_of_nonneg_left (mass_lower d hn) (P13.hpos (above hn)).le
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h₁ h₂
  unfold credit

  have hx : 0 ≤ 0.00153 + 12.06 * slack d := by linarith only [dn d]
  linarith only [h₁,h₂,h₃,ha,mul_le_mul_of_nonneg_left hs hx,mul_le_mul_of_nonneg_left hm hx,
    hy 1,hy 2,hy 3,hy 4,A85N12.split_net a,P13.hpos (above hn)]
open Mix97 (pay paid)
private def smallCount (N p : ℕ) := ((low d N).filter fun r ↦ r ∣ N-p).card
private def sideCount (N p : ℕ) := ((side d N).filter fun r ↦ r ∣ N-p).card
open Anchor57 (start)
open A92N06.Extra (more)
open BQ16 (countAt)
private def localCount (N p : ℕ) :=
  ((triples d N).filter fun t ↦ modulus t ∣ N-p).card



private theorem local_le (hn : threshold ≤ N) (p : ℕ) :
    localCount d N p ≤ sideCount d N p * (smallCount d N p).choose 2 := by
  have hd := dis d hn
  refine (card_le_card (filter_subset_filter (fun t ↦ modulus t ∣ N-p)
    (image_mono pack (rows_sub d hn)))).trans_eq ?_
  rw [filter_image,card_image_of_injOn
    ((Article169.BQ14.unique hd).mono (by exact_mod_cast (filter_subset _ _)))]
  rw [Article169.BQ14.row_hits (side_early d hn) (low_early d hn)
    hd,card_product,card_powersetCard]
  rfl

private theorem tagged (hn : threshold ≤ N) (p : ℕ)
    (ha : (start N p).card = 2) (h : localCount d N p ≠ 0) :
    start N p ⊆ low d N ∧ ¬ start N p ⊆ strip N ordinary d.a := by
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨ht,hdiv⟩ := mem_filter.mp ht
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (pair_sub d hn hu)
  have heq : u = start N p := by
    apply eq_of_subset_of_card_le _ (ha.trans hc.symm).le
    intro r hr
    refine mem_filter.mpr ⟨low_sub d hn (hs hr),dvd_trans ?_ hdiv⟩
    exact Finset.dvd_prod_of_mem (fun i : ℕ ↦ i) (mem_insert_of_mem hr : r ∈ insert q u)
  rw [← heq]
  refine ⟨hs,?_⟩
  intro hv
  obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.mp hu
  have hr := (mem_product.mp hrs).2
  have hh : s ∈ strip N ordinary d.a := hv (by simp [duo])
  exact (mem_sdiff.mp (mem_filter.mp hr).1).2 (mem_sdiff.mp (mem_filter.mp hh).1).1

private theorem overlap (hn : threshold ≤ N) (p : ℕ) (ht : t ∈ triples d N) :
    (start N p ∩ t).card ≤ 2 := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (pair_sub d hn hu)
  refine (card_le_card ?_).trans_eq hc
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := mem_inter.mp hr
  rcases mem_insert.mp (show r ∈ insert q u from hr₂) with rfl|h
  · exact False.elim (disjoint_left.mp (Article169.Next75A19.dis N)
      (mem_filter.mp hr₁).1 (side_sub d hn hq))
  · exact h

private theorem extra_ge (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, (((start N p).card:ℝ) - 2) * localCount d N p) ≤
      extra d N (anchors N 0) := by
  simp only [extra,actual,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := links d N (anchors N 0))]
  refine sum_le_sum fun p _ ↦ ?_
  rw [links,sum_filter,sum_product,localCount,← sum_boole,mul_sum]
  refine sum_le_sum fun t ht ↦ ?_
  have prt : ∀ a ∈ t, Nat.Prime a :=
    fun a h ↦ BD05.early_prime N a ((mem_powersetCard.mp (support d hn ht)).1 h)
  have eq (r : ℕ) (hr : r ∈ anchors N 0) (ho : r ∉ t) :
      modulus (insert r t) ∣ N-p ↔ r ∣ N-p ∧ modulus t ∣ N-p := by
    have hc : r.Coprime (modulus t) := Nat.coprime_prod_right_iff.mpr fun a h ↦
      (Nat.coprime_primes (prime0 hr) (prt a h)).mpr (fun e ↦ ho (e.symm ▸ h))
    rw [show modulus (insert r t) = r * modulus t from prod_insert ho]
    exact ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h ↦ hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hh : modulus t ∣ N-p

  · rw [ite_eq_left hh,mul_one]
    have hb : (start N p).card ≤ (start N p \ t).card + 2 :=
      (card_sdiff_add_card_inter (start N p) t).symm.le.trans (Nat.add_le_add_left (overlap d hn p ht) _)
    have hr' : ((start N p).card:ℝ) - 2 ≤ ((start N p \ t).card:ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast hb
    refine hr'.trans_eq ?_
    rw [show (start N p \ t) = (anchors N 0).filter (fun r ↦ r ∉ t ∧ r ∣ N-p) by
      ext r
      simp only [start,mem_sdiff,mem_filter]
      tauto,← sum_boole]
    refine sum_congr rfl fun r hr ↦ ?_
    by_cases ho : r ∈ t
    · simp [ho]
    · simp [extend,ho,eq r hr ho,hh]
  · rw [ite_eq_right hh,mul_zero]
    exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num



def piece (N p : ℕ) (l h v : ℝ) : ℝ :=
  if (start N p).card = 2 ∧ start N p ⊆ strip N ordinary v then
    (((strip N l h).filter fun r ↦ r ∣ N-p).card:ℝ) else 0

def bin (N : ℕ) (l h v : ℝ) := ∑ p ∈ V20.survivors N, piece N p l h v

private theorem piece_mono (hn : threshold ≤ N) (p : ℕ) :
    piece N p d.lo d.hi d.a ≤ piece N p d.lo d.hi d.b := by
  have h : strip N ordinary d.a ⊆ strip N ordinary d.b := subseg hn d.ab'
  unfold piece
  split_ifs with ha hb
  · exact le_rfl
  · exact False.elim (hb ⟨ha.1,ha.2.trans h⟩)
  · positivity
  · exact le_rfl

theorem bin_lower (hn : threshold ≤ N) (he : Even N) :
    credit d * H N < bin N d.lo d.hi d.b - bin N d.lo d.hi d.a := by
  have h : raw d N = ∑ p ∈ V20.survivors N, (localCount d N p:ℝ) := by
    simp only [raw,actual,← Prime55.count_eq,S14.count,localCount,← sum_boole]
    rw [sum_comm]
  refine (lower d hn he).trans_le ((sub_le_sub h.le (extra_ge d hn)).trans ?_)
  rw [← sum_sub_distrib,bin,bin,← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have sub : smallCount d N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (low_sub d hn))
  have nn := sub_nonneg.mpr (piece_mono d hn p)
  by_cases hzero : localCount d N p = 0
  · simpa only [hzero,Nat.cast_zero,mul_zero,sub_zero] using nn
  by_cases ha : (start N p).card = 2
  · obtain ⟨hb,hc⟩ := tagged d hn p ha hzero
    have ht : localCount d N p ≤ sideCount d N p := by
      refine (local_le d hn p).trans ?_
      apply le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (sub.trans_eq ha)))
      simp
    change start N p ⊆ strip N ordinary d.b at hb
    simp only [piece,ha,hb,hc,true_and,ite_true,ite_false,Nat.cast_ofNat,sub_self,
      zero_mul,sub_zero]
    exact_mod_cast ht
  refine le_trans ?_ nn
  have hh : (3:ℝ) ≤ (start N p).card := by
    have h₂ : 2 ≤ (start N p).card := by
      by_contra! h₁
      have hle := local_le d hn p
      rw [Nat.choose_eq_zero_of_lt (sub.trans_lt h₁),mul_zero] at hle
      exact hzero (Nat.eq_zero_of_le_zero hle)
    exact_mod_cast (by omega : 3 ≤ (start N p).card)
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (localCount d N p))]

open A100N20 (tally)
private theorem step (hn : threshold ≤ N) (he : Even N) {a b : ℝ}
    (h : a * H N ≤ bin N d.lo d.hi d.a) (h' : b ≤ a + credit d) :
    b * H N < bin N d.lo d.hi d.b := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (P13.hpos (above hn)).le) ?_
  rw [add_mul]
  linarith only [h,bin_lower d hn he]

private theorem zero_bin (N : ℕ) (l h v : ℝ) : 0 * H N ≤ bin N l h v := by
  rw [zero_mul]
  exact sum_nonneg fun _ _ ↦ by unfold piece; split_ifs <;> positivity

private theorem strips_join (hn : threshold ≤ N) :
    Disjoint (strip N 0.105 d.lo) (side d N) ∧
    strip N 0.105 d.lo ∪ side d N = strip N 0.105 d.hi := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have inc {a b : ℝ} (h : a ≤ b) : primes (Cut.z N a) ⊆ primes (Cut.z N b) := by
    have hz : Cut.z N a ≤ Cut.z N b := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
    intro r hr
    obtain ⟨hu,hp⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp⟩
  constructor
  · refine disjoint_left.mpr fun r hx hy ↦ ?_
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_sdiff.mp (mem_filter.mp hx).1).1
  ext r
  have h₁ : r ∈ primes (Cut.z N 0.105) → r ∈ primes (Cut.z N d.lo) := fun h ↦ inc d.al h
  have h₂ : r ∈ primes (Cut.z N d.lo) → r ∈ primes (Cut.z N d.hi) := fun h ↦ inc d.ab h
  constructor
  · intro hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨ha,hd⟩ := mem_filter.mp h
      obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₂ hb,hc⟩,hd⟩
    · obtain ⟨ha,hd⟩ := mem_filter.mp h
      obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,fun e ↦ hc (h₁ e)⟩,hd⟩
  intro hx
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
  by_cases hy : r ∈ primes (Cut.z N d.lo)
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hc⟩,hd⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,hy⟩,hd⟩))


private theorem sweep (hn : threshold ≤ N) {a b c : ℝ}
    (h : a * H N ≤ tally N d.lo) (g : b * H N < bin N d.lo d.hi d.b)
    (h' : c ≤ a + b) : c * H N < tally N d.hi := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (P13.hpos (above hn)).le) ?_
  rw [add_mul]
  refine (add_lt_add_of_le_of_lt h g).trans_le ?_
  obtain ⟨hd,hu⟩ := strips_join d hn
  unfold tally bin piece
  unfold side at hd hu
  rw [← sum_add_distrib,← hu]
  refine sum_le_sum fun p _ ↦ ?_
  rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]
  by_cases hp : (start N p).card = 2
  · simp only [hp,ite_true,true_and]
    split_ifs <;> simp
  · simp [hp]

private theorem zero_tally (N : ℕ) : 0 * H N ≤ tally N 0.105 := by
  rw [zero_mul]
  exact sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

set_option maxHeartbeats 1200000

private def p1_1 : Panel := by
  refine ⟨0.08740579, 0.08740579, 0.08780015, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000099602099 * H N < bin N 0.105 0.10537791 0.08780015 :=
  step p1_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p1_1,Article169.Next75A19.mass,ordinary])

private def p1_2 : Panel := by
  refine ⟨0.08780015, 0.08780015, 0.08821525, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000294922633 * H N < bin N 0.105 0.10537791 0.08821525 :=
  step p1_2 hn he (a:=0.000000099602099) ((bound1_1 hn he).le)
    (by norm_num [credit,volume,slack,p1_2,Article169.Next75A19.mass,ordinary])

private def p1_3 : Panel := by
  refine ⟨0.08821525, 0.08821525, 0.08865112, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000576972551 * H N < bin N 0.105 0.10537791 0.08865112 :=
  step p1_3 hn he (a:=0.000000294922633) ((bound1_2 hn he).le)
    (by norm_num [credit,volume,slack,p1_3,Article169.Next75A19.mass,ordinary])

private def p1_4 : Panel := by
  refine ⟨0.08865112, 0.08865112, 0.08910773, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000931049345 * H N < bin N 0.105 0.10537791 0.08910773 :=
  step p1_4 hn he (a:=0.000000576972551) ((bound1_3 hn he).le)
    (by norm_num [credit,volume,slack,p1_4,Article169.Next75A19.mass,ordinary])

private def p1_5 : Panel := by
  refine ⟨0.08910773, 0.08910773, 0.08960586, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_5 (hn : threshold ≤ N) (he : Even N) :
    0.000001352240305 * H N < bin N 0.105 0.10537791 0.08960586 :=
  step p1_5 hn he (a:=0.000000931049345) ((bound1_4 hn he).le)
    (by norm_num [credit,volume,slack,p1_5,Article169.Next75A19.mass,ordinary])

private def p1_6 : Panel := by
  refine ⟨0.08960586, 0.08960586, 0.09018701, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_6 (hn : threshold ≤ N) (he : Even N) :
    0.000001842549258 * H N < bin N 0.105 0.10537791 0.09018701 :=
  step p1_6 hn he (a:=0.000001352240305) ((bound1_5 hn he).le)
    (by norm_num [credit,volume,slack,p1_6,Article169.Next75A19.mass,ordinary])

private def p1_7 : Panel := by
  refine ⟨0.09018701, 0.09018701, 0.09087194, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_7 (hn : threshold ≤ N) (he : Even N) :
    0.000002353002973 * H N < bin N 0.105 0.10537791 0.09087194 :=
  step p1_7 hn he (a:=0.000001842549258) ((bound1_6 hn he).le)
    (by norm_num [credit,volume,slack,p1_7,Article169.Next75A19.mass,ordinary])

private def p1_8 : Panel := by
  refine ⟨0.08994833, 0.09087194, 0.09157762, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_8 (hn : threshold ≤ N) (he : Even N) :
    0.000002769524457 * H N < bin N 0.105 0.10537791 0.09157762 :=
  step p1_8 hn he (a:=0.000002353002973) ((bound1_7 hn he).le)
    (by norm_num [credit,volume,slack,p1_8,Article169.Next75A19.mass,ordinary])

private def p1_9 : Panel := by
  refine ⟨0.08957473, 0.09157762, 0.09232482, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_9 (hn : threshold ≤ N) (he : Even N) :
    0.000003102950822 * H N < bin N 0.105 0.10537791 0.09232482 :=
  step p1_9 hn he (a:=0.000002769524457) ((bound1_8 hn he).le)
    (by norm_num [credit,volume,slack,p1_9,Article169.Next75A19.mass,ordinary])

private def p1_10 : Panel := by
  refine ⟨0.08915963, 0.09232482, 0.09315503, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_10 (hn : threshold ≤ N) (he : Even N) :
    0.000003360854008 * H N < bin N 0.105 0.10537791 0.09315503 :=
  step p1_10 hn he (a:=0.000003102950822) ((bound1_9 hn he).le)
    (by norm_num [credit,volume,slack,p1_10,Article169.Next75A19.mass,ordinary])

private def p1_11 : Panel := by
  refine ⟨0.08869263, 0.09315503, 0.09408902, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_11 (hn : threshold ≤ N) (he : Even N) :
    0.000003536546709 * H N < bin N 0.105 0.10537791 0.09408902 :=
  step p1_11 hn he (a:=0.000003360854008) ((bound1_10 hn he).le)
    (by norm_num [credit,volume,slack,p1_11,Article169.Next75A19.mass,ordinary])

private def p1_12 : Panel := by
  refine ⟨0.08814261, 0.09408902, 0.09518906, 0.105, 0.10537791, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_12 (hn : threshold ≤ N) (he : Even N) :
    0.000003628555859 * H N < bin N 0.105 0.10537791 0.09518906 :=
  step p1_12 hn he (a:=0.000003536546709) ((bound1_11 hn he).le)
    (by norm_num [credit,volume,slack,p1_12,Article169.Next75A19.mass,ordinary])

private theorem band1 (hn : threshold ≤ N) (he : Even N) :
    0.000003628555859 * H N < tally N 0.10537791 :=
  sweep p1_12 hn (a:=0) (zero_tally N) (bound1_12 hn he) (by norm_num)

private def p2_1 : Panel := by
  refine ⟨0.08739176, 0.08739176, 0.08777131, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000091266334 * H N < bin N 0.10537791 0.10576762 0.08777131 :=
  step p2_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p2_1,Article169.Next75A19.mass,ordinary])

private def p2_2 : Panel := by
  refine ⟨0.08777131, 0.08777131, 0.08817083, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000270293052 * H N < bin N 0.10537791 0.10576762 0.08817083 :=
  step p2_2 hn he (a:=0.000000091266334) ((bound2_1 hn he).le)
    (by norm_num [credit,volume,slack,p2_2,Article169.Next75A19.mass,ordinary])

private def p2_3 : Panel := by
  refine ⟨0.08817083, 0.08817083, 0.08859032, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000528874850 * H N < bin N 0.10537791 0.10576762 0.08859032 :=
  step p2_3 hn he (a:=0.000000270293052) ((bound2_2 hn he).le)
    (by norm_num [credit,volume,slack,p2_3,Article169.Next75A19.mass,ordinary])

private def p2_4 : Panel := by
  refine ⟨0.08859032, 0.08859032, 0.08902979, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000853594648 * H N < bin N 0.10537791 0.10576762 0.08902979 :=
  step p2_4 hn he (a:=0.000000528874850) ((bound2_3 hn he).le)
    (by norm_num [credit,volume,slack,p2_4,Article169.Next75A19.mass,ordinary])

private def p2_5 : Panel := by
  refine ⟨0.08902979, 0.08902979, 0.08950922, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_5 (hn : threshold ≤ N) (he : Even N) :
    0.000001239979936 * H N < bin N 0.10537791 0.10576762 0.08950922 :=
  step p2_5 hn he (a:=0.000000853594648) ((bound2_4 hn he).le)
    (by norm_num [credit,volume,slack,p2_5,Article169.Next75A19.mass,ordinary])

private def p2_6 : Panel := by
  refine ⟨0.08950922, 0.08950922, 0.09006854, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_6 (hn : threshold ≤ N) (he : Even N) :
    0.000001689912928 * H N < bin N 0.10537791 0.10576762 0.09006854 :=
  step p2_6 hn he (a:=0.000001239979936) ((bound2_5 hn he).le)
    (by norm_num [credit,volume,slack,p2_6,Article169.Next75A19.mass,ordinary])

private def p2_7 : Panel := by
  refine ⟨0.09006854, 0.09006854, 0.09072775, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_7 (hn : threshold ≤ N) (he : Even N) :
    0.000002158523257 * H N < bin N 0.10537791 0.10576762 0.09072775 :=
  step p2_7 hn he (a:=0.000001689912928) ((bound2_6 hn he).le)
    (by norm_num [credit,volume,slack,p2_7,Article169.Next75A19.mass,ordinary])

private def p2_8 : Panel := by
  refine ⟨0.08983882, 0.09072775, 0.09140693, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_8 (hn : threshold ≤ N) (he : Even N) :
    0.000002540991447 * H N < bin N 0.10537791 0.10576762 0.09140693 :=
  step p2_8 hn he (a:=0.000002158523257) ((bound2_7 hn he).le)
    (by norm_num [credit,volume,slack,p2_8,Article169.Next75A19.mass,ordinary])

private def p2_9 : Panel := by
  refine ⟨0.08947926, 0.09140693, 0.09212606, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_9 (hn : threshold ≤ N) (he : Even N) :
    0.000002847221259 * H N < bin N 0.10537791 0.10576762 0.09212606 :=
  step p2_9 hn he (a:=0.000002540991447) ((bound2_8 hn he).le)
    (by norm_num [credit,volume,slack,p2_9,Article169.Next75A19.mass,ordinary])

private def p2_10 : Panel := by
  refine ⟨0.08907974, 0.09212606, 0.09292510, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_10 (hn : threshold ≤ N) (he : Even N) :
    0.000003084148321 * H N < bin N 0.10537791 0.10576762 0.09292510 :=
  step p2_10 hn he (a:=0.000002847221259) ((bound2_9 hn he).le)
    (by norm_num [credit,volume,slack,p2_10,Article169.Next75A19.mass,ordinary])

private def p2_11 : Panel := by
  refine ⟨0.08863028, 0.09292510, 0.09382402, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_11 (hn : threshold ≤ N) (he : Even N) :
    0.000003245593025 * H N < bin N 0.10537791 0.10576762 0.09382402 :=
  step p2_11 hn he (a:=0.000003084148321) ((bound2_10 hn he).le)
    (by norm_num [credit,volume,slack,p2_11,Article169.Next75A19.mass,ordinary])

private def p2_12 : Panel := by
  refine ⟨0.08810091, 0.09382402, 0.09488275, 0.10537791, 0.10576762, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_12 (hn : threshold ≤ N) (he : Even N) :
    0.000003330167597 * H N < bin N 0.10537791 0.10576762 0.09488275 :=
  step p2_12 hn he (a:=0.000003245593025) ((bound2_11 hn he).le)
    (by norm_num [credit,volume,slack,p2_12,Article169.Next75A19.mass,ordinary])

private theorem band2 (hn : threshold ≤ N) (he : Even N) :
    0.000006958723456 * H N < tally N 0.10576762 :=
  sweep p2_12 hn (a:=0.000003628555859) ((band1 hn he).le) (bound2_12 hn he) (by norm_num)

private def p3_1 : Panel := by
  refine ⟨0.08737726, 0.08737726, 0.08774150, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000083096473 * H N < bin N 0.10576762 0.10617046 0.08774150 :=
  step p3_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p3_1,Article169.Next75A19.mass,ordinary])

private def p3_2 : Panel := by
  refine ⟨0.08774150, 0.08774150, 0.08812490, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000246141092 * H N < bin N 0.10576762 0.10617046 0.08812490 :=
  step p3_2 hn he (a:=0.000000083096473) ((bound3_1 hn he).le)
    (by norm_num [credit,volume,slack,p3_2,Article169.Next75A19.mass,ordinary])

private def p3_3 : Panel := by
  refine ⟨0.08812490, 0.08812490, 0.08852748, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000481713836 * H N < bin N 0.10576762 0.10617046 0.08852748 :=
  step p3_3 hn he (a:=0.000000246141092) ((bound3_2 hn he).le)
    (by norm_num [credit,volume,slack,p3_3,Article169.Next75A19.mass,ordinary])

private def p3_4 : Panel := by
  refine ⟨0.08852748, 0.08852748, 0.08894922, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000777618801 * H N < bin N 0.10576762 0.10617046 0.08894922 :=
  step p3_4 hn he (a:=0.000000481713836) ((bound3_3 hn he).le)
    (by norm_num [credit,volume,slack,p3_4,Article169.Next75A19.mass,ordinary])

private def p3_5 : Panel := by
  refine ⟨0.08894922, 0.08894922, 0.08940931, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_5 (hn : threshold ≤ N) (he : Even N) :
    0.000001129828379 * H N < bin N 0.10576762 0.10617046 0.08940931 :=
  step p3_5 hn he (a:=0.000000777618801) ((bound3_4 hn he).le)
    (by norm_num [credit,volume,slack,p3_5,Article169.Next75A19.mass,ordinary])

private def p3_6 : Panel := by
  refine ⟨0.08940931, 0.08940931, 0.08994608, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_6 (hn : threshold ≤ N) (he : Even N) :
    0.000001540117026 * H N < bin N 0.10576762 0.10617046 0.08994608 :=
  step p3_6 hn he (a:=0.000001129828379) ((bound3_5 hn he).le)
    (by norm_num [credit,volume,slack,p3_6,Article169.Next75A19.mass,ordinary])

private def p3_7 : Panel := by
  refine ⟨0.08994608, 0.08994608, 0.09057870, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_7 (hn : threshold ≤ N) (he : Even N) :
    0.000001967606253 * H N < bin N 0.10576762 0.10617046 0.09057870 :=
  step p3_7 hn he (a:=0.000001540117026) ((bound3_6 hn he).le)
    (by norm_num [credit,volume,slack,p3_7,Article169.Next75A19.mass,ordinary])

private def p3_8 : Panel := by
  refine ⟨0.08972562, 0.09057870, 0.09123049, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_8 (hn : threshold ≤ N) (he : Even N) :
    0.000002316601139 * H N < bin N 0.10576762 0.10617046 0.09123049 :=
  step p3_8 hn he (a:=0.000001967606253) ((bound3_7 hn he).le)
    (by norm_num [credit,volume,slack,p3_8,Article169.Next75A19.mass,ordinary])

private def p3_9 : Panel := by
  refine ⟨0.08938056, 0.09123049, 0.09192062, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_9 (hn : threshold ≤ N) (he : Even N) :
    0.000002596093123 * H N < bin N 0.10576762 0.10617046 0.09192062 :=
  step p3_9 hn he (a:=0.000002316601139) ((bound3_8 hn he).le)
    (by norm_num [credit,volume,slack,p3_9,Article169.Next75A19.mass,ordinary])

private def p3_10 : Panel := by
  refine ⟨0.08899715, 0.09192062, 0.09268743, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_10 (hn : threshold ≤ N) (he : Even N) :
    0.000002812384260 * H N < bin N 0.10576762 0.10617046 0.09268743 :=
  step p3_10 hn he (a:=0.000002596093123) ((bound3_9 hn he).le)
    (by norm_num [credit,volume,slack,p3_10,Article169.Next75A19.mass,ordinary])

private def p3_11 : Panel := by
  refine ⟨0.08856582, 0.09268743, 0.09355009, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_11 (hn : threshold ≤ N) (he : Even N) :
    0.000002959808391 * H N < bin N 0.10576762 0.10617046 0.09355009 :=
  step p3_11 hn he (a:=0.000002812384260) ((bound3_10 hn he).le)
    (by norm_num [credit,volume,slack,p3_11,Article169.Next75A19.mass,ordinary])

private def p3_12 : Panel := by
  refine ⟨0.08805781, 0.09355009, 0.09456611, 0.10576762, 0.10617046, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_12 (hn : threshold ≤ N) (he : Even N) :
    0.000003037064930 * H N < bin N 0.10576762 0.10617046 0.09456611 :=
  step p3_12 hn he (a:=0.000002959808391) ((bound3_11 hn he).le)
    (by norm_num [credit,volume,slack,p3_12,Article169.Next75A19.mass,ordinary])

private theorem band3 (hn : threshold ≤ N) (he : Even N) :
    0.000009995788386 * H N < tally N 0.10617046 :=
  sweep p3_12 hn (a:=0.000006958723456) ((band2 hn he).le) (bound3_12 hn he) (by norm_num)

private def p4_1 : Panel := by
  refine ⟨0.08736223, 0.08736223, 0.08771060, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000075092944 * H N < bin N 0.10617046 0.10658801 0.08771060 :=
  step p4_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p4_1,Article169.Next75A19.mass,ordinary])

private def p4_2 : Panel := by
  refine ⟨0.08771060, 0.08771060, 0.08807730, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000222478612 * H N < bin N 0.10617046 0.10658801 0.08807730 :=
  step p4_2 hn he (a:=0.000000075092944) ((bound4_1 hn he).le)
    (by norm_num [credit,volume,slack,p4_2,Article169.Next75A19.mass,ordinary])

private def p4_3 : Panel := by
  refine ⟨0.08807730, 0.08807730, 0.08846234, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000435488161 * H N < bin N 0.10617046 0.10658801 0.08846234 :=
  step p4_3 hn he (a:=0.000000222478612) ((bound4_2 hn he).le)
    (by norm_num [credit,volume,slack,p4_3,Article169.Next75A19.mass,ordinary])

private def p4_4 : Panel := by
  refine ⟨0.08846234, 0.08846234, 0.08886571, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000703136320 * H N < bin N 0.10617046 0.10658801 0.08886571 :=
  step p4_4 hn he (a:=0.000000435488161) ((bound4_3 hn he).le)
    (by norm_num [credit,volume,slack,p4_4,Article169.Next75A19.mass,ordinary])

private def p4_5 : Panel := by
  refine ⟨0.08886571, 0.08886571, 0.08930576, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_5 (hn : threshold ≤ N) (he : Even N) :
    0.000001021816523 * H N < bin N 0.10617046 0.10658801 0.08930576 :=
  step p4_5 hn he (a:=0.000000703136320) ((bound4_4 hn he).le)
    (by norm_num [credit,volume,slack,p4_5,Article169.Next75A19.mass,ordinary])

private def p4_6 : Panel := by
  refine ⟨0.08930576, 0.08930576, 0.08981914, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_6 (hn : threshold ≤ N) (he : Even N) :
    0.000001393175512 * H N < bin N 0.10617046 0.10658801 0.08981914 :=
  step p4_6 hn he (a:=0.000001021816523) ((bound4_5 hn he).le)
    (by norm_num [credit,volume,slack,p4_6,Article169.Next75A19.mass,ordinary])

private def p4_7 : Panel := by
  refine ⟨0.08981914, 0.08981914, 0.09042420, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_7 (hn : threshold ≤ N) (he : Even N) :
    0.000001780274788 * H N < bin N 0.10617046 0.10658801 0.09042420 :=
  step p4_7 hn he (a:=0.000001393175512) ((bound4_6 hn he).le)
    (by norm_num [credit,volume,slack,p4_7,Article169.Next75A19.mass,ordinary])

private def p4_8 : Panel := by
  refine ⟨0.08960829, 0.09042420, 0.09104760, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_8 (hn : threshold ≤ N) (he : Even N) :
    0.000002096379889 * H N < bin N 0.10617046 0.10658801 0.09104760 :=
  step p4_8 hn he (a:=0.000001780274788) ((bound4_7 hn he).le)
    (by norm_num [credit,volume,slack,p4_8,Article169.Next75A19.mass,ordinary])

private def p4_9 : Panel := by
  refine ⟨0.08927826, 0.09104760, 0.09170767, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_9 (hn : threshold ≤ N) (he : Even N) :
    0.000002349591751 * H N < bin N 0.10617046 0.10658801 0.09170767 :=
  step p4_9 hn he (a:=0.000002096379889) ((bound4_8 hn he).le)
    (by norm_num [credit,volume,slack,p4_9,Article169.Next75A19.mass,ordinary])

private def p4_10 : Panel := by
  refine ⟨0.08891156, 0.09170767, 0.09244107, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_10 (hn : threshold ≤ N) (he : Even N) :
    0.000002545593591 * H N < bin N 0.10617046 0.10658801 0.09244107 :=
  step p4_10 hn he (a:=0.000002349591751) ((bound4_9 hn he).le)
    (by norm_num [credit,volume,slack,p4_10,Article169.Next75A19.mass,ordinary])

private def p4_11 : Panel := by
  refine ⟨0.08849901, 0.09244107, 0.09326616, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_11 (hn : threshold ≤ N) (he : Even N) :
    0.000002679229430 * H N < bin N 0.10617046 0.10658801 0.09326616 :=
  step p4_11 hn he (a:=0.000002545593591) ((bound4_10 hn he).le)
    (by norm_num [credit,volume,slack,p4_11,Article169.Next75A19.mass,ordinary])

private def p4_12 : Panel := by
  refine ⟨0.08801313, 0.09326616, 0.09423792, 0.10617046, 0.10658801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_12 (hn : threshold ≤ N) (he : Even N) :
    0.000002749284838 * H N < bin N 0.10617046 0.10658801 0.09423792 :=
  step p4_12 hn he (a:=0.000002679229430) ((bound4_11 hn he).le)
    (by norm_num [credit,volume,slack,p4_12,Article169.Next75A19.mass,ordinary])

private theorem band4 (hn : threshold ≤ N) (he : Even N) :
    0.000012745073224 * H N < tally N 0.10658801 :=
  sweep p4_12 hn (a:=0.000009995788386) ((band3 hn he).le) (bound4_12 hn he) (by norm_num)

private def p5_1 : Panel := by
  refine ⟨0.08734660, 0.08734660, 0.08767847, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000067268555 * H N < bin N 0.10658801 0.10702224 0.08767847 :=
  step p5_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p5_1,Article169.Next75A19.mass,ordinary])

private def p5_2 : Panel := by
  refine ⟨0.08767847, 0.08767847, 0.08802780, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000199337648 * H N < bin N 0.10658801 0.10702224 0.08802780 :=
  step p5_2 hn he (a:=0.000000067268555) ((bound5_1 hn he).le)
    (by norm_num [credit,volume,slack,p5_2,Article169.Next75A19.mass,ordinary])

private def p5_3 : Panel := by
  refine ⟨0.08802780, 0.08802780, 0.08839460, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000390269262 * H N < bin N 0.10658801 0.10702224 0.08839460 :=
  step p5_3 hn he (a:=0.000000199337648) ((bound5_2 hn he).le)
    (by norm_num [credit,volume,slack,p5_3,Article169.Next75A19.mass,ordinary])

private def p5_4 : Panel := by
  refine ⟨0.08839460, 0.08839460, 0.08877887, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000630257952 * H N < bin N 0.10658801 0.10702224 0.08877887 :=
  step p5_4 hn he (a:=0.000000390269262) ((bound5_3 hn he).le)
    (by norm_num [credit,volume,slack,p5_4,Article169.Next75A19.mass,ordinary])

private def p5_5 : Panel := by
  refine ⟨0.08877887, 0.08877887, 0.08919807, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000916094040 * H N < bin N 0.10658801 0.10702224 0.08919807 :=
  step p5_5 hn he (a:=0.000000630257952) ((bound5_4 hn he).le)
    (by norm_num [credit,volume,slack,p5_5,Article169.Next75A19.mass,ordinary])

private def p5_6 : Panel := by
  refine ⟨0.08919807, 0.08919807, 0.08968714, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_6 (hn : threshold ≤ N) (he : Even N) :
    0.000001249315124 * H N < bin N 0.10658801 0.10702224 0.08968714 :=
  step p5_6 hn he (a:=0.000000916094040) ((bound5_5 hn he).le)
    (by norm_num [credit,volume,slack,p5_6,Article169.Next75A19.mass,ordinary])

private def p5_7 : Panel := by
  refine ⟨0.08968714, 0.08968714, 0.09026354, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_7 (hn : threshold ≤ N) (he : Even N) :
    0.000001596812255 * H N < bin N 0.10658801 0.10702224 0.09026354 :=
  step p5_7 hn he (a:=0.000001249315124) ((bound5_6 hn he).le)
    (by norm_num [credit,volume,slack,p5_7,Article169.Next75A19.mass,ordinary])

private def p5_8 : Panel := by
  refine ⟨0.08948627, 0.09026354, 0.09085741, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_8 (hn : threshold ≤ N) (he : Even N) :
    0.000001880654619 * H N < bin N 0.10658801 0.10702224 0.09085741 :=
  step p5_8 hn he (a:=0.000001596812255) ((bound5_7 hn he).le)
    (by norm_num [credit,volume,slack,p5_8,Article169.Next75A19.mass,ordinary])

private def p5_9 : Panel := by
  refine ⟨0.08917187, 0.09085741, 0.09148621, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_9 (hn : threshold ≤ N) (he : Even N) :
    0.000002108078904 * H N < bin N 0.10658801 0.10702224 0.09148621 :=
  step p5_9 hn he (a:=0.000001880654619) ((bound5_8 hn he).le)
    (by norm_num [credit,volume,slack,p5_9,Article169.Next75A19.mass,ordinary])

private def p5_10 : Panel := by
  refine ⟨0.08882254, 0.09148621, 0.09218488, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_10 (hn : threshold ≤ N) (he : Even N) :
    0.000002284169863 * H N < bin N 0.10658801 0.10702224 0.09218488 :=
  step p5_10 hn he (a:=0.000002108078904) ((bound5_9 hn he).le)
    (by norm_num [credit,volume,slack,p5_10,Article169.Next75A19.mass,ordinary])

private def p5_11 : Panel := by
  refine ⟨0.08842954, 0.09218488, 0.09297088, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_11 (hn : threshold ≤ N) (he : Even N) :
    0.000002404265292 * H N < bin N 0.10658801 0.10702224 0.09297088 :=
  step p5_11 hn he (a:=0.000002284169863) ((bound5_10 hn he).le)
    (by norm_num [credit,volume,slack,p5_11,Article169.Next75A19.mass,ordinary])

private def p5_12 : Panel := by
  refine ⟨0.08796667, 0.09297088, 0.09389661, 0.10658801, 0.10702224, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_12 (hn : threshold ≤ N) (he : Even N) :
    0.000002467247618 * H N < bin N 0.10658801 0.10702224 0.09389661 :=
  step p5_12 hn he (a:=0.000002404265292) ((bound5_11 hn he).le)
    (by norm_num [credit,volume,slack,p5_12,Article169.Next75A19.mass,ordinary])

private theorem band5 (hn : threshold ≤ N) (he : Even N) :
    0.000015212320842 * H N < tally N 0.10702224 :=
  sweep p5_12 hn (a:=0.000012745073224) ((band4 hn he).le) (bound5_12 hn he) (by norm_num)

private def p6_1 : Panel := by
  refine ⟨0.08733028, 0.08733028, 0.08764492, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000059625291 * H N < bin N 0.10702224 0.10747559 0.08764492 :=
  step p6_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p6_1,Article169.Next75A19.mass,ordinary])

private def p6_2 : Panel := by
  refine ⟨0.08764492, 0.08764492, 0.08797612, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000176728885 * H N < bin N 0.10702224 0.10747559 0.08797612 :=
  step p6_2 hn he (a:=0.000000059625291) ((bound6_1 hn he).le)
    (by norm_num [credit,volume,slack,p6_2,Article169.Next75A19.mass,ordinary])

private def p6_3 : Panel := by
  refine ⟨0.08797612, 0.08797612, 0.08832388, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000346079515 * H N < bin N 0.10702224 0.10747559 0.08832388 :=
  step p6_3 hn he (a:=0.000000176728885) ((bound6_2 hn he).le)
    (by norm_num [credit,volume,slack,p6_3,Article169.Next75A19.mass,ordinary])

private def p6_4 : Panel := by
  refine ⟨0.08832388, 0.08832388, 0.08868820, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000559012347 * H N < bin N 0.10702224 0.10747559 0.08868820 :=
  step p6_4 hn he (a:=0.000000346079515) ((bound6_3 hn he).le)
    (by norm_num [credit,volume,slack,p6_4,Article169.Next75A19.mass,ordinary])

private def p6_5 : Panel := by
  refine ⟨0.08868820, 0.08868820, 0.08908564, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000812716163 * H N < bin N 0.10702224 0.10747559 0.08908564 :=
  step p6_5 hn he (a:=0.000000559012347) ((bound6_4 hn he).le)
    (by norm_num [credit,volume,slack,p6_5,Article169.Next75A19.mass,ordinary])

private def p6_6 : Panel := by
  refine ⟨0.08908564, 0.08908564, 0.08954932, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_6 (hn : threshold ≤ N) (he : Even N) :
    0.000001108594870 * H N < bin N 0.10702224 0.10747559 0.08954932 :=
  step p6_6 hn he (a:=0.000000812716163) ((bound6_5 hn he).le)
    (by norm_num [credit,volume,slack,p6_6,Article169.Next75A19.mass,ordinary])

private def p6_7 : Panel := by
  refine ⟨0.08954932, 0.08954932, 0.09009580, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_7 (hn : threshold ≤ N) (he : Even N) :
    0.000001417299256 * H N < bin N 0.10702224 0.10747559 0.09009580 :=
  step p6_7 hn he (a:=0.000001108594870) ((bound6_6 hn he).le)
    (by norm_num [credit,volume,slack,p6_7,Article169.Next75A19.mass,ordinary])

private def p6_8 : Panel := by
  refine ⟨0.08935888, 0.09009580, 0.09065884, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_8 (hn : threshold ≤ N) (he : Even N) :
    0.000001669525756 * H N < bin N 0.10702224 0.10747559 0.09065884 :=
  step p6_8 hn he (a:=0.000001417299256) ((bound6_7 hn he).le)
    (by norm_num [credit,volume,slack,p6_8,Article169.Next75A19.mass,ordinary])

private def p6_9 : Panel := by
  refine ⟨0.08906080, 0.09065884, 0.09125500, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_9 (hn : threshold ≤ N) (he : Even N) :
    0.000001871672512 * H N < bin N 0.10702224 0.10747559 0.09125500 :=
  step p6_9 hn he (a:=0.000001669525756) ((bound6_8 hn he).le)
    (by norm_num [credit,volume,slack,p6_9,Article169.Next75A19.mass,ordinary])

private def p6_10 : Panel := by
  refine ⟨0.08872960, 0.09125500, 0.09191740, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_10 (hn : threshold ≤ N) (he : Even N) :
    0.000002028235756 * H N < bin N 0.10702224 0.10747559 0.09191740 :=
  step p6_10 hn he (a:=0.000001871672512) ((bound6_9 hn he).le)
    (by norm_num [credit,volume,slack,p6_10,Article169.Next75A19.mass,ordinary])

private def p6_11 : Panel := by
  refine ⟨0.08835700, 0.09191740, 0.09266260, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_11 (hn : threshold ≤ N) (he : Even N) :
    0.000002135048711 * H N < bin N 0.10702224 0.10747559 0.09266260 :=
  step p6_11 hn he (a:=0.000002028235756) ((bound6_10 hn he).le)
    (by norm_num [credit,volume,slack,p6_11,Article169.Next75A19.mass,ordinary])

private def p6_12 : Panel := by
  refine ⟨0.08791816, 0.09266260, 0.09354028, 0.10702224, 0.10747559, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_12 (hn : threshold ≤ N) (he : Even N) :
    0.000002191088429 * H N < bin N 0.10702224 0.10747559 0.09354028 :=
  step p6_12 hn he (a:=0.000002135048711) ((bound6_11 hn he).le)
    (by norm_num [credit,volume,slack,p6_12,Article169.Next75A19.mass,ordinary])

private theorem band6 (hn : threshold ≤ N) (he : Even N) :
    0.000017403409271 * H N < tally N 0.10747559 :=
  sweep p6_12 hn (a:=0.000015212320842) ((band5 hn he).le) (bound6_12 hn he) (by norm_num)

private def p7_1 : Panel := by
  refine ⟨0.08731316, 0.08731316, 0.08760972, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000052172059 * H N < bin N 0.10747559 0.10795118 0.08760972 :=
  step p7_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p7_1,Article169.Next75A19.mass,ordinary])

private def p7_2 : Panel := by
  refine ⟨0.08760972, 0.08760972, 0.08792190, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000154676321 * H N < bin N 0.10747559 0.10795118 0.08792190 :=
  step p7_2 hn he (a:=0.000000052172059) ((bound7_1 hn he).le)
    (by norm_num [credit,volume,slack,p7_2,Article169.Next75A19.mass,ordinary])

private def p7_3 : Panel := by
  refine ⟨0.08792190, 0.08792190, 0.08824969, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000302966760 * H N < bin N 0.10747559 0.10795118 0.08824969 :=
  step p7_3 hn he (a:=0.000000154676321) ((bound7_2 hn he).le)
    (by norm_num [credit,volume,slack,p7_3,Article169.Next75A19.mass,ordinary])

private def p7_4 : Panel := by
  refine ⟨0.08824969, 0.08824969, 0.08859308, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000489481971 * H N < bin N 0.10747559 0.10795118 0.08859308 :=
  step p7_4 hn he (a:=0.000000302966760) ((bound7_3 hn he).le)
    (by norm_num [credit,volume,slack,p7_4,Article169.Next75A19.mass,ordinary])

private def p7_5 : Panel := by
  refine ⟨0.08859308, 0.08859308, 0.08896769, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000711794956 * H N < bin N 0.10747559 0.10795118 0.08896769 :=
  step p7_5 hn he (a:=0.000000489481971) ((bound7_4 hn he).le)
    (by norm_num [credit,volume,slack,p7_5,Article169.Next75A19.mass,ordinary])

private def p7_6 : Panel := by
  refine ⟨0.08896769, 0.08896769, 0.08940474, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000971177179 * H N < bin N 0.10747559 0.10795118 0.08940474 :=
  step p7_6 hn he (a:=0.000000711794956) ((bound7_5 hn he).le)
    (by norm_num [credit,volume,slack,p7_6,Article169.Next75A19.mass,ordinary])

private def p7_7 : Panel := by
  refine ⟨0.08940474, 0.08940474, 0.08991983, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_7 (hn : threshold ≤ N) (he : Even N) :
    0.000001241938235 * H N < bin N 0.10747559 0.10795118 0.08991983 :=
  step p7_7 hn he (a:=0.000000971177179) ((bound7_6 hn he).le)
    (by norm_num [credit,volume,slack,p7_7,Article169.Next75A19.mass,ordinary])

private def p7_8 : Panel := by
  refine ⟨0.08922524, 0.08991983, 0.09045053, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_8 (hn : threshold ≤ N) (he : Even N) :
    0.000001463230688 * H N < bin N 0.10747559 0.10795118 0.09045053 :=
  step p7_8 hn he (a:=0.000001241938235) ((bound7_7 hn he).le)
    (by norm_num [credit,volume,slack,p7_8,Article169.Next75A19.mass,ordinary])

private def p7_9 : Panel := by
  refine ⟨0.08894428, 0.09045053, 0.09101245, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_9 (hn : threshold ≤ N) (he : Even N) :
    0.000001640635453 * H N < bin N 0.10747559 0.10795118 0.09101245 :=
  step p7_9 hn he (a:=0.000001463230688) ((bound7_8 hn he).le)
    (by norm_num [credit,volume,slack,p7_9,Article169.Next75A19.mass,ordinary])

private def p7_10 : Panel := by
  refine ⟨0.08863211, 0.09101245, 0.09163680, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001778076924 * H N < bin N 0.10747559 0.10795118 0.09163680 :=
  step p7_10 hn he (a:=0.000001640635453) ((bound7_9 hn he).le)
    (by norm_num [credit,volume,slack,p7_10,Article169.Next75A19.mass,ordinary])

private def p7_11 : Panel := by
  refine ⟨0.08828091, 0.09163680, 0.09233920, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001871878042 * H N < bin N 0.10747559 0.10795118 0.09233920 :=
  step p7_11 hn he (a:=0.000001778076924) ((bound7_10 hn he).le)
    (by norm_num [credit,volume,slack,p7_11,Article169.Next75A19.mass,ordinary])

private def p7_12 : Panel := by
  refine ⟨0.08786727, 0.09233920, 0.09316647, 0.10747559, 0.10795118, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001921112930 * H N < bin N 0.10747559 0.10795118 0.09316647 :=
  step p7_12 hn he (a:=0.000001871878042) ((bound7_11 hn he).le)
    (by norm_num [credit,volume,slack,p7_12,Article169.Next75A19.mass,ordinary])

private theorem band7 (hn : threshold ≤ N) (he : Even N) :
    0.000019324522201 * H N < tally N 0.10795118 :=
  sweep p7_12 hn (a:=0.000017403409271) ((band6 hn he).le) (bound7_12 hn he) (by norm_num)

private def p8_1 : Panel := by
  refine ⟨0.08729509, 0.08729509, 0.08757258, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000044921524 * H N < bin N 0.10795118 0.10845312 0.08757258 :=
  step p8_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p8_1,Article169.Next75A19.mass,ordinary])

private def p8_2 : Panel := by
  refine ⟨0.08757258, 0.08757258, 0.08786468, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000133213235 * H N < bin N 0.10795118 0.10845312 0.08786468 :=
  step p8_2 hn he (a:=0.000000044921524) ((bound8_1 hn he).le)
    (by norm_num [credit,volume,slack,p8_2,Article169.Next75A19.mass,ordinary])

private def p8_3 : Panel := by
  refine ⟨0.08786468, 0.08786468, 0.08817138, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000260987141 * H N < bin N 0.10795118 0.10845312 0.08817138 :=
  step p8_3 hn he (a:=0.000000133213235) ((bound8_2 hn he).le)
    (by norm_num [credit,volume,slack,p8_3,Article169.Next75A19.mass,ordinary])

private def p8_4 : Panel := by
  refine ⟨0.08817138, 0.08817138, 0.08849269, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000421764013 * H N < bin N 0.10795118 0.10845312 0.08849269 :=
  step p8_4 hn he (a:=0.000000260987141) ((bound8_3 hn he).le)
    (by norm_num [credit,volume,slack,p8_4,Article169.Next75A19.mass,ordinary])

private def p8_5 : Panel := by
  refine ⟨0.08849269, 0.08849269, 0.08884321, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000613474819 * H N < bin N 0.10795118 0.10845312 0.08884321 :=
  step p8_5 hn he (a:=0.000000421764013) ((bound8_4 hn he).le)
    (by norm_num [credit,volume,slack,p8_5,Article169.Next75A19.mass,ordinary])

private def p8_6 : Panel := by
  refine ⟨0.08884321, 0.08884321, 0.08925215, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000837250963 * H N < bin N 0.10795118 0.10845312 0.08925215 :=
  step p8_6 hn he (a:=0.000000613474819) ((bound8_5 hn he).le)
    (by norm_num [credit,volume,slack,p8_6,Article169.Next75A19.mass,ordinary])

private def p8_7 : Panel := by
  refine ⟨0.08925215, 0.08925215, 0.08973411, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_7 (hn : threshold ≤ N) (he : Even N) :
    0.000001070970590 * H N < bin N 0.10795118 0.10845312 0.08973411 :=
  step p8_7 hn he (a:=0.000000837250963) ((bound8_6 hn he).le)
    (by norm_num [credit,volume,slack,p8_7,Article169.Next75A19.mass,ordinary])

private def p8_8 : Panel := by
  refine ⟨0.08908420, 0.08973411, 0.09023068, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_8 (hn : threshold ≤ N) (he : Even N) :
    0.000001262052377 * H N < bin N 0.10795118 0.10845312 0.09023068 :=
  step p8_8 hn he (a:=0.000001070970590) ((bound8_7 hn he).le)
    (by norm_num [credit,volume,slack,p8_8,Article169.Next75A19.mass,ordinary])

private def p8_9 : Panel := by
  refine ⟨0.08882131, 0.09023068, 0.09075646, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_9 (hn : threshold ≤ N) (he : Even N) :
    0.000001415283197 * H N < bin N 0.10795118 0.10845312 0.09075646 :=
  step p8_9 hn he (a:=0.000001262052377) ((bound8_8 hn he).le)
    (by norm_num [credit,volume,slack,p8_9,Article169.Next75A19.mass,ordinary])

private def p8_10 : Panel := by
  refine ⟨0.08852921, 0.09075646, 0.09134066, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001534035977 * H N < bin N 0.10795118 0.10845312 0.09134066 :=
  step p8_10 hn he (a:=0.000001415283197) ((bound8_9 hn he).le)
    (by norm_num [credit,volume,slack,p8_10,Article169.Next75A19.mass,ordinary])

private def p8_11 : Panel := by
  refine ⟨0.08820060, 0.09134066, 0.09199788, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001615112312 * H N < bin N 0.10795118 0.10845312 0.09199788 :=
  step p8_11 hn he (a:=0.000001534035977) ((bound8_10 hn he).le)
    (by norm_num [credit,volume,slack,p8_11,Article169.Next75A19.mass,ordinary])

private def p8_12 : Panel := by
  refine ⟨0.08781357, 0.09199788, 0.09277194, 0.10795118, 0.10845312, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001657689381 * H N < bin N 0.10795118 0.10845312 0.09277194 :=
  step p8_12 hn he (a:=0.000001615112312) ((bound8_11 hn he).le)
    (by norm_num [credit,volume,slack,p8_12,Article169.Next75A19.mass,ordinary])

private theorem band8 (hn : threshold ≤ N) (he : Even N) :
    0.000020982211582 * H N < tally N 0.10845312 :=
  sweep p8_12 hn (a:=0.000019324522201) ((band7 hn he).le) (bound8_12 hn he) (by norm_num)

private def p9_1 : Panel := by
  refine ⟨0.08727587, 0.08727587, 0.08753307, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000037881476 * H N < bin N 0.10845312 0.10898700 0.08753307 :=
  step p9_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p9_1,Article169.Next75A19.mass,ordinary])

private def p9_2 : Panel := by
  refine ⟨0.08753307, 0.08753307, 0.08780382, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000112369639 * H N < bin N 0.10845312 0.10898700 0.08780382 :=
  step p9_2 hn he (a:=0.000000037881476) ((bound9_1 hn he).le)
    (by norm_num [credit,volume,slack,p9_2,Article169.Next75A19.mass,ordinary])

private def p9_3 : Panel := by
  refine ⟨0.08780382, 0.08780382, 0.08808810, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000220210091 * H N < bin N 0.10845312 0.10898700 0.08808810 :=
  step p9_3 hn he (a:=0.000000112369639) ((bound9_2 hn he).le)
    (by norm_num [credit,volume,slack,p9_3,Article169.Next75A19.mass,ordinary])

private def p9_4 : Panel := by
  refine ⟨0.08808810, 0.08808810, 0.08838592, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000355959361 * H N < bin N 0.10845312 0.10898700 0.08838592 :=
  step p9_4 hn he (a:=0.000000220210091) ((bound9_3 hn he).le)
    (by norm_num [credit,volume,slack,p9_4,Article169.Next75A19.mass,ordinary])

private def p9_5 : Panel := by
  refine ⟨0.08838592, 0.08838592, 0.08871081, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000517894731 * H N < bin N 0.10845312 0.10898700 0.08871081 :=
  step p9_5 hn he (a:=0.000000355959361) ((bound9_4 hn he).le)
    (by norm_num [credit,volume,slack,p9_5,Article169.Next75A19.mass,ordinary])

private def p9_6 : Panel := by
  refine ⟨0.08871081, 0.08871081, 0.08908985, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000707007795 * H N < bin N 0.10845312 0.10898700 0.08908985 :=
  step p9_6 hn he (a:=0.000000517894731) ((bound9_5 hn he).le)
    (by norm_num [credit,volume,slack,p9_6,Article169.Next75A19.mass,ordinary])

private def p9_7 : Panel := by
  refine ⟨0.08908985, 0.08908985, 0.08953658, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000904643432 * H N < bin N 0.10845312 0.10898700 0.08953658 :=
  step p9_7 hn he (a:=0.000000707007795) ((bound9_6 hn he).le)
    (by norm_num [credit,volume,slack,p9_7,Article169.Next75A19.mass,ordinary])

private def p9_8 : Panel := by
  refine ⟨0.08893418, 0.08953658, 0.08999684, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_8 (hn : threshold ≤ N) (he : Even N) :
    0.000001066276780 * H N < bin N 0.10845312 0.10898700 0.08999684 :=
  step p9_8 hn he (a:=0.000000904643432) ((bound9_7 hn he).le)
    (by norm_num [credit,volume,slack,p9_8,Article169.Next75A19.mass,ordinary])

private def p9_9 : Panel := by
  refine ⟨0.08869051, 0.08999684, 0.09048418, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_9 (hn : threshold ≤ N) (he : Even N) :
    0.000001195936113 * H N < bin N 0.10845312 0.10898700 0.09048418 :=
  step p9_9 hn he (a:=0.000001066276780) ((bound9_8 hn he).le)
    (by norm_num [credit,volume,slack,p9_9,Article169.Next75A19.mass,ordinary])

private def p9_10 : Panel := by
  refine ⟨0.08841976, 0.09048418, 0.09102567, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001296457266 * H N < bin N 0.10845312 0.10898700 0.09102567 :=
  step p9_10 hn he (a:=0.000001195936113) ((bound9_9 hn he).le)
    (by norm_num [credit,volume,slack,p9_10,Article169.Next75A19.mass,ordinary])

private def p9_11 : Panel := by
  refine ⟨0.08811518, 0.09102567, 0.09163484, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001365114850 * H N < bin N 0.10845312 0.10898700 0.09163484 :=
  step p9_11 hn he (a:=0.000001296457266) ((bound9_10 hn he).le)
    (by norm_num [credit,volume,slack,p9_11,Article169.Next75A19.mass,ordinary])

private def p9_12 : Panel := by
  refine ⟨0.08775644, 0.09163484, 0.09235231, 0.10845312, 0.10898700, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001401189917 * H N < bin N 0.10845312 0.10898700 0.09235231 :=
  step p9_12 hn he (a:=0.000001365114850) ((bound9_11 hn he).le)
    (by norm_num [credit,volume,slack,p9_12,Article169.Next75A19.mass,ordinary])

private theorem band9 (hn : threshold ≤ N) (he : Even N) :
    0.000022383401499 * H N < tally N 0.10898700 :=
  sweep p9_12 hn (a:=0.000020982211582) ((band8 hn he).le) (bound9_12 hn he) (by norm_num)

private def p10_1 : Panel := by
  refine ⟨0.08725521, 0.08725521, 0.08749061, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000031065549 * H N < bin N 0.10898700 0.10956077 0.08749061 :=
  step p10_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p10_1,Article169.Next75A19.mass,ordinary])

private def p10_2 : Panel := by
  refine ⟨0.08749061, 0.08749061, 0.08773841, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000092180963 * H N < bin N 0.10898700 0.10956077 0.08773841 :=
  step p10_2 hn he (a:=0.000000031065549) ((bound10_1 hn he).le)
    (by norm_num [credit,volume,slack,p10_2,Article169.Next75A19.mass,ordinary])

private def p10_3 : Panel := by
  refine ⟨0.08773841, 0.08773841, 0.08799859, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000180698963 * H N < bin N 0.10898700 0.10956077 0.08799859 :=
  step p10_3 hn he (a:=0.000000092180963) ((bound10_2 hn he).le)
    (by norm_num [credit,volume,slack,p10_3,Article169.Next75A19.mass,ordinary])

private def p10_4 : Panel := by
  refine ⟨0.08799859, 0.08799859, 0.08827116, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000292173802 * H N < bin N 0.10898700 0.10956077 0.08827116 :=
  step p10_4 hn he (a:=0.000000180698963) ((bound10_3 hn he).le)
    (by norm_num [credit,volume,slack,p10_4,Article169.Next75A19.mass,ordinary])

private def p10_5 : Panel := by
  refine ⟨0.08827116, 0.08827116, 0.08856851, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000425216774 * H N < bin N 0.10898700 0.10956077 0.08856851 :=
  step p10_5 hn he (a:=0.000000292173802) ((bound10_4 hn he).le)
    (by norm_num [credit,volume,slack,p10_5,Article169.Next75A19.mass,ordinary])

private def p10_6 : Panel := by
  refine ⟨0.08856851, 0.08856851, 0.08891542, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000580671313 * H N < bin N 0.10898700 0.10956077 0.08891542 :=
  step p10_6 hn he (a:=0.000000425216774) ((bound10_5 hn he).le)
    (by norm_num [credit,volume,slack,p10_6,Article169.Next75A19.mass,ordinary])

private def p10_7 : Panel := by
  refine ⟨0.08891542, 0.08891542, 0.08932428, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000743235930 * H N < bin N 0.10898700 0.10956077 0.08932428 :=
  step p10_7 hn he (a:=0.000000580671313) ((bound10_6 hn he).le)
    (by norm_num [credit,volume,slack,p10_7,Article169.Next75A19.mass,ordinary])

private def p10_8 : Panel := by
  refine ⟨0.08877295, 0.08932428, 0.08974553, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000876239647 * H N < bin N 0.10898700 0.10956077 0.08974553 :=
  step p10_8 hn he (a:=0.000000743235930) ((bound10_7 hn he).le)
    (by norm_num [credit,volume,slack,p10_8,Article169.Next75A19.mass,ordinary])

private def p10_9 : Panel := by
  refine ⟨0.08854993, 0.08974553, 0.09019156, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000982969430 * H N < bin N 0.10898700 0.10956077 0.09019156 :=
  step p10_9 hn he (a:=0.000000876239647) ((bound10_8 hn he).le)
    (by norm_num [credit,volume,slack,p10_9,Article169.Next75A19.mass,ordinary])

private def p10_10 : Panel := by
  refine ⟨0.08830214, 0.09019156, 0.09068714, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001065745476 * H N < bin N 0.10898700 0.10956077 0.09068714 :=
  step p10_10 hn he (a:=0.000000982969430) ((bound10_9 hn he).le)
    (by norm_num [credit,volume,slack,p10_10,Article169.Next75A19.mass,ordinary])

private def p10_11 : Panel := by
  refine ⟨0.08802337, 0.09068714, 0.09124468, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001122310554 * H N < bin N 0.10898700 0.10956077 0.09124468 :=
  step p10_11 hn he (a:=0.000001065745476) ((bound10_10 hn he).le)
    (by norm_num [credit,volume,slack,p10_11,Article169.Next75A19.mass,ordinary])

private def p10_12 : Panel := by
  refine ⟨0.08769505, 0.09124468, 0.09190133, 0.10898700, 0.10956077, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001152049461 * H N < bin N 0.10898700 0.10956077 0.09190133 :=
  step p10_12 hn he (a:=0.000001122310554) ((bound10_11 hn he).le)
    (by norm_num [credit,volume,slack,p10_12,Article169.Next75A19.mass,ordinary])

private theorem band10 (hn : threshold ≤ N) (he : Even N) :
    0.000023535450960 * H N < tally N 0.10956077 :=
  sweep p10_12 hn (a:=0.000022383401499) ((band9 hn he).le) (bound10_12 hn he) (by norm_num)

private def p11_1 : Panel := by
  refine ⟨0.08723268, 0.08723268, 0.08744431, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000024491063 * H N < bin N 0.10956077 0.11018652 0.08744431 :=
  step p11_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p11_1,Article169.Next75A19.mass,ordinary])

private def p11_2 : Panel := by
  refine ⟨0.08744431, 0.08744431, 0.08766707, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000072696929 * H N < bin N 0.10956077 0.11018652 0.08766707 :=
  step p11_2 hn he (a:=0.000000024491063) ((bound11_1 hn he).le)
    (by norm_num [credit,volume,slack,p11_2,Article169.Next75A19.mass,ordinary])

private def p11_3 : Panel := by
  refine ⟨0.08766707, 0.08766707, 0.08790097, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000142553603 * H N < bin N 0.10956077 0.11018652 0.08790097 :=
  step p11_3 hn he (a:=0.000000072696929) ((bound11_2 hn he).le)
    (by norm_num [credit,volume,slack,p11_3,Article169.Next75A19.mass,ordinary])

private def p11_4 : Panel := by
  refine ⟨0.08790097, 0.08790097, 0.08814601, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000230571631 * H N < bin N 0.10956077 0.11018652 0.08814601 :=
  step p11_4 hn he (a:=0.000000142553603) ((bound11_3 hn he).le)
    (by norm_num [credit,volume,slack,p11_4,Article169.Next75A19.mass,ordinary])

private def p11_5 : Panel := by
  refine ⟨0.08814601, 0.08814601, 0.08841333, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000335675455 * H N < bin N 0.10956077 0.11018652 0.08841333 :=
  step p11_5 hn he (a:=0.000000230571631) ((bound11_4 hn he).le)
    (by norm_num [credit,volume,slack,p11_5,Article169.Next75A19.mass,ordinary])

private def p11_6 : Panel := by
  refine ⟨0.08841333, 0.08841333, 0.08872520, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000458555406 * H N < bin N 0.10956077 0.11018652 0.08872520 :=
  step p11_6 hn he (a:=0.000000335675455) ((bound11_5 hn he).le)
    (by norm_num [credit,volume,slack,p11_6,Article169.Next75A19.mass,ordinary])

private def p11_7 : Panel := by
  refine ⟨0.08872520, 0.08872520, 0.08909276, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000587147460 * H N < bin N 0.10956077 0.11018652 0.08909276 :=
  step p11_7 hn he (a:=0.000000458555406) ((bound11_6 hn he).le)
    (by norm_num [credit,volume,slack,p11_7,Article169.Next75A19.mass,ordinary])

private def p11_8 : Panel := by
  refine ⟨0.08859711, 0.08909276, 0.08947145, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000692399312 * H N < bin N 0.10956077 0.11018652 0.08947145 :=
  step p11_8 hn he (a:=0.000000587147460) ((bound11_7 hn he).le)
    (by norm_num [credit,volume,slack,p11_8,Article169.Next75A19.mass,ordinary])

private def p11_9 : Panel := by
  refine ⟨0.08839662, 0.08947145, 0.08987243, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000776895580 * H N < bin N 0.10956077 0.11018652 0.08987243 :=
  step p11_9 hn he (a:=0.000000692399312) ((bound11_8 hn he).le)
    (by norm_num [credit,volume,slack,p11_9,Article169.Next75A19.mass,ordinary])

private def p11_10 : Panel := by
  refine ⟨0.08817386, 0.08987243, 0.09031795, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_10 (hn : threshold ≤ N) (he : Even N) :
    0.000000842456460 * H N < bin N 0.10956077 0.11018652 0.09031795 :=
  step p11_10 hn he (a:=0.000000776895580) ((bound11_9 hn he).le)
    (by norm_num [credit,volume,slack,p11_10,Article169.Next75A19.mass,ordinary])

private def p11_11 : Panel := by
  refine ⟨0.08792325, 0.09031795, 0.09081917, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_11 (hn : threshold ≤ N) (he : Even N) :
    0.000000887281201 * H N < bin N 0.10956077 0.11018652 0.09081917 :=
  step p11_11 hn he (a:=0.000000842456460) ((bound11_10 hn he).le)
    (by norm_num [credit,volume,slack,p11_11,Article169.Next75A19.mass,ordinary])

private def p11_12 : Panel := by
  refine ⟨0.08762809, 0.09081917, 0.09140949, 0.10956077, 0.11018652, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11_12 (hn : threshold ≤ N) (he : Even N) :
    0.000000910864382 * H N < bin N 0.10956077 0.11018652 0.09140949 :=
  step p11_12 hn he (a:=0.000000887281201) ((bound11_11 hn he).le)
    (by norm_num [credit,volume,slack,p11_12,Article169.Next75A19.mass,ordinary])

private theorem band11 (hn : threshold ≤ N) (he : Even N) :
    0.000024446315342 * H N < tally N 0.11018652 :=
  sweep p11_12 hn (a:=0.000023535450960) ((band10 hn he).le) (bound11_12 hn he) (by norm_num)

private def p12_1 : Panel := by
  refine ⟨0.08720757, 0.08720757, 0.08739268, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000018173622 * H N < bin N 0.11018652 0.11088426 0.08739268 :=
  step p12_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p12_1,Article169.Next75A19.mass,ordinary])

private def p12_2 : Panel := by
  refine ⟨0.08739268, 0.08739268, 0.08758753, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000053969399 * H N < bin N 0.11018652 0.11088426 0.08758753 :=
  step p12_2 hn he (a:=0.000000018173622) ((bound12_1 hn he).le)
    (by norm_num [credit,volume,slack,p12_2,Article169.Next75A19.mass,ordinary])

private def p12_3 : Panel := by
  refine ⟨0.08758753, 0.08758753, 0.08779213, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000105873374 * H N < bin N 0.11018652 0.11088426 0.08779213 :=
  step p12_3 hn he (a:=0.000000053969399) ((bound12_2 hn he).le)
    (by norm_num [credit,volume,slack,p12_3,Article169.Next75A19.mass,ordinary])

private def p12_4 : Panel := by
  refine ⟨0.08779213, 0.08779213, 0.08800646, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000171304620 * H N < bin N 0.11018652 0.11088426 0.08800646 :=
  step p12_4 hn he (a:=0.000000105873374) ((bound12_3 hn he).le)
    (by norm_num [credit,volume,slack,p12_4,Article169.Next75A19.mass,ordinary])

private def p12_5 : Panel := by
  refine ⟨0.08800646, 0.08800646, 0.08824029, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000249487492 * H N < bin N 0.11018652 0.11088426 0.08824029 :=
  step p12_5 hn he (a:=0.000000171304620) ((bound12_4 hn he).le)
    (by norm_num [credit,volume,slack,p12_5,Article169.Next75A19.mass,ordinary])

private def p12_6 : Panel := by
  refine ⟨0.08824029, 0.08824029, 0.08851308, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000340953334 * H N < bin N 0.11018652 0.11088426 0.08851308 :=
  step p12_6 hn he (a:=0.000000249487492) ((bound12_5 hn he).le)
    (by norm_num [credit,volume,slack,p12_6,Article169.Next75A19.mass,ordinary])

private def p12_7 : Panel := by
  refine ⟨0.08851308, 0.08851308, 0.08883459, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000436754283 * H N < bin N 0.11018652 0.11088426 0.08883459 :=
  step p12_7 hn he (a:=0.000000340953334) ((bound12_6 hn he).le)
    (by norm_num [credit,volume,slack,p12_7,Article169.Next75A19.mass,ordinary])

private def p12_8 : Panel := by
  refine ⟨0.08840105, 0.08883459, 0.08916584, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000515206151 * H N < bin N 0.11018652 0.11088426 0.08916584 :=
  step p12_8 hn he (a:=0.000000436754283) ((bound12_7 hn he).le)
    (by norm_num [credit,volume,slack,p12_8,Article169.Next75A19.mass,ordinary])

private def p12_9 : Panel := by
  refine ⟨0.08822568, 0.08916584, 0.08951658, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000578214932 * H N < bin N 0.11018652 0.11088426 0.08951658 :=
  step p12_9 hn he (a:=0.000000515206151) ((bound12_8 hn he).le)
    (by norm_num [credit,volume,slack,p12_9,Article169.Next75A19.mass,ordinary])

private def p12_10 : Panel := by
  refine ⟨0.08803082, 0.08951658, 0.08990629, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_10 (hn : threshold ≤ N) (he : Even N) :
    0.000000627129905 * H N < bin N 0.11018652 0.11088426 0.08990629 :=
  step p12_10 hn he (a:=0.000000578214932) ((bound12_9 hn he).le)
    (by norm_num [credit,volume,slack,p12_10,Article169.Next75A19.mass,ordinary])

private def p12_11 : Panel := by
  refine ⟨0.08781161, 0.08990629, 0.09034471, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_11 (hn : threshold ≤ N) (he : Even N) :
    0.000000660593573 * H N < bin N 0.11018652 0.11088426 0.09034471 :=
  step p12_11 hn he (a:=0.000000627129905) ((bound12_10 hn he).le)
    (by norm_num [credit,volume,slack,p12_11,Article169.Next75A19.mass,ordinary])

private def p12_12 : Panel := by
  refine ⟨0.08755343, 0.09034471, 0.09086107, 0.11018652, 0.11088426, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12_12 (hn : threshold ≤ N) (he : Even N) :
    0.000000678214359 * H N < bin N 0.11018652 0.11088426 0.09086107 :=
  step p12_12 hn he (a:=0.000000660593573) ((bound12_11 hn he).le)
    (by norm_num [credit,volume,slack,p12_12,Article169.Next75A19.mass,ordinary])

private theorem band12 (hn : threshold ≤ N) (he : Even N) :
    0.000025124529701 * H N < tally N 0.11088426 :=
  sweep p12_12 hn (a:=0.000024446315342) ((band11 hn he).le) (bound12_12 hn he) (by norm_num)

private def p13_1 : Panel := by
  refine ⟨0.08717848, 0.08717848, 0.08733288, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000012132873 * H N < bin N 0.11088426 0.11169228 0.08733288 :=
  step p13_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p13_1,Article169.Next75A19.mass,ordinary])

private def p13_2 : Panel := by
  refine ⟨0.08733288, 0.08733288, 0.08749541, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000036054558 * H N < bin N 0.11088426 0.11169228 0.08749541 :=
  step p13_2 hn he (a:=0.000000012132873) ((bound13_1 hn he).le)
    (by norm_num [credit,volume,slack,p13_2,Article169.Next75A19.mass,ordinary])

private def p13_3 : Panel := by
  refine ⟨0.08749541, 0.08749541, 0.08766607, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000070766285 * H N < bin N 0.11088426 0.11169228 0.08766607 :=
  step p13_3 hn he (a:=0.000000036054558) ((bound13_2 hn he).le)
    (by norm_num [credit,volume,slack,p13_3,Article169.Next75A19.mass,ordinary])

private def p13_4 : Panel := by
  refine ⟨0.08766607, 0.08766607, 0.08784486, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000114558538 * H N < bin N 0.11088426 0.11169228 0.08784486 :=
  step p13_4 hn he (a:=0.000000070766285) ((bound13_3 hn he).le)
    (by norm_num [credit,volume,slack,p13_4,Article169.Next75A19.mass,ordinary])

private def p13_5 : Panel := by
  refine ⟨0.08784486, 0.08784486, 0.08803990, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000166919879 * H N < bin N 0.11088426 0.11169228 0.08803990 :=
  step p13_5 hn he (a:=0.000000114558538) ((bound13_4 hn he).le)
    (by norm_num [credit,volume,slack,p13_5,Article169.Next75A19.mass,ordinary])

private def p13_6 : Panel := by
  refine ⟨0.08803990, 0.08803990, 0.08826745, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000228231584 * H N < bin N 0.11088426 0.11169228 0.08826745 :=
  step p13_6 hn he (a:=0.000000166919879) ((bound13_5 hn he).le)
    (by norm_num [credit,volume,slack,p13_6,Article169.Next75A19.mass,ordinary])

private def p13_7 : Panel := by
  refine ⟨0.08826745, 0.08826745, 0.08853562, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000292512028 * H N < bin N 0.11088426 0.11169228 0.08853562 :=
  step p13_7 hn he (a:=0.000000228231584) ((bound13_6 hn he).le)
    (by norm_num [credit,volume,slack,p13_7,Article169.Next75A19.mass,ordinary])

private def p13_8 : Panel := by
  refine ⟨0.08817399, 0.08853562, 0.08881193, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000345185753 * H N < bin N 0.11088426 0.11169228 0.08881193 :=
  step p13_8 hn he (a:=0.000000292512028) ((bound13_7 hn he).le)
    (by norm_num [credit,volume,slack,p13_8,Article169.Next75A19.mass,ordinary])

private def p13_9 : Panel := by
  refine ⟨0.08802771, 0.08881193, 0.08910449, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000387513226 * H N < bin N 0.11088426 0.11169228 0.08910449 :=
  step p13_9 hn he (a:=0.000000345185753) ((bound13_8 hn he).le)
    (by norm_num [credit,volume,slack,p13_9,Article169.Next75A19.mass,ordinary])

private def p13_10 : Panel := by
  refine ⟨0.08786518, 0.08910449, 0.08942955, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_10 (hn : threshold ≤ N) (he : Even N) :
    0.000000420393589 * H N < bin N 0.11088426 0.11169228 0.08942955 :=
  step p13_10 hn he (a:=0.000000387513226) ((bound13_9 hn he).le)
    (by norm_num [credit,volume,slack,p13_10,Article169.Next75A19.mass,ordinary])

private def p13_11 : Panel := by
  refine ⟨0.08768233, 0.08942955, 0.08979525, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_11 (hn : threshold ≤ N) (he : Even N) :
    0.000000442905724 * H N < bin N 0.11088426 0.11169228 0.08979525 :=
  step p13_11 hn he (a:=0.000000420393589) ((bound13_10 hn he).le)
    (by norm_num [credit,volume,slack,p13_11,Article169.Next75A19.mass,ordinary])

private def p13_12 : Panel := by
  refine ⟨0.08746698, 0.08979525, 0.09022596, 0.11088426, 0.11169228, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13_12 (hn : threshold ≤ N) (he : Even N) :
    0.000000454772284 * H N < bin N 0.11088426 0.11169228 0.09022596 :=
  step p13_12 hn he (a:=0.000000442905724) ((bound13_11 hn he).le)
    (by norm_num [credit,volume,slack,p13_12,Article169.Next75A19.mass,ordinary])

private theorem band13 (hn : threshold ≤ N) (he : Even N) :
    0.000025579301985 * H N < tally N 0.11169228 :=
  sweep p13_12 hn (a:=0.000025124529701) ((band12 hn he).le) (bound13_12 hn he) (by norm_num)

private def p14_1 : Panel := by
  refine ⟨0.08714196, 0.08714196, 0.08725782, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000006377319 * H N < bin N 0.11169228 0.11270659 0.08725782 :=
  step p14_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p14_1,Article169.Next75A19.mass,ordinary])

private def p14_2 : Panel := by
  refine ⟨0.08725782, 0.08725782, 0.08737978, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000018974964 * H N < bin N 0.11169228 0.11270659 0.08737978 :=
  step p14_2 hn he (a:=0.000000006377319) ((bound14_1 hn he).le)
    (by norm_num [credit,volume,slack,p14_2,Article169.Next75A19.mass,ordinary])

private def p14_3 : Panel := by
  refine ⟨0.08737978, 0.08737978, 0.08750784, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000037275886 * H N < bin N 0.11169228 0.11270659 0.08750784 :=
  step p14_3 hn he (a:=0.000000018974964) ((bound14_2 hn he).le)
    (by norm_num [credit,volume,slack,p14_3,Article169.Next75A19.mass,ordinary])

private def p14_4 : Panel := by
  refine ⟨0.08750784, 0.08750784, 0.08764200, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000060387524 * H N < bin N 0.11169228 0.11270659 0.08764200 :=
  step p14_4 hn he (a:=0.000000037275886) ((bound14_3 hn he).le)
    (by norm_num [credit,volume,slack,p14_4,Article169.Next75A19.mass,ordinary])

private def p14_5 : Panel := by
  refine ⟨0.08764200, 0.08764200, 0.08778835, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000088049437 * H N < bin N 0.11169228 0.11270659 0.08778835 :=
  step p14_5 hn he (a:=0.000000060387524) ((bound14_4 hn he).le)
    (by norm_num [credit,volume,slack,p14_5,Article169.Next75A19.mass,ordinary])

private def p14_6 : Panel := by
  refine ⟨0.08778835, 0.08778835, 0.08795909, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000120477423 * H N < bin N 0.11169228 0.11270659 0.08795909 :=
  step p14_6 hn he (a:=0.000000088049437) ((bound14_5 hn he).le)
    (by norm_num [credit,volume,slack,p14_6,Article169.Next75A19.mass,ordinary])

private def p14_7 : Panel := by
  refine ⟨0.08795909, 0.08795909, 0.08816033, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000154529998 * H N < bin N 0.11169228 0.11270659 0.08816033 :=
  step p14_7 hn he (a:=0.000000120477423) ((bound14_6 hn he).le)
    (by norm_num [credit,volume,slack,p14_7,Article169.Next75A19.mass,ordinary])

private def p14_8 : Panel := by
  refine ⟨0.08788897, 0.08816033, 0.08836766, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000182454084 * H N < bin N 0.11169228 0.11270659 0.08836766 :=
  step p14_8 hn he (a:=0.000000154529998) ((bound14_7 hn he).le)
    (by norm_num [credit,volume,slack,p14_8,Article169.Next75A19.mass,ordinary])

private def p14_9 : Panel := by
  refine ⟨0.08777921, 0.08836766, 0.08858719, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000204910648 * H N < bin N 0.11169228 0.11270659 0.08858719 :=
  step p14_9 hn he (a:=0.000000182454084) ((bound14_8 hn he).le)
    (by norm_num [credit,volume,slack,p14_9,Article169.Next75A19.mass,ordinary])

private def p14_10 : Panel := by
  refine ⟨0.08765725, 0.08858719, 0.08883111, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_10 (hn : threshold ≤ N) (he : Even N) :
    0.000000222370486 * H N < bin N 0.11169228 0.11270659 0.08883111 :=
  step p14_10 hn he (a:=0.000000204910648) ((bound14_9 hn he).le)
    (by norm_num [credit,volume,slack,p14_10,Article169.Next75A19.mass,ordinary])

private def p14_11 : Panel := by
  refine ⟨0.08752004, 0.08883111, 0.08910552, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_11 (hn : threshold ≤ N) (he : Even N) :
    0.000000234337137 * H N < bin N 0.11169228 0.11270659 0.08910552 :=
  step p14_11 hn he (a:=0.000000222370486) ((bound14_10 hn he).le)
    (by norm_num [credit,volume,slack,p14_11,Article169.Next75A19.mass,ordinary])

private def p14_12 : Panel := by
  refine ⟨0.08735844, 0.08910552, 0.08942872, 0.11169228, 0.11270659, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14_12 (hn : threshold ≤ N) (he : Even N) :
    0.000000240653774 * H N < bin N 0.11169228 0.11270659 0.08942872 :=
  step p14_12 hn he (a:=0.000000234337137) ((bound14_11 hn he).le)
    (by norm_num [credit,volume,slack,p14_12,Article169.Next75A19.mass,ordinary])

private theorem band14 (hn : threshold ≤ N) (he : Even N) :
    0.000025819955759 * H N < tally N 0.11270659 :=
  sweep p14_12 hn (a:=0.000025579301985) ((band13 hn he).le) (bound14_12 hn he) (by norm_num)

private def p15_1 : Panel := by
  refine ⟨0.08706660, 0.08706660, 0.08710291, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000003735 * H N < bin N 0.11270659 0.11480000 0.08710291 :=
  step p15_1 hn he (a:=0) (zero_bin N _ _ _)
    (by norm_num [credit,volume,slack,p15_1,Article169.Next75A19.mass,ordinary])

private def p15_2 : Panel := by
  refine ⟨0.08710291, 0.08710291, 0.08714113, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_2 (hn : threshold ≤ N) (he : Even N) :
    0.00000000114113 * H N < bin N 0.11270659 0.11480000 0.08714113 :=
  step p15_2 hn he (a:=0.0000000003735) ((bound15_1 hn he).le)
    (by norm_num [credit,volume,slack,p15_2,Article169.Next75A19.mass,ordinary])

private def p15_3 : Panel := by
  refine ⟨0.08714113, 0.08714113, 0.08718127, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000002272134 * H N < bin N 0.11270659 0.11480000 0.08718127 :=
  step p15_3 hn he (a:=0.00000000114113) ((bound15_2 hn he).le)
    (by norm_num [credit,volume,slack,p15_3,Article169.Next75A19.mass,ordinary])

private def p15_4 : Panel := by
  refine ⟨0.08718127, 0.08718127, 0.08722332, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000003711615 * H N < bin N 0.11270659 0.11480000 0.08722332 :=
  step p15_4 hn he (a:=0.000000002272134) ((bound15_3 hn he).le)
    (by norm_num [credit,volume,slack,p15_4,Article169.Next75A19.mass,ordinary])

private def p15_5 : Panel := by
  refine ⟨0.08722332, 0.08722332, 0.08726918, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000005444933 * H N < bin N 0.11270659 0.11480000 0.08726918 :=
  step p15_5 hn he (a:=0.000000003711615) ((bound15_4 hn he).le)
    (by norm_num [credit,volume,slack,p15_5,Article169.Next75A19.mass,ordinary])

private def p15_6 : Panel := by
  refine ⟨0.08726918, 0.08726918, 0.08732270, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000007490472 * H N < bin N 0.11270659 0.11480000 0.08732270 :=
  step p15_6 hn he (a:=0.000000005444933) ((bound15_5 hn he).le)
    (by norm_num [credit,volume,slack,p15_6,Article169.Next75A19.mass,ordinary])

private def p15_7 : Panel := by
  refine ⟨0.08732270, 0.08732270, 0.08738577, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000009653039 * H N < bin N 0.11270659 0.11480000 0.08738577 :=
  step p15_7 hn he (a:=0.000000007490472) ((bound15_6 hn he).le)
    (by norm_num [credit,volume,slack,p15_7,Article169.Next75A19.mass,ordinary])

private def p15_8 : Panel := by
  refine ⟨0.08730072, 0.08738577, 0.08745075, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000011427818 * H N < bin N 0.11270659 0.11480000 0.08745075 :=
  step p15_8 hn he (a:=0.000000009653039) ((bound15_7 hn he).le)
    (by norm_num [credit,volume,slack,p15_8,Article169.Next75A19.mass,ordinary])

private def p15_9 : Panel := by
  refine ⟨0.08726632, 0.08745075, 0.08751955, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000012854760 * H N < bin N 0.11270659 0.11480000 0.08751955 :=
  step p15_9 hn he (a:=0.000000011427818) ((bound15_8 hn he).le)
    (by norm_num [credit,volume,slack,p15_9,Article169.Next75A19.mass,ordinary])

private def p15_10 : Panel := by
  refine ⟨0.08722810, 0.08751955, 0.08759600, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_10 (hn : threshold ≤ N) (he : Even N) :
    0.000000013963601 * H N < bin N 0.11270659 0.11480000 0.08759600 :=
  step p15_10 hn he (a:=0.000000012854760) ((bound15_9 hn he).le)
    (by norm_num [credit,volume,slack,p15_10,Article169.Next75A19.mass,ordinary])

private def p15_11 : Panel := by
  refine ⟨0.08718510, 0.08759600, 0.08768200, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_11 (hn : threshold ≤ N) (he : Even N) :
    0.000000014720609 * H N < bin N 0.11270659 0.11480000 0.08768200 :=
  step p15_11 hn he (a:=0.000000013963601) ((bound15_10 hn he).le)
    (by norm_num [credit,volume,slack,p15_11,Article169.Next75A19.mass,ordinary])

private def p15_12 : Panel := by
  refine ⟨0.08711670, 0.08768200, 0.08778330, 0.11270659, 0.11480000, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15_12 (hn : threshold ≤ N) (he : Even N) :
    0.000000015096664 * H N < bin N 0.11270659 0.11480000 0.08778330 :=
  step p15_12 hn he (a:=0.000000014720609) ((bound15_11 hn he).le)
    (by norm_num [credit,volume,slack,p15_12,Article169.Next75A19.mass,ordinary])

private theorem band15 (hn : threshold ≤ N) (he : Even N) :
    0.000025835052423 * H N < tally N 0.11480000 :=
  sweep p15_12 hn (a:=0.000025819955759) ((band14 hn he).le) (bound15_12 hn he) (by norm_num)

theorem lower_paid (hn : threshold ≤ N) (he : Even N) :
    0.000025835052423 * H N < Mix97.paid N :=
  (band15 hn he).trans_le (A100N20.tally_le hn (by norm_num [Range52.edge,Tables.edges,List.getD]))

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.000025835052423 * H N < Mix97.paid N + A98N20.gain N := by
  refine (lower_paid hn he).trans_le (le_add_of_nonneg_right ?_)
  exact sum_nonneg fun _ _ ↦ by unfold A98N20.residual; split_ifs <;> positivity

theorem saved (hn : threshold ≤ N) (he : Even N) :
    0.0000033366754038333333 * H N + A98N20.gain N / 6 < Score99.savedCredit N := by
  linarith only [lower_paid hn he,A100N20.bridge hn he,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76686220448454031460268 * H N + A98N20.gain N / 6 < (D12 N:ℝ) := by
  linarith only [saved hn he,Score99.chen hn he]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76686220448454031460268 * H N < (D12 N:ℝ) := by
  have hg : 0 ≤ A98N20.gain N :=
    sum_nonneg fun _ _ ↦ by unfold A98N20.residual; split_ifs <;> positivity
  linarith only [chen hn he,hg]

#print axioms bin_lower
#print axioms lower_paid
#print axioms joint
#print axioms saved
#print axioms chen
#print axioms d12

end Article169.A101N20
