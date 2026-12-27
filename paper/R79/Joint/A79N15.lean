import Nodes78

/-! Root discrepancy on the actual lower sieve support. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
open scoped Classical
namespace Article169.A79N15
open Finset Real Sift Charge55 Filter Kernel53 Ideal53 Ux17 R70A12
open GoldbachBelowTwo GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.R70A12.pre_bound from R70A12
open private Article169.A78N17.level_eq Article169.A78N17.root_factor from A78N17
open A78N17 (radius plus00)
attribute [local irreducible] Mertens52.eps Mertens52.start
variable {N q p : ℕ}

def weight (N : ℕ) := Kernel53.coeff false N ordinary (radius N)
def smooth (N : ℕ) := Wider51.slice N \ marked N
def active (N : ℕ) := (modulus (small N ordinary)).divisors.filter (fun q ↦ weight N q ≠ 0)
def smoothErr (N : ℕ) := ∑ q ∈ smooth N, |Ux17.E N q|
def activeErr (N : ℕ) := ∑ q ∈ active N, |Ux17.E N q|
def weightedErr (N : ℕ) := ∑ q ∈ active N, |weight N q * Ux17.E N q|
def signed (N : ℕ) := ∑ q ∈ active N, weight N q * Ux17.E N q
def centerTerm (N : ℕ) := T04.beta false N ordinary (radius N) * Ux17.E N 1

theorem smooth_iff : q ∈ smooth N ↔ q ∈ Wider51.slice N ∧ q ∣ modulus (small N ordinary) := by
  simp [smooth,marked]
  tauto

theorem modulus_squarefree (N : ℕ) : Squarefree (modulus (small N ordinary)) := by
  have h := Nat.squarefree_prod_primeFactors (modulus (small N ordinary))
  rw [show (modulus (small N ordinary)).primeFactors = small N ordinary from
    Nat.primeFactors_prod (Sift.is_prime N ordinary)] at h
  exact h

theorem smooth_support (h : q ∈ smooth N) :
    Squarefree q ∧ q.primeFactors ⊆ small N ordinary := by
  have hd := (smooth_iff.mp h).2
  refine ⟨(modulus_squarefree N).squarefree_of_dvd hd,?_⟩
  have ht := Nat.primeFactors_mono hd (modulus_squarefree N).ne_zero
  rw [show (modulus (small N ordinary)).primeFactors = small N ordinary from
    Nat.primeFactors_prod (Sift.is_prime N ordinary)] at ht
  exact ht

theorem active_sub (hn : threshold ≤ N) : active N ⊆ smooth N := by
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hb : T04.width N ordinary (radius N) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have h0 : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    change T17.pre N ordinary * Kernel53.level N ordinary (radius N) ≤ _
    rw [Article169.A78N17.level_eq hn,radius]
    refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
    rw [← rpow_add h0]
    norm_num
  intro q hq
  obtain ⟨hp, hw⟩ := mem_filter.mp hq
  have hd := (Nat.mem_divisors.mp hp).1
  have hpc : (modulus (small N ordinary)).Coprime N :=
    (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
  have hle := (T17.coeff_bounds (D := radius N) hn ho false hp).2 hw
  exact smooth_iff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp,
    Nat.le_floor (hle.le.trans hb)⟩,Nat.Coprime.of_dvd_left hd hpc⟩,hd⟩

theorem active_iff (hn : threshold ≤ N) :
    q ∈ active N ↔ q ∈ smooth N ∧ weight N q ≠ 0 := by
  refine ⟨fun h ↦ ⟨active_sub hn h,(mem_filter.mp h).2⟩,fun h ↦ ?_⟩
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(smooth_iff.mp h.1).2,(modulus_squarefree N).ne_zero⟩,h.2⟩


theorem smooth_iff_factors :
    q ∈ smooth N ↔ q ∈ Wider51.slice N ∧ Squarefree q ∧ q.primeFactors ⊆ small N ordinary := by
  refine ⟨fun h ↦ ⟨(smooth_iff.mp h).1,smooth_support h⟩,fun h ↦ smooth_iff.mpr ⟨h.1,?_⟩⟩
  have hq : modulus q.primeFactors = q := Nat.prod_primeFactors_of_squarefree h.2.1
  exact hq ▸ (prod_dvd_prod_of_subset q.primeFactors (small N ordinary) (fun a ↦ a) h.2.2)

theorem active_support (hn : threshold ≤ N) (h : q ∈ active N) :
    Squarefree q ∧ ∀ p ∈ q.primeFactors, p.Prime ∧ ¬ p ∣ N ∧ (p:ℝ) < (N:ℝ)^ordinary := by
  obtain ⟨hs,hp⟩ := smooth_support (active_sub hn h)
  exact ⟨hs,fun p hx ↦ ⟨Sift.is_prime N ordinary p (hp hx),(mem_filter.mp (hp hx)).2.2,
    S10.small_lt_z hn (hp hx)⟩⟩

theorem signed_exact (N : ℕ) :
    test false N 1 ordinary (radius N) (realAP N) =
      Kernel53.factor false N ordinary (radius N) * (T09.X N * Q11.density (small N ordinary)) +
        centerTerm N + signed N := by
  have hs : Ideal53.separated N 1 ordinary := fun _ _ ↦ Nat.coprime_one_left _
  have h := Ux17.test_eq hs false (radius N)
  simp only [Nat.lcm_one_left] at h
  have hw : signed N = ∑ q ∈ (modulus (small N ordinary)).divisors, weight N q * Ux17.E N q := by
    refine sum_subset (filter_subset _ _) fun q hq h ↦ ?_
    rw [show weight N q = 0 from not_ne_iff.mp (fun ne ↦ h (mem_filter.mpr ⟨hq,ne⟩)),zero_mul]
  rw [hw,weight,centerTerm]
  rw [Ux17.center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  unfold Ux17.E at *
  linarith only [h]

/-- The presieved primes have no further condition. The other factors
must pass every lower Rosser test in descending order. -/
def rosser (N q : ℕ) := DMinus (radius N) (q.primeFactors.filter fun p ↦ ¬p < Mertens52.start)

private theorem split_unique {S T : Finset ℕ}
    (hs : S ⊆ (small N ordinary).filter fun p ↦ p < Mertens52.start)
    (ht : T ⊆ (small N ordinary).filter fun p ↦ ¬p < Mertens52.start)
    (h : (∏ p ∈ S ∪ T, p) = q) :
    S = q.primeFactors.filter (fun p ↦ p < Mertens52.start) ∧
    T = q.primeFactors.filter (fun p ↦ ¬p < Mertens52.start) := by
  have hf : q.primeFactors = S ∪ T := by
    rw [← h]
    refine Nat.primeFactors_prod fun p hp ↦ Sift.is_prime N ordinary p ?_
    exact (mem_union.mp hp).elim (fun h ↦ (mem_filter.mp (hs h)).1)
      (fun h ↦ (mem_filter.mp (ht h)).1)
  rw [hf]
  constructor
  · ext p
    rw [mem_filter,mem_union]
    exact ⟨fun h ↦ ⟨Or.inl h,(mem_filter.mp (hs h)).2⟩,fun h ↦
      h.1.resolve_right (fun h' ↦ (mem_filter.mp (ht h')).2 h.2)⟩
  · ext p
    rw [mem_filter,mem_union]
    exact ⟨fun h ↦ ⟨Or.inr h,(mem_filter.mp (ht h)).2⟩,fun h ↦
      h.1.resolve_left (fun h' ↦ h.2 (mem_filter.mp (hs h')).2)⟩

private theorem root_cutoff (hn : threshold ≤ N) :
    (Core53.z N ordinary)^2 ≤ radius N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  rw [Core53.z,radius,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  exact rpow_le_rpow_of_exponent_le hN (by norm_num [ordinary])

theorem weight_formula (hn : threshold ≤ N) (hq : q ∈ smooth N) :
    weight N q = if rosser N q then (-1:ℝ)^q.primeFactors.card else 0 := by
  obtain ⟨hsq,hsub⟩ := smooth_support hq
  let Q := (small N ordinary).filter fun p ↦ p < Mertens52.start
  let P := (small N ordinary).filter fun p ↦ ¬p < Mertens52.start
  let A := q.primeFactors.filter fun p ↦ p < Mertens52.start
  let B := q.primeFactors.filter fun p ↦ ¬p < Mertens52.start
  have ha : A ∈ Q.powerset := mem_powerset.mpr (filter_subset_filter _ hsub)
  have hb : B ∈ P.powerset := mem_powerset.mpr (filter_subset_filter _ hsub)
  have hu : A ∪ B = q.primeFactors := filter_union_filter_not_eq _ _
  have hd : Disjoint A B := disjoint_left.mpr fun _ h g ↦ (mem_filter.mp g).2 (mem_filter.mp h).2
  have he : (∏ p ∈ A ∪ B, p) = q := by rw [hu,Nat.prod_primeFactors_of_squarefree hsq]
  have hc : A.card + B.card = q.primeFactors.card := by rw [← card_union_of_disjoint hd,hu]
  rw [weight,Kernel53.coeff,ite_eq_right (by decide : ¬false = true),Article169.A78N17.level_eq hn,
    lamPreLowerGen,ite_eq_left (root_cutoff hn),riLam]
  rw [sum_eq_single_of_mem A ha]
  · by_cases hr : rosser N q
    · rw [ite_eq_left hr]
      have hb' : B ∈ P.powerset.filter (DMinus (radius N)) := mem_filter.mpr ⟨hb,hr⟩
      rw [sum_eq_single_of_mem B hb',ite_eq_left he,hc]
      intro t ht ht'
      exact ite_eq_right (fun e ↦ ht' (split_unique (mem_powerset.mp ha)
        (mem_powerset.mp (mem_filter.mp ht).1) e).2)
    · rw [ite_eq_right hr]
      refine sum_eq_zero fun t ht ↦ ite_eq_right fun e ↦ ?_
      have ht' : t = B := (split_unique (mem_powerset.mp ha)
        (mem_powerset.mp (mem_filter.mp ht).1) e).2
      exact hr (show DMinus (radius N) B by rw [← ht']; exact (mem_filter.mp ht).2)
  · intro s hs hs'
    refine sum_eq_zero fun t ht ↦ ite_eq_right fun e ↦ ?_
    exact hs' (split_unique (mem_powerset.mp hs) (mem_powerset.mp (mem_filter.mp ht).1) e).1

theorem active_iff_rosser (hn : threshold ≤ N) :
    q ∈ active N ↔ q ∈ Wider51.slice N ∧ Squarefree q ∧
      q.primeFactors ⊆ small N ordinary ∧ rosser N q := by
  rw [active_iff hn]
  constructor
  · rintro ⟨hs,hw⟩
    obtain ⟨hl,hf,hp⟩ := smooth_iff_factors.mp hs
    refine ⟨hl,hf,hp,?_⟩
    by_contra h
    exact hw ((weight_formula hn hs).trans (ite_eq_right h))
  · rintro ⟨hl,hf,hp,hr⟩
    have hs := smooth_iff_factors.mpr ⟨hl,hf,hp⟩
    exact ⟨hs,by rw [weight_formula hn hs,ite_eq_left hr]; exact pow_ne_zero _ (by norm_num)⟩

theorem active_parity (hn : threshold ≤ N) (h : q ∈ active N) :
    weight N q = (-1:ℝ)^q.primeFactors.card := by
  rw [weight_formula hn (active_sub hn h),ite_eq_left ((active_iff_rosser hn).mp h).2.2.2]

theorem active_one (hn : threshold ≤ N) : 1 ∈ active N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  rw [active_iff_rosser hn]
  exact ⟨hi,squarefree_one,by simp,by simp [rosser,DMinus,descPrimes,riCond]⟩

theorem exact_support (hn : threshold ≤ N) :
    active N = (Wider51.slice N).filter (fun q ↦ Squarefree q ∧
      q.primeFactors ⊆ small N ordinary ∧ rosser N q) := by
  ext q
  rw [mem_filter,active_iff_rosser hn]

theorem signed_parity (hn : threshold ≤ N) :
    signed N = ∑ q ∈ active N, (-1:ℝ)^q.primeFactors.card * Ux17.E N q :=
  sum_congr rfl fun _ h ↦ by rw [active_parity hn h]

theorem weighted_eq (hn : threshold ≤ N) : weightedErr N = activeErr N := by
  refine sum_congr rfl fun q h ↦ ?_
  rw [abs_mul,active_parity hn h,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem signed_le (hn : threshold ≤ N) : |signed N| ≤ activeErr N :=
  (abs_sum_le_sum_abs _ _).trans_eq (weighted_eq hn)

def omitted (N : ℕ) := ∑ q ∈ smooth N \ active N, |Ux17.E N q|

theorem uncharged_iff (hn : threshold ≤ N) :
    q ∈ smooth N \ active N ↔ q ∈ smooth N ∧ ¬rosser N q := by
  constructor
  · intro h
    obtain ⟨hs,ha⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hl,hf,hp⟩ := smooth_iff_factors.mp hs
    exact ⟨hs,fun hr ↦ ha ((active_iff_rosser hn).mpr ⟨hl,hf,hp,hr⟩)⟩
  · exact fun h ↦ Finset.mem_sdiff.mpr ⟨h.1,fun ha ↦ h.2 ((active_iff_rosser hn).mp ha).2.2.2⟩

theorem partition (hn : threshold ≤ N) :
    omitted N + activeErr N + markedErr N = totalErr N := by
  have hs : omitted N + activeErr N = smoothErr N := sum_sdiff (active_sub hn)
  rw [hs]
  exact sum_sdiff (show marked N ⊆ Wider51.slice N from filter_subset _ _)

theorem center_bound (hn : threshold ≤ N) (he : Even N) :
    |centerTerm N| ≤ (1/10^14) * activeErr N := by
  have hj : |Ux17.E N 1| ≤ activeErr N :=
    single_le_sum (f := fun q ↦ |Ux17.E N q|) (fun _ _ ↦ abs_nonneg _) (active_one hn)
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  rw [centerTerm,abs_mul]
  exact mul_le_mul hb hj (abs_nonneg _) (by norm_num)

theorem root_signed (hn : threshold ≤ N) (he : Even N) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) +
      centerTerm N + signed N ≤ Book52.sift N ordinary := by
  have hm := mul_le_mul_of_nonneg_right (Article169.A78N17.root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [hm,signed_exact N,Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]

theorem root_lower (hn : threshold ≤ N) (he : Even N) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) -
      1.00000000000001 * activeErr N ≤ Book52.sift N ordinary := by
  linarith only [root_signed hn he,(abs_le.mp (signed_le hn)).1,(abs_le.mp (center_bound hn he)).1]

#print axioms active_iff_rosser
#print axioms signed_exact
#print axioms root_lower

open private Article169.Next75A17.fee from Next75A17
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.price_loss Article169.Next75A17.together from Next75A17
open private Article169.A77N17.reserve Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr single_price)
set_option maxHeartbeats 30000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.623451302300778458411801056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 18 * (centerTerm N + signed N) - 14.8301887 * singleErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    A78N17.price00 hn he
  unfold cap Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, Article169.A77N17.reserve hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root_signed hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.Next75A17.price_loss N, Article169.Next75A17.together N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    65.064277384257460908 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 18 * (centerTerm N + signed N) - 14.8301887 * singleErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


def mainTerm (N : ℕ) :=
  65.064277384257460908 * (H N + 0.999999999999 * (H N / Real.log N))

def savings (N : ℕ) :=
  5.3207547 * Third58.refund N + 23.3207546 * plus00 N +
    28.8436751 * pairErr N + 25.6738637 * singleErr N

theorem savings_nn (N : ℕ) : 0 ≤ savings N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := A78N17.plus_nonneg N
  unfold savings
  positivity

theorem signed_budget (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + savings N + 18 * (centerTerm N + signed N) -
      40.5040524 * (singleErr N + (pairErr N + tripleErr N)) ≤ Budget64.S N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  unfold mainTerm savings
  linarith only [directional hn he,h',(le_max_right _ _).trans h]

theorem sieve_signed (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + Effective78.returned N + 18 * (centerTerm N + signed N) -
      40.504052400000405040524 * markedErr N ≤ Budget64.S N := by
  unfold Effective78.returned
  have h := signed_budget hn he
  unfold savings at h
  linarith only [h,A77N10.joint_error hn he,A77N10.partition N]

theorem sieve_active (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + Effective78.returned N - 18.00000000000018 * activeErr N -
      40.504052400000405040524 * markedErr N ≤ Budget64.S N := by
  linarith only [sieve_signed hn he,(abs_le.mp (signed_le hn)).1,(abs_le.mp (center_bound hn he)).1]

/-- This formulation displays precisely the unsigned allowance recovered
from the old total discrepancy. -/
theorem sieve_refund (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + Effective78.returned N + 18.00000000000018 * omitted N -
      18.00000000000018 * totalErr N - 22.504052400000225040524 * markedErr N ≤ Budget64.S N := by
  linarith only [sieve_active hn he,partition hn]

#print axioms signed_budget
#print axioms sieve_signed
#print axioms sieve_active
#print axioms sieve_refund

section Mixed
open Duo55 Scheme53
open Next75A17 (rows)
open private Article169.Next75A17.two from Next75A17
open private Article169.BE15.level_lt from Route56.E15
open private Article169.BG17.fits from Route57.G17
open private Article169.A77N10.sep_low Article169.A77N10.outside from A77N10
variable {t : Finset ℕ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

/-- The allowed residual modulus for a row is either its centre or a nonzero
coefficient of its actual upper/lower sieve, at the level for that row. -/
def support (isBase : Bool) (N : ℕ) (s : Finset (Finset ℕ)) (D : Finset ℕ → ℝ) (up : Finset ℕ → Bool) :=
  (A77N10.rest N).filter fun m ↦ Squarefree m ∧
    ∃ t ∈ s, ∃ q ∈ (modulus (small N ordinary)).divisors,
      m = modulus t * q ∧ (if isBase then q = 1 else Kernel53.coeff (up t) N ordinary (D t) q ≠ 0)

def keys (N : ℕ) := ((G19.late N).image fun q ↦ ({q} : Finset ℕ)) ∪
  (rows N ∪ (early N).powersetCard 3)

def rowLevel (N : ℕ) (t : Finset ℕ) : ℝ :=
  if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t

def polarity (t : Finset ℕ) := decide (t.card ≠ 2)
def markedTail (N : ℕ) := support false N (keys N) (rowLevel N) polarity
def markedBase (N : ℕ) := support true N (keys N) (rowLevel N) polarity
def tailErr (N : ℕ) := ∑ m ∈ markedTail N, |Ux17.E N m|
def baseErr (N : ℕ) := ∑ m ∈ markedBase N, |Ux17.E N m|
def live (N : ℕ) := markedTail N ∪ markedBase N
def liveErr (N : ℕ) := ∑ m ∈ live N, |Ux17.E N m|

private theorem include_support {isBase : Bool} {up : Finset ℕ → Bool} {l : List ℕ}
    (ht : t ∈ s) (he : t ∈ eligible N l) (hq : q ∈ (modulus (small N ordinary)).divisors)
    (hw : if isBase then q = 1 else Kernel53.coeff (up t) N ordinary (D t) q ≠ 0)
    (hm : modulus t * q ∈ A77N10.rest N) :
    modulus t * q ∈ support isBase N s D up := by
  have hd := (Nat.mem_divisors.mp hq).1
  refine mem_filter.mpr ⟨hm, Nat.squarefree_mul_iff.mpr ⟨T02.coprime_of_dvd he hd,
    S06.squarefree (mem_filter.mp (mem_filter.mp he).1).1,
    (modulus_squarefree N).squarefree_of_dvd hd⟩,t,ht,q,hq,rfl,hw⟩

/- Refine the injective charging proof of A77N10 on the image of the
actual rows, retaining the dependence of the coefficient on each row. -/
private theorem mixed_tail (hn : threshold ≤ N) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤
      (N:ℝ)^(0.4999:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      center (up t) N (modulus t) ordinary (D t)|) ≤ ∑ m ∈ support false N s D up, |Ux17.E N m| := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff (up x.1) N ordinary (D x.1) x.2
  let F := fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2
  let R := (s ×ˢ P).filter fun x => w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    rintro ⟨t,q⟩ hx ⟨u,r⟩ hy h
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show (t,q) ∈ R from hx)).1
    obtain ⟨hu',hr⟩ := mem_product.mp (mem_filter.mp (show (u,r) ∈ R from hy)).1
    obtain ⟨_,hm⟩ := hs t ht
    obtain ⟨_,hn'⟩ := hs u hu'
    have hd := (Nat.mem_divisors.mp hq).1
    have hd' := (Nat.mem_divisors.mp hr).1
    change Nat.lcm (modulus t) q = Nat.lcm (modulus u) r at h
    rw [(T02.coprime_of_dvd hm hd).lcm_eq_mul,(T02.coprime_of_dvd hn' hd').lcm_eq_mul] at h
    obtain ⟨rfl,rfl⟩ := (T02.modulus_mul_eq_iff hm hn' hd hd').mp h
    rfl
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image F ⊆ support false N s D up := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine include_support ht hte hq hw ?_
    refine mem_sdiff.mpr ⟨?_,Article169.A77N10.sep_low hte hq'⟩
    refine mem_filter.mpr ⟨?_,fun h ↦ Article169.A77N10.outside hte (hne t ht)
      (dvd_trans (dvd_mul_right _ _) h)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (hu t ht)
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * Ux17.E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨_,hte⟩ := hs t ht
      rw [test_eq (T02.eligible_separated hte)]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho (up x.1)
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

variable {B : ℝ}

private theorem mixed_base (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) (D : Finset ℕ → ℝ) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |Ux17.E N (modulus t)|) ≤ ∑ m ∈ support true N s D up, |Ux17.E N m| := by
  have hsub : s.image modulus ⊆ support true N s D up := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    have h1 : 1 ∈ (modulus (small N ordinary)).divisors :=
      Nat.mem_divisors.mpr ⟨one_dvd _,(modulus_squarefree N).ne_zero⟩
    rw [← mul_one (modulus t)]
    refine include_support ht he h1 (by simp) ?_
    rw [mul_one]
    refine mem_sdiff.mpr ⟨?_,by simpa only [mul_one] using Article169.A77N10.sep_low he (one_dvd _)⟩
    refine mem_filter.mpr ⟨?_,Article169.A77N10.outside he (hne t ht)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    exact hu t ht
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |Ux17.E N m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Bound the absolute corrections before summing, even for varying levels. -/
private theorem mixed_center (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |Ux17.center (up t) N (modulus t) ordinary (D t) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      B * ∑ m ∈ support true N s D up, |Ux17.E N m| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_base hne hs hu D up) hB)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

/-- The tail and the base give a single absolute error estimate for the ideal prices. -/
private theorem mixed_abs_sum (hn : threshold ≤ N)
    (hw : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ)) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (∑ m ∈ support false N s D up, |Ux17.E N m|) +
        B * ∑ m ∈ support true N s D up, |Ux17.E N m| := by
  refine le_trans ?_ (add_le_add (mixed_tail hn hne hs D hw up)
    (mixed_center hne hs hu up hB hb))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _


/-- No supported progression modulus is charged at more than one degree. -/
theorem live_joint_sharp (hn : threshold ≤ N) (he : Even N) :
    singleErr N + (pairErr N + tripleErr N) ≤ tailErr N + 0.00000000000001 * baseErr N := by
  let T := (early N).powersetCard 3
  let U := rows N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (rows N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := Article169.Next75A17.two hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [Article169.Next75A17.two h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
      exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [Article169.Next75A17.two h]; decide
    · rw [(mem_powersetCard.mp h).2]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have allInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
      (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_, ?_⟩
      · simpa [D,modulus] using R70A12.supported hn hq
      · rw [show modulus {q} = q by simp [modulus]]
        exact (Prime55.facts hn hq).2.2.2.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
    obtain ⟨hc,he',hu⟩ := info t h
    rw [show D t = BE07.radius N t by simp [D, nd t h]]
    refine ⟨hc,he',width_le hn hu,?_⟩
    have hl : 1 ≤ level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := mixed_abs_sum (s := A ∪ U) (D := D) hn (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,Article169.Next75A17.two ht],
        show D t = BE07.radius N t by simp [D,Article169.Next75A17.two ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · rfl

end Mixed

theorem live_joint (hn : threshold ≤ N) (he : Even N) :
    singleErr N + (pairErr N + tripleErr N) ≤ 1.00000000000001 * liveErr N := by
  have ht : tailErr N ≤ liveErr N :=
    sum_le_sum_of_subset_of_nonneg (show markedTail N ⊆ live N from subset_union_left)
      fun _ _ _ ↦ abs_nonneg _
  have hb : baseErr N ≤ liveErr N :=
    sum_le_sum_of_subset_of_nonneg (show markedBase N ⊆ live N from subset_union_right)
      fun _ _ _ ↦ abs_nonneg _
  linarith only [live_joint_sharp hn he,ht,hb]

#print axioms live_joint_sharp
#print axioms live_joint

/-- The two parts are disjoint. Marked moduli must come from one of
the actual rows, while root moduli divide the product of small primes. -/
theorem live_properties (h : q ∈ live N) :
    q ∈ A77N10.rest N ∧ Squarefree q := by
  rcases mem_union.mp h with ht|hb
  · exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩
  · exact ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.1⟩

theorem live_sub (N : ℕ) : live N ⊆ A77N10.rest N := fun _ h ↦ (live_properties h).1

theorem disjoint_support (hn : threshold ≤ N) : Disjoint (active N) (live N) := by
  refine disjoint_left.mpr fun q hq h ↦ ?_
  exact (Finset.mem_sdiff.mp (active_sub hn hq)).2 (Finset.mem_sdiff.mp (live_sub N h)).1

def sparse (N : ℕ) := active N ∪ live N
def sparseErr (N : ℕ) := ∑ m ∈ sparse N, |Ux17.E N m|
def dropped (N : ℕ) := ∑ m ∈ A77N10.rest N \ live N, |Ux17.E N m|

theorem sparse_support (hn : threshold ≤ N) (h : q ∈ sparse N) :
    q ∈ Wider51.slice N ∧ Squarefree q := by
  rcases mem_union.mp h with ha|hl
  · exact ⟨(smooth_iff.mp (active_sub hn ha)).1,(active_support hn ha).1⟩
  · exact ⟨(mem_filter.mp (Finset.mem_sdiff.mp (live_sub N hl)).1).1,(live_properties hl).2⟩

theorem sparse_split (hn : threshold ≤ N) :
    sparseErr N = activeErr N + liveErr N := sum_union (disjoint_support hn)

theorem live_split (N : ℕ) :
    dropped N + liveErr N + A77N10.windowErr N = markedErr N := by
  have h : dropped N + liveErr N = A77N10.restErr N := sum_sdiff (live_sub N)
  rw [h,A77N10.partition]

theorem sparse_partition (hn : threshold ≤ N) :
    sparseErr N + omitted N + dropped N + A77N10.windowErr N = totalErr N := by
  linarith only [live_split N,partition hn,sparse_split hn]

/-- The positive part of each parity-corrected discrepancy is counted
twice relative to the unsigned bound. -/
def favorable (N : ℕ) :=
  ∑ q ∈ active N, max ((-1:ℝ)^q.primeFactors.card * Ux17.E N q) 0

theorem favorable_nn (N : ℕ) : 0 ≤ favorable N :=
  sum_nonneg fun _ _ ↦ le_max_right _ _

theorem favorable_eq (hn : threshold ≤ N) :
    2 * favorable N = activeErr N + signed N := by
  rw [favorable,mul_sum,← weighted_eq hn,weightedErr,signed,← sum_add_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [active_parity hn hq]
  generalize (-1:ℝ)^q.primeFactors.card * Ux17.E N q = x
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h]; ring
  · rw [max_eq_left h,abs_of_nonneg h]; ring

theorem sieve_sharp (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + savings N + 18 * (centerTerm N + signed N) -
      40.5040524 * (tailErr N + 0.00000000000001 * baseErr N) ≤ Budget64.S N := by
  linarith only [signed_budget hn he,live_joint_sharp hn he]

theorem sieve_sparse (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + savings N + 36 * favorable N -
      18.00000000000018 * activeErr N - 40.504052400000405040524 * liveErr N ≤ Budget64.S N := by
  linarith only [signed_budget hn he,live_joint hn he,favorable_eq hn,(abs_le.mp (center_bound hn he)).1]

/-- Additional nonnegative allowance over A78N17.sieve_signed. -/
def gain (N : ℕ) :=
  18.00000000000018 * omitted N + 40.504052400000405040524 * dropped N +
  36 * favorable N + 0.00000000000018 * markedErr N

theorem gain_nn (N : ℕ) : 0 ≤ gain N := by
  have ho : 0 ≤ omitted N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ dropped N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hf := favorable_nn N
  unfold gain
  positivity

theorem sieve_gain (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + Effective78.returned N + gain N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * markedErr N ≤ Budget64.S N := by
  have h := sieve_sparse hn he
  unfold savings at h
  unfold gain Effective78.returned
  linarith only [h,partition hn,live_split N]

/-- The signed discrepancy sufficient for the original pooled target.
Only the row-centre correction carries the factor 10⁻¹⁴. -/
def cost (N : ℕ) :=
  40.5040524 * (tailErr N + 0.00000000000001 * baseErr N) -
    18 * (centerTerm N + signed N)

def allowance (N : ℕ) :=
  1.317842114376846792 * H N + 65.06427 * (H N / Real.log N) + savings N

theorem pooled_margin (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * 1.699998) * H N + allowance N - cost N ≤
      Bonferroni.lower N ordinary (small N ordinary).card (Joint.combined N) := by
  rw [Joint.full_lower]
  have h := sieve_sharp hn he
  unfold Budget64.S mainTerm at h
  unfold R allowance cost
  have hp := P13.hpos (above hn)
  linarith only [h,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (h : cost N ≤ allowance N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card,?_⟩
  linarith only [pooled_margin hn he,h]

theorem pooled_of_sparse (hn : threshold ≤ N) (he : Even N)
    (h : sparseErr N ≤ 0.03253605593243869 * H N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  have hs := sieve_sparse hn he
  unfold Budget64.S mainTerm at hs
  unfold R
  have ha : 0 ≤ activeErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h,sparse_split hn,ha,hp,hs,favorable_nn N,savings_nn N,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms sparse_partition
#print axioms sieve_sharp
#print axioms sieve_gain
#print axioms pooled_margin
#print axioms pooled
#print axioms pooled_of_sparse


/-- Four primes at or above the sixth root of the level cannot all occur
in a supported root modulus, even though all four can be below z. -/
def topFactors (N q : ℕ) :=
  q.primeFactors.filter fun p : ℕ ↦ (N:ℝ)^(0.0833166666665:ℝ) ≤ (p:ℝ)

theorem active_three (hn : threshold ≤ N) (hq : q ∈ active N) :
    (topFactors N q).card ≤ 3 := by
  let S := q.primeFactors.filter fun p ↦ ¬p < Mertens52.start
  have sub : topFactors N q ⊆ S := by
    intro p hp
    obtain ⟨hf,hs⟩ := mem_filter.mp hp
    have h0 : (Mertens52.start:ℝ) < (N:ℝ)^(0.0833166666665:ℝ) :=
      S17.start_lt_z hn (c := 0.0833166666665) (by norm_num)
    have hl : Mertens52.start < p := by exact_mod_cast h0.trans_le hs
    exact mem_filter.mpr ⟨hf,hl.not_gt⟩
  have hr : riCond false (radius N) 1 (descPrimes S) := ((active_iff_rosser hn).mp hq).2.2.2
  have hs : List.Pairwise (· ≥ ·) (descPrimes S) := Finset.pairwise_sort S (· ≥ ·)
  have hm (p : ℕ) (hp : p ∈ topFactors N q) : p ∈ descPrimes S := by
    simpa only [descPrimes,Finset.mem_sort] using sub hp
  have hl : (topFactors N q).card ≤ (descPrimes S).length := by
    simpa only [descPrimes,Finset.length_sort] using card_le_card sub
  generalize descPrimes S = L at hr hs hm hl
  match L with
  | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_cons,List.length_nil] at hl; omega
  | a::b::c::d::l =>
    have ha := (List.pairwise_cons.mp hs).1 d (by simp)
    have hb := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 d (by simp)
    have hc := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).1 d
      (by simp)
    have hd := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).2).1
    simp only [riCond.eq_2,Bool.false_eq_true,ite_false,ite_true,one_mul] at hr
    have h4 : (a:ℝ) * b * c * (d:ℝ)^3 < radius N := hr.2.1
    have h6 : (d:ℝ)^6 < radius N := by
      calc
        _ = (d:ℝ) * d * d * (d:ℝ)^3 := by ring
        _ ≤ (a:ℝ) * b * c * (d:ℝ)^3 := by gcongr
        _ < _ := h4
    have ht : topFactors N q ⊆ ({a,b,c} : Finset ℕ) := by
      intro p hp
      have hpd : d < p := by
        by_contra! hj
        have hh := (mem_filter.mp hp).2.trans (Nat.cast_le.mpr hj : (p:ℝ) ≤ d)
        refine h6.not_ge ?_
        have hv := pow_le_pow_left₀ (by positivity) hh 6
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N),
          show (0.0833166666665:ℝ) * (↑(6:ℕ):ℝ) = 0.499899999999 by norm_num] at hv
        exact hv
      have hf := hm p hp
      simp only [List.mem_cons] at hf
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases hf with h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (hpd.ne h.symm).elim
      · exact (hpd.not_ge (hd p h)).elim
    refine (card_le_card ht).trans ?_
    have h1 := card_insert_le a ({b,c} : Finset ℕ)
    have h2 := card_insert_le b ({c} : Finset ℕ)
    rw [card_singleton] at h2
    omega

#print axioms active_three

#print axioms exact_support
#print axioms signed_parity
#print axioms live_properties
#print axioms sparse_support

end Article169.A79N15

/-! Transfer the two disjoint supports and their relative prices to
the logarithmic nodes. Adapt the Abel argument of Side75A12 and the
interpolation argument of Nodes78 with a common weight throughout. -/
namespace Article169.A79N15
open Finset Real Sift Charge55 Filter Kernel53 Ideal53 Ux17 R70A12
open GoldbachBelowTwo GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N q : ℕ}
namespace Grid
set_option maxHeartbeats 800000
open Wider51 Abel54 Pool54 F20 B76N12
open A77N12 (middle middle_spec)
open A78N12 (mesh node cell cell_mem cell_spec)
open private Article169.Side75A12.large from Side75A12
open private Article169.A77N12.log_floor Article169.A77N12.cn from A77N12
open private Article169.A78N12.root_sum Article169.A78N12.first_grid from A78N12
variable {m : ℕ}

def tariff (N q : ℕ) : ℝ := if q ∈ active N then 18 / 40.5040524 else 1
def bill (N : ℕ) := ∑ q ∈ sparse N, tariff N q * |Ux17.E N q|
def discrepancy (N m : ℕ) := ∑ q ∈ sparse N, tariff N q * Prefix54.err N m q

theorem bill_eq (hn : threshold ≤ N) :
    bill N = (18 / 40.5040524) * activeErr N + liveErr N := by
  rw [bill,sparse,sum_union (disjoint_support hn),activeErr,mul_sum,liveErr]
  congr 1
  · exact sum_congr rfl fun q hq ↦ by rw [tariff,ite_eq_left hq]
  · exact sum_congr rfl fun q hq ↦ by
      rw [tariff,ite_eq_right (fun h ↦ disjoint_left.mp (disjoint_support hn) h hq),one_mul]

theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + savings N + 36 * favorable N - 40.504052400000405040524 * bill N ≤
      Budget64.S N := by
  rw [bill_eq hn]
  linarith only [sieve_sparse hn he]

private theorem rate (N q : ℕ) : 0 ≤ tariff N q ∧ tariff N q ≤ 1 := by
  unfold tariff
  split <;> norm_num

private theorem sub (hn : threshold ≤ N) : sparse N ⊆ slice N :=
  fun _ h ↦ (sparse_support hn h).1

theorem disc_nonneg (N m : ℕ) : 0 ≤ discrepancy N m :=
  sum_nonneg fun q _ ↦ mul_nonneg (rate N q).1 (abs_nonneg _)

theorem disc_le (hn : threshold ≤ N) (m : ℕ) :
    discrepancy N m ≤ Side75A12.discrepancy N m := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Prefix54.err N m)
    (sub hn) (fun _ _ _ ↦ abs_nonneg _))
  exact sum_le_sum fun q _ ↦ mul_le_of_le_one_left (abs_nonneg _) (rate N q).2

private theorem correction (hn : threshold ≤ N) (hm : m ≤ N-2) :
    ∑ q ∈ sparse N, tariff N q * |poolLog N m q - (m:ℝ) / q.totient| ≤
      discrepancy N m + H N / 10^150 := by
  have hc : ∀ q ∈ sparse N, |tariff N q| ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    have hp := (mem_Icc.mp (mem_filter.mp (sub hn hq)).1).1
    have hv : 1 ≤ Weighted.tau q := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ q.divisors.card from
        card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hp⟩⟩)
    rw [abs_of_nonneg (rate N q).1]
    exact (rate N q).2.trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hv))
  have h := Wider51.combined (c := tariff N) hn ((sub hn).trans (filter_subset _ _)) hc
    (fun _ ↦ N) (fun _ ↦ (m:ℝ)) (fun _ _ ↦ Nat.cast_le.mpr (hm.trans (Nat.sub_le N 2)))
  rw [sum_mul] at h
  refine le_trans ?_ (add_le_add (le_refl (discrepancy N m)) h)
  rw [discrepancy, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  rw [abs_of_nonneg (rate N q).1,← mul_add,← mul_add,abs_sub_comm]
  apply mul_le_mul_of_nonneg_left _ (rate N q).1
  exact (abs_sub_le _ (psiAP m q N) _).trans (add_le_add
    (le_of_eq (abs_sub_comm _ _)) (hh.trans (add_le_add le_rfl hhi)))

theorem transfer (hn : threshold ≤ N) :
    bill N ≤ (∑ m ∈ cuts N, diff N m * discrepancy N m) + 2 * (H N / 10^150) := by
  have hp := P13.hpos (above hn)
  have hh := sum_le_sum (s := cuts N) fun m hm ↦ mul_le_mul_of_nonneg_left
    (correction hn (cut_bounds hm).2) (Abel54.pos hm)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hh
  refine le_trans ?_ (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (small_mass N) (by positivity))))
  simp only [bill, Ux17.E, T04.err, ← Sharp54.mass_eq (Article169.Side75A12.large hn), deviation, mul_sum]
  rw [sum_comm (s := cuts N)]
  refine sum_le_sum fun q _ ↦ ?_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (rate N q).1).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm ↦ ?_
  rw [abs_mul,abs_of_nonneg (Abel54.pos hm),mul_left_comm]

def harmonicError (N : ℕ) := ∑ m ∈ middle N 0.000001, discrepancy N m / m
def terminal (N : ℕ) := discrepancy N (N-2) / log (N-2:ℕ)

theorem split_bound (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ 1.0000001 / log N ^ 2 * harmonicError N + terminal N +
      0.87046 * 0.000001 * H N + 4 * (H N / 10^150) := by
  let S := front N (A77N12.cutoff N 0.000001)
  have hs : S ⊆ cuts N := filter_subset _ _
  have hb : 4 ≤ N := Article169.Side75A12.large hn
  have ht : N-2 ∈ cuts N \ S := Finset.mem_sdiff.mpr
    ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun h ↦ (mem_filter.mp h).2.1.false⟩
  have hf : ∑ m ∈ S, diff N m * discrepancy N m ≤
      0.87046 * 0.000001 * H N + 2 * (H N / 10^150) :=
    le_trans (sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (disc_le hn m) (Abel54.pos (hs hm)))
      (A77N12.front_estimate hn he (by norm_num))
  have hend : diff N (N-2) * discrepancy N (N-2) = terminal N := by
    rw [terminal,diff,invLog,invLog,ite_eq_left le_rfl,ite_eq_right (by omega),sub_zero]
    ring
  have hi : ∑ m ∈ middle N 0.000001, diff N m * discrepancy N m ≤
      1.0000001 / log N ^ 2 * harmonicError N := by
    have hl : 0 < log N := by linarith only [Sector.at_tower hn]
    rw [harmonicError,mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    obtain ⟨h1,h2,h3⟩ := (middle_spec 0.000001).mp hm
    have h0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    have ht' : m ∈ cuts N := mem_Ico.mpr ⟨h1,by omega⟩
    have hlog := Article169.A77N12.log_floor hn
      ((Article169.A78N12.first_grid hn le_rfl).trans h3.le)
    have h4 : diff N m * m ≤ 1.0000001 / log N ^ 2 := by
      refine (B76N12.interior ht' h2).trans ?_
      refine le_trans (b := 1 / (0.99999999 * log N)^2) (by gcongr) ?_
      field_simp
      norm_num
    have hh := mul_le_mul_of_nonneg_right h4 (div_nonneg (disc_nonneg N m) h0.le)
    refine le_trans (le_of_eq ?_) hh
    field_simp
  have h := transfer hn
  rw [← sum_sdiff hs, ← add_sum_erase _ _ ht, hend] at h
  unfold middle at hi
  unfold S at h hf
  linarith only [h,hf,hi]

open A78N12 (cells cellMass)

def sample (N k : ℕ) := ∑ q ∈ sparse N, tariff N q *
  max 0 (max (-A78N12.signed N (node N k) q) (A78N12.signed N (node N (k+1)) q))
def grid (N : ℕ) := ∑ k ∈ cells N, cellMass N k * sample N k

theorem grid_eq (hn : threshold ≤ N) :
    grid N = ∑ m ∈ middle N 0.000001, sample N (cell N m) / m := by
  rw [← sum_fiberwise_of_maps_to (g := cell N) (fun _ h ↦ cell_mem hn h), grid]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cellMass,sum_mul]
  refine sum_congr rfl fun m h ↦ ?_
  rw [(mem_filter.mp h).2,mul_comm,div_eq_mul_inv]

theorem interpolate (hn : threshold ≤ N) (he : Even N) (hm : m ∈ middle N 0.000001) :
    discrepancy N m / m ≤ sample N (cell N m) / m +
      4 * mesh N * (0.324021 * log N) * (√(m:ℝ))⁻¹ := by
  obtain ⟨ha,hb,hc⟩ := cell_spec hn hm
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    (sub hn) (fun _ _ _ ↦ by positivity)).trans (A77N12.phi_sum hn he)
  have h : discrepancy N m ≤ sample N (cell N m) +
      ((node N (cell N m + 1):ℝ) - node N (cell N m)) * ∑ q ∈ sparse N, (q.totient:ℝ)⁻¹ := by
    rw [discrepancy,sample,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    refine (mul_le_mul_of_nonneg_left (A78N12.interpolate ha hb N q) (rate N q).1).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (ha.trans hb))) (by positivity)) (rate N q).2)
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hu := mul_le_mul hc hh (sum_nonneg (fun _ _ ↦ by positivity)) (by positivity)
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl hu)) hp.le).trans_eq ?_
  rw [add_div]
  congr 1
  have hr := Real.sqrt_pos.mpr hp
  rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
  linarith only [congrArg (fun x : ℝ ↦ 4 * mesh N * (0.324021 * log N) * x)
    (sq_sqrt hp.le)]

theorem harmonic_grid (hn : threshold ≤ N) (he : Even N) :
    harmonicError N ≤ grid N + 0.000632853515625 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hw : 4 * mesh N * (0.324021 * log N) * (2 * √(N:ℝ)) =
      0.000632853515625 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N)]
  have h := sum_le_sum (s := middle N 0.000001) fun m hm ↦ interpolate hn he hm
  rw [sum_add_distrib,← mul_sum,← grid_eq hn] at h
  have h1 := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 4 * mesh N * (0.324021 * log N))
  rw [hw] at h1
  exact h.trans (add_le_add le_rfl h1)

def residual (N : ℕ) := 1.0000001 / log N ^ 2 * grid N + terminal N

theorem total (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ residual N + 0.00096 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := mul_le_mul_of_nonneg_left (harmonic_grid hn he)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have hc : 1.0000001 / log N ^ 2 * (0.000632853515625 * N) ≤ 0.000959 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  unfold residual
  linarith only [split_bound hn he,h,hc,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * 1.699998) * H N + allowance N + 36 * favorable N -
      40.504052400000405040524 * (residual N + 0.00096 * H N) ≤
      Bonferroni.lower N ordinary (small N ordinary).card (Joint.combined N) := by
  rw [Joint.full_lower]
  have h := floor_bound hn he
  unfold Budget64.S mainTerm at h
  unfold R allowance
  have hp := P13.hpos (above hn)
  linarith only [h,total hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : residual N ≤ 0.03157605593243869 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hs : Joint.Pooled N 1.699998 := by
    refine ⟨(small N ordinary).card,?_⟩
    have hu := margin hn he
    unfold allowance at hu
    have hp := P13.hpos (above hn)
    linarith only [hu,h,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),favorable_nn N,savings_nn N]
  exact ⟨hs,(Budget64.exact_rows hn _).mp hs⟩

#print axioms transfer
#print axioms total
#print axioms margin
#print axioms pooled
end Grid

end Article169.A79N15
