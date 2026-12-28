import Local99

/-! A coprime slice above the old row cutoff, with the exact angular threshold
for the large prime. The large prime dividing N is charged at most once per row. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A100N16
open Finset Real
open A93N11 (outer mid strip shell)
open A88N05 (region abovePrimes)
open A94N19 (screened back live)
open A95N11 (net rate)
open C86N05 (rem)
open A99N12.Fine (offer_bound fee)
variable {N : ℕ} {S : Finset ℕ}

def angle : ℝ := 1 / (1 + b170)
def cols (N : ℕ) := abovePrimes N angle
def rows (N : ℕ) := (strip N).filter fun r ↦ r.Coprime N
def slice (N : ℕ) (S : Finset ℕ) := region S (cols N) N

lemma outer_cols (hn : threshold ≤ N) : cols N ⊆ outer N := by
  intro q hq
  obtain ⟨hu,hp,hl⟩ := mem_filter.mp hq
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact mem_filter.mpr ⟨hu,hp,(rpow_le_rpow_of_exponent_le hN
    (show (0.41175:ℝ) ≤ angle by norm_num [angle,b170])).trans_lt hl⟩

lemma large (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ cols N) : N < q*q := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hq' := (mem_filter.mp hq).2.2
  have h : (N:ℝ) < (q:ℝ)*q := by
    calc
      (N:ℝ) = (N:ℝ)^(1:ℝ) := (rpow_one _).symm
      _ ≤ (N:ℝ)^(angle + angle) :=
        rpow_le_rpow_of_exponent_le hN (by norm_num [angle,b170])
      _ < _ := by
        rw [rpow_add (zero_lt_one.trans_le hN)]
        exact mul_self_lt_mul_self (by positivity) hq'
  exact_mod_cast h

lemma geometry (hn : threshold ≤ N) (hs : S ⊆ rows N) {r q : ℕ}
    (hx : (r,q) ∈ slice N S) :
    r.Prime ∧ q.Prime ∧ r*q ≤ N ∧ r < q ∧ (r:ℝ) ≤ (q:ℝ)^b170 ∧
      (r,q) ∈ shell N ∧ r.Coprime N := by
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  obtain ⟨hr,hc⟩ := mem_filter.mp (hs hr)
  obtain ⟨ho,hm⟩ := mem_sdiff.mp hr
  obtain ⟨hv,hp,_⟩ := mem_filter.mp ho
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hr' : (r:ℝ) ≤ (N:ℝ)^(0.41176401384:ℝ) :=
    le_of_not_gt fun h ↦ hm (mem_filter.mpr ⟨hv,hp,h⟩)
  have hf : (r:ℝ) ≤ (q:ℝ)^b170 := by
    refine hr'.trans (le_trans ?_ (rpow_le_rpow (by positivity)
      (mem_filter.mp hq).2.2.le (by norm_num [b170])))
    rw [← rpow_mul (Nat.cast_nonneg N)]
    exact rpow_le_rpow_of_exponent_le hN (by norm_num [angle,b170])
  have hlt : r < q := lt_of_not_ge fun h ↦ (large hn hq).not_ge
    ((Nat.mul_le_mul_right q h).trans hu)
  refine ⟨hp,(mem_filter.mp hq).2.1,hu,hlt,hf,mem_sdiff.mpr ⟨?_,?_⟩,hc⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨ho,outer_cols hn hq⟩,hu⟩
  exact fun h ↦ hm (mem_product.mp (mem_filter.mp h).1).1

theorem outside (hn : threshold ≤ N) (hs : S ⊆ rows N) :
    Disjoint (slice N S) (Extent94.box N) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hr := (mem_product.mp (mem_filter.mp hx).1).1
  have ho := (mem_sdiff.mp (mem_filter.mp (hs hr)).1).1
  exact disjoint_left.mp (Cover94.separate hn) (mem_product.mp (mem_filter.mp hy).1).1 ho

lemma injection (hn : threshold ≤ N) (hs : S ⊆ rows N) :
    Set.InjOn (rem N) (slice N S : Set (ℕ × ℕ)) := by
  rintro ⟨r,q⟩ hx ⟨s,t⟩ hy hf
  obtain ⟨hr,hq,hu,h1,_⟩ := geometry hn hs hx
  obtain ⟨hs',ht,hv,h2,_⟩ := geometry hn hs hy
  change N-r*q = N-s*t at hf
  have heq : r*q = s*t := by omega
  have dvd : r ∣ s*t := heq ▸ dvd_mul_right r q
  rcases hr.dvd_mul.mp dvd with h|h
  · have e := (Nat.prime_dvd_prime_iff_eq hr hs').mp h
    subst s
    exact Prod.ext rfl (Nat.mul_left_cancel hr.pos heq)
  have e := (Nat.prime_dvd_prime_iff_eq hr ht).mp h
  subst t
  rw [Nat.mul_comm s r] at heq
  have hqs := Nat.mul_left_cancel hr.pos heq
  omega

/-- A noncoprime complement forces the column to be the unique prime divisor above √N. -/
lemma exceptional (hn : threshold ≤ N) (hs : S ⊆ rows N) {r q : ℕ}
    (hx : (r,q) ∈ slice N S) (h : ¬(rem N (r,q)).Coprime N) : q ∣ N := by
  obtain ⟨_,hp,hu,_,_,_,hc⟩ := geometry hn hs hx
  by_contra hq
  have hh := hc.mul_left (hp.coprime_iff_not_dvd.mpr hq)
  apply h
  by_contra hn'
  obtain ⟨p,pp,hd,hN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn'
  exact (pp.coprime_iff_not_dvd.mp (hh.of_dvd_left
    ((Nat.dvd_sub_iff_right hu hN).mp hd))) hN

def faults (N : ℕ) (S : Finset ℕ) :=
  (slice N S).filter fun x ↦ ¬(rem N x).Coprime N

theorem fault_bound (hn : threshold ≤ N) (hs : S ⊆ rows N) :
    (faults N S).card ≤ Nat.sqrt N := by
  have h : (faults N S).card ≤ (Icc 1 (Nat.sqrt N)).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨r,q⟩ hx
      obtain ⟨hr,_,hu,hl,_⟩ := geometry hn hs (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨hr.pos,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left r hl.le).trans hu)⟩
    rintro ⟨r,q⟩ hx ⟨s,t⟩ hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    refine Prod.ext he (show q = t from ?_)
    by_contra hne
    have hc := (Nat.coprime_primes (geometry hn hs hx).2.1
      (geometry hn hs hy).2.1).mpr hne
    have hd := hc.mul_dvd_of_dvd_of_dvd (exceptional hn hs hx hx') (exceptional hn hs hy hy')
    have hle := Nat.le_of_dvd (Nat.zero_lt_of_lt (above hn)) hd
    rcases le_total q t with h|h
    · exact (large hn (mem_product.mp (mem_filter.mp hx).1).2).not_ge
        ((Nat.mul_le_mul_left q h).trans hle)
    exact (large hn (mem_product.mp (mem_filter.mp hy).1).2).not_ge
      ((Nat.mul_le_mul_right t h).trans hle)
  simpa [Nat.card_Icc] using h

def survivors (N : ℕ) (S : Finset ℕ) :=
  (slice N S).filter fun x ↦ screened N x ∧ Squarefree (rem N x) ∧ (rem N x).Coprime N

lemma clean (hn : threshold ≤ N) (hs : S ⊆ rows N) :
    (((slice N S).filter (screened N)).card:ℝ) ≤
      (survivors N S).card + Nat.sqrt N + H N / 10^300 := by
  let R := (slice N S).filter fun x ↦ rem N x ∈ Square94.repeated N
  have hR : R.card ≤ (Square94.repeated N).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun _ hx ↦ (mem_filter.mp hx).2
    exact (injection hn hs).mono (filter_subset _ _)
  have sub : (slice N S).filter (screened N) ⊆ survivors N S ∪ faults N S ∪ R := by
    rintro ⟨r,q⟩ hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    by_cases hq : Squarefree (rem N (r,q))
    · refine mem_union_left _ ?_
      by_cases hh : (rem N (r,q)).Coprime N
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hc,hq,hh⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,hh⟩)
    obtain ⟨hr,hp,hu,hl,hf,ha,_⟩ := geometry hn hs hx
    have ht : (r,q) ∈ A94N19.tight N := mem_filter.mpr ⟨ha,hc⟩
    have ho : rem N (r,q) ∈ Distinct94.outputs N :=
      mem_image_of_mem _ (mem_union_right _ (mem_union_left _ ht))
    refine mem_union_right _ (mem_filter.mpr ⟨hx,mem_filter.mpr
      ⟨mem_filter.mpr ⟨ho,⟨r,q,hr,hp,hl.le,?_,hf⟩⟩,hq⟩⟩)
    exact Nat.sub_sub_self hu
  have h := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (fault_bound hn hs) _)) hR))
  push_cast at h
  exact h.trans (add_le_add le_rfl (Power99.small hn).2.1)

lemma tiny (hn : threshold ≤ N) : (Nat.sqrt N:ℝ) ≤ H N / 10^300 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hq : (10:ℝ)^200 ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
    push_cast
    linarith only [Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  linarith only [X06.sqrt_mul_quarter hn,mul_le_mul_of_nonneg_left hq
    (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N))]

def primesOn (N : ℕ) (S : Finset ℕ) := (slice N S).filter fun x ↦ (rem N x).Prime

lemma live_bound (hn : threshold ≤ N) (hs : S ⊆ rows N) :
    ∑ x ∈ slice N S, live N x ≤ ((primesOn N S).card:ℝ) + 2 := by
  have hi : ((slice N S).filter fun x ↦ rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (injection hn hs).mono (filter_subset _ _)
  unfold live
  rw [sum_boole,filter_or]
  have u := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_union_le (primesOn N S) _).trans (Nat.add_le_add_left hi _))
  simpa [primesOn] using u

/-- The two orientations occupy disjoint parts of the older shell. -/
theorem shell_bound (hn : threshold ≤ N) (hs : S ⊆ rows N) :
    2 * (primesOn N S).card ≤ (Cover94.primeShell N).card := by
  let P := primesOn N S
  have sub : P ∪ P.image Prod.swap ⊆ Cover94.primeShell N := by
    rintro ⟨r,q⟩ hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨hx,hp⟩ := mem_filter.mp h
      obtain ⟨ho,hm⟩ := mem_sdiff.mp (geometry hn hs hx).2.2.2.2.2.1
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ho,hp⟩,fun h ↦ hm (mem_filter.mp h).1⟩
    obtain ⟨⟨a,b⟩,hy,e⟩ := mem_image.mp h
    change (b,a) = (r,q) at e
    cases e
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    obtain ⟨ho,hm⟩ := mem_sdiff.mp (geometry hn hs hy).2.2.2.2.2.1
    have sw (U : Finset ℕ) (i j : ℕ) (h : (i,j) ∈ region U U N) :
        (j,i) ∈ region U U N := by
      obtain ⟨h,hu⟩ := mem_filter.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,by simpa [Nat.mul_comm] using hu⟩
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sw _ _ _ ho,?_⟩,
      fun h ↦ hm (sw _ _ _ (mem_filter.mp h).1)⟩
    simpa [rem,Nat.mul_comm] using hp
  have hd : Disjoint P (P.image Prod.swap) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hy
    exact (geometry hn hs (mem_filter.mp ha).1).2.2.2.1.not_ge
      (geometry hn hs (mem_filter.mp hx).1).2.2.2.1.le
  have h := card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective] at h
  simpa [two_mul,P] using h

/-- Retain the larger of the raw lower sieve and the clipped one after paying
the latter's extra distribution cost. -/
def demand (N : ℕ) (S : Finset ℕ) : ℝ :=
  rate * (CN N / log N) * (slice N S).card + (∑ x ∈ slice N S, back N x) +
    max (A96N11.extra N * (slice N S).card) (A96N11.offer N S (cols N) - H N / 10^219)

def surplus (N : ℕ) (S : Finset ℕ) : ℝ := demand N S - (survivors N S).card

lemma transfer (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ rows N) :
    demand N S - (((slice N S).filter (screened N)).card:ℝ) ≤
      (∑ x ∈ slice N S, live N x) + H N / 10^241 := by
  have h₁ : S ⊆ Annulus94.support N := fun _ hr ↦
    Annulus94.outer_sub hn (mem_sdiff.mp (mem_filter.mp (hs hr)).1).1
  have h₂ := (outer_cols hn).trans (Annulus94.outer_sub hn)
  have hb : A88N05.PrimeBand (cols N) N :=
    A88N05.band_above hn (by norm_num [angle,b170])
  have ha := A96N11.transfer hn he h₁ h₂ hb
  have hc := offer_bound hn he h₁ h₂ hb
  have hr : ∑ x ∈ slice N S, net N x =
      rate * (CN N / log N) * (slice N S).card + (∑ x ∈ slice N S, back N x) -
        (((slice N S).filter (screened N)).card:ℝ) := by
    unfold net
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    ring
  unfold A96N11.adjusted at ha
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ha
  unfold A99N12.Fine.fee at hc
  unfold demand slice
  unfold slice at hr
  rw [sub_le_iff_le_add,add_max,max_le_iff]
  constructor
  · linarith only [ha,hr]
  linarith only [hc,hr]

theorem prime_lower (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ rows N) :
    surplus N S ≤ ((primesOn N S).card:ℝ) + 2 + H N / 10^241 + 2*(H N / 10^300) := by
  unfold surplus
  linarith only [transfer hn he hs,clean hn hs,tiny hn,live_bound hn hs]

lemma four (hn : threshold ≤ N) : (4:ℝ) ≤ H N / 10^300 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have h : (16:ℝ) ≤ N := by linarith only [Grid80.tall hn,log_le_sub_one_of_pos hp]
  have h' : 16 ≤ N := by exact_mod_cast h
  have hs : (4:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 4*4 ≤ N by omega))
  exact hs.trans (tiny hn)

open A99N12.Fine (shellCash)
open Boundary99 (best)

lemma half_shell (hn : threshold ≤ N) (hs : S ⊆ rows N) :
    ((primesOn N S).card:ℝ) ≤ (Cover94.primeShell N).card / 2 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (shell_bound hn hs)
  push_cast at h
  linarith only [h]

/-- The new slice can replace the old half-shell, keeping the entire box family.
This avoids paying for any prime twice. -/
theorem improved (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ rows N) :
    best N + max 0 (surplus N S - shellCash N / 2) + A95N19.exclusions N +
      (A93N10.hits N).card + (A95N18.supplement N).card <
        (D b170 N:ℝ) + 1.0001e-241 * H N := by
  obtain ⟨P,hp,hv⟩ := Boundary99.attained N
  unfold Boundary99.estimate at hv
  have h := Boundary99.family_bound hn he hp
  have hu := Composite94.wide_live hn
  have hv' := Power99.count hn
  rw [add_max,max_add,max_add,max_add,max_lt_iff]
  constructor
  · linarith only [Boundary99.best_bound hn he,hv',four hn,P13.hpos (above hn)]
  linarith only [hv,h,hu,hv',half_shell hn hs,prime_lower hn he hs,four hn,P13.hpos (above hn)]

/-- Each row counts only squarefree screened complements coprime to N. -/
def site (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  rate * (CN N / log N) + back N x -
    if screened N x ∧ Squarefree (rem N x) ∧ (rem N x).Coprime N then 1 else 0

def paid (N : ℕ) (r : ℕ) : ℝ :=
  A94N19.row N (cols N) (site N) r + A96N11.bid N (cols N) r

def plain (N : ℕ) (r : ℕ) : ℝ :=
  A94N19.row N (cols N) (fun x ↦ site N x + A96N11.extra N) r

/-- Two scans through the row totals suffice for exact optimization over the powerset. -/
def optimum (N : ℕ) : ℝ :=
  max (∑ r ∈ rows N, max 0 (plain N r))
    ((∑ r ∈ rows N, max 0 (paid N r)) - H N / 10^219)

lemma split (N : ℕ) (S : Finset ℕ) :
    surplus N S = max (∑ r ∈ S, plain N r) ((∑ r ∈ S, paid N r) - H N / 10^219) := by
  have h : ∑ x ∈ slice N S, site N x =
      rate * (CN N / log N) * (slice N S).card + (∑ x ∈ slice N S, back N x) -
        (survivors N S).card := by
    unfold site survivors
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    ring
  unfold slice at h
  unfold surplus demand plain paid slice A96N11.offer
  rw [sum_add_distrib,A94N19.rows,A94N19.rows,sum_add_distrib,sum_const,nsmul_eq_mul,h]
  rw [add_max,sub_eq_add_neg (max _ _) _,max_add]
  congr 1 <;> ring

lemma upper_rows (N : ℕ) (hs : S ⊆ rows N) : surplus N S ≤ optimum N := by
  have h (f : ℕ → ℝ) : ∑ r ∈ S, f r ≤ ∑ r ∈ rows N, max 0 (f r) :=
    (sum_le_sum fun _ _ ↦ le_max_right 0 _).trans
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ le_max_left _ _)
  rw [split, optimum]
  exact max_le_max (h _) (sub_le_sub (h _) le_rfl)

theorem attained (N : ℕ) : ∃ S ⊆ rows N, surplus N S = optimum N := by
  have h (f : ℕ → ℝ) : ∃ S ⊆ rows N, (∑ r ∈ rows N, max 0 (f r)) = ∑ r ∈ S, f r := by
    refine ⟨(rows N).filter (fun r ↦ 0 ≤ f r),filter_subset _ _,?_⟩
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rcases le_total (∑ r ∈ rows N, max 0 (plain N r))
      ((∑ r ∈ rows N, max 0 (paid N r)) - H N / 10^219) with hle|hle
  · obtain ⟨S,hs,hf⟩ := h (paid N)
    refine ⟨S,hs,le_antisymm (upper_rows N hs) ?_⟩
    rw [optimum,max_eq_right hle,hf,split]
    exact le_max_right _ _
  obtain ⟨S,hs,hf⟩ := h (plain N)
  refine ⟨S,hs,le_antisymm (upper_rows N hs) ?_⟩
  rw [optimum,max_eq_left hle,hf,split]
  exact le_max_left _ _

theorem optimal_bound (hn : threshold ≤ N) (he : Even N) :
    best N + max 0 (optimum N - shellCash N / 2) + A95N19.exclusions N +
      (A93N10.hits N).card + (A95N18.supplement N).card <
        (D b170 N:ℝ) + 1.0001e-241 * H N := by
  obtain ⟨S,hs,h⟩ := attained N
  rw [← h]
  exact improved hn he hs

theorem margin (hn : threshold ≤ N) (he : Even N) :
    optimum N < (D b170 N:ℝ) + 1.0001e-241 * H N := by
  obtain ⟨S,hs,h⟩ := attained N
  have hu := half_shell hn hs
  have hexc : 0 ≤ A95N19.exclusions N := by unfold A95N19.exclusions; positivity
  linarith only [h,hu,prime_lower hn he hs,Power99.count hn,hexc,
    Nat.cast_nonneg (α:=ℝ) (Cover94.primeBox N).card,
    Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card,four hn,P13.hpos (above hn)]

theorem positive (hn : threshold ≤ N) (he : Even N)
    (hm : 1.0001e-241 * H N ≤ optimum N) : 0 < D b170 N := by
  have hp := margin hn he
  by_contra! hz
  have h : D b170 N = 0 := Nat.eq_zero_of_le_zero hz
  rw [h,Nat.cast_zero,zero_add] at hp
  exact hp.not_ge hm

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    (3439258/10^12 + 1.0001e-241) * H N ≤ optimum N) : Statement312 := by
  intro N he hn
  linarith only [margin hn he,h N he hn]

/-- For a slice with enough density mass, the unused part of the lower
sieve pays the entire transfer cost and leaves a positive reserve.
The inequality retains the *actual* number of prime complements. -/
def areaMass (N : ℕ) (S : Finset ℕ) : ℝ :=
  (CN N / log N) * (slice N S).card

theorem reserve (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ rows N)
    (hm : 1.102e-198 * H N ≤ areaMass N S) :
    rate * areaMass N S + (∑ x ∈ slice N S, back N x) + 1.101e-219 * H N <
      ((survivors N S).card:ℝ) + (primesOn N S).card := by
  have hu := prime_lower hn he hs
  have h₁ := mul_le_mul_of_nonneg_right (A96N11.extra_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (slice N S).card)
  have h₂ : A96N11.extra N * (slice N S).card ≤
      max (A96N11.extra N * (slice N S).card) (A96N11.offer N S (cols N) - H N / 10^219) :=
    le_max_left _ _
  unfold surplus demand at hu
  unfold areaMass at hm ⊢
  linarith only [hu,h₁,h₂,hm,four hn,P13.hpos (above hn)]

theorem slice_count (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ rows N)
    (hm : 1.102e-198 * H N ≤ areaMass N S) :
    rate * areaMass N S + (∑ x ∈ slice N S, back N x) + 1.101e-219 * H N <
      ((survivors N S).card:ℝ) + (D b170 N:ℝ) := by
  have hv : (primesOn N S).card ≤ D b170 N := by
    apply card_le_card_of_injOn (rem N)
    · rintro ⟨r,q⟩ hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      obtain ⟨hr,hq,hu,hl,hf,_⟩ := geometry hn hs hx
      have hpos := Nat.mul_pos hr.pos hq.pos
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩,Or.inr ?_⟩
      exact ⟨r,q,hr,hq,hl.le,Nat.sub_sub_self hu,hf⟩
    exact (injection hn hs).mono (filter_subset _ _)
  exact (reserve hn he hs hm).trans_le (add_le_add le_rfl (Nat.cast_le.mpr hv))

theorem article_of_density (h : ∀ N : ℕ, Even N → threshold ≤ N → ∃ S ⊆ rows N,
    1.102e-198 * H N ≤ areaMass N S ∧
    ((survivors N S).card:ℝ) + (3439258/10^12 - 1.101e-219) * H N ≤
      rate * areaMass N S + ∑ x ∈ slice N S, back N x) : Statement312 := by
  intro N he hn
  obtain ⟨S,hs,hm,hc⟩ := h N he hn
  linarith only [slice_count hn he hs hm,hc]

#print axioms reserve
#print axioms slice_count
#print axioms article_of_density
#print axioms outside
#print axioms fault_bound
#print axioms prime_lower
#print axioms attained
#print axioms optimal_bound
#print axioms positive
#print axioms article
end Article169.A100N16

