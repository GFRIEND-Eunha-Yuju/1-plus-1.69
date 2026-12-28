import Extent94

/-! The new small-factor rectangle and both of its orientations are
separate from the original outer square. Their prime remainders may be
credited simultaneously with the thin shell and the inner hits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Cover94
open Real Finset Annulus94
open A88N05 (region survivors)
open A93N11 (outer mid nested strip)
open C86N05 (rem)
open A93N10 (defect hits)
variable {N : ℕ}

theorem small_le (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ small N) :
    (r:ℝ) ≤ (N:ℝ)^(0.41175:ℝ) := by
  obtain ⟨hp,_,hz⟩ := Wide94.facts hn hr
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  rw [← log_le_log_iff (Nat.cast_pos.mpr hp.pos) (rpow_pos_of_pos (zero_lt_one.trans hN) _),
    log_rpow (zero_lt_one.trans hN)]
  exact (div_le_iff₀ (log_pos hN)).mp hz

theorem separate (hn : threshold ≤ N) : Disjoint (small N) (outer N) :=
  disjoint_left.mpr fun _ hr ho ↦ (not_lt.mpr (small_le hn hr)) (mem_filter.mp ho).2.2

theorem tall_sub (hn : threshold ≤ N) : tall N ⊆ outer N := by
  intro q h
  obtain ⟨hq,hp,h⟩ := mem_filter.mp h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact mem_filter.mpr ⟨hq,hp,(rpow_le_rpow_of_exponent_le hN
    (by norm_num : (0.41175:ℝ) ≤ 0.58824)).trans_lt h⟩

theorem fits (hn : threshold ≤ N) {r q : ℕ} (hr : r ∈ small N) (hq : q ∈ tall N) :
    r < q ∧ (r:ℝ) ≤ (q:ℝ)^b170 ∧ Fits b170 (r*q) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have e : r < q := Nat.cast_lt (α:=ℝ) |>.mp ((small_le hn hr).trans_lt
    (mem_filter.mp (tall_sub hn hq)).2.2)
  have g : (r:ℝ) ≤ (q:ℝ)^b170 := by
    refine (small_le hn hr).trans (le_trans ?_ (rpow_le_rpow (by positivity)
      (mem_filter.mp hq).2.2.le (by norm_num [b170])))
    rw [← rpow_mul (Nat.cast_nonneg N)]
    exact rpow_le_rpow_of_exponent_le hN (by norm_num [b170])
  exact ⟨e,g,Or.inr ⟨r,q,(Wide94.facts hn hr).1,(mem_filter.mp hq).2.1,e.le,rfl,g⟩⟩

/-- The factorial uniqueness argument of A93N11.outer_card on the larger support. -/
theorem support_card (N : ℕ) : (survivors (support N) (support N) N).card ≤ 2 * D12 N := by
  let T := (primes N).filter fun p => Two (N-p)
  let f (x : ℕ × ℕ) := (rem N x, decide (x.1 < x.2))
  have info {r q : ℕ} (h : (r,q) ∈ survivors (support N) (support N) N) :
      r.Prime ∧ q.Prime ∧ r*q ≤ N ∧ (N-r*q).Prime := by
    obtain ⟨hx,hp⟩ := mem_filter.mp h
    obtain ⟨hx,hN⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    exact ⟨(mem_filter.mp hr).2.1,(mem_filter.mp hq).2.1,hN,hp⟩
  have h : (survivors (support N) (support N) N).card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨r,q⟩ hx
      obtain ⟨hr,hq,hu,hp⟩ := info hx
      have hpos := Nat.mul_pos hr.pos hq.pos
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩,Or.inr ?_⟩,mem_univ _⟩
      change ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ N-(N-r*q) = a*b
      rw [Nat.sub_sub_self hu]
      rcases le_total r q with h|h
      · exact ⟨r,q,hr,hq,h,rfl⟩
      exact ⟨q,r,hq,hr,h,Nat.mul_comm r q⟩
    rintro ⟨r,q⟩ hx ⟨s,t⟩ hy hf
    obtain ⟨hr,hq,hu,_⟩ := info hx
    obtain ⟨hs,ht,hv,_⟩ := info hy
    have he : N-r*q = N-s*t := congrArg Prod.fst hf
    have hd : decide (r < q) = decide (s < t) := congrArg Prod.snd hf
    have hord : r < q ↔ s < t := by simpa using congrArg (fun b : Bool => b = true) hd
    have heq : r*q = s*t := by omega
    have dvd : r ∣ s*t := heq ▸ dvd_mul_right r q
    rcases hr.dvd_mul.mp dvd with h|h
    · have e := (Nat.prime_dvd_prime_iff_eq hr hs).mp h
      subst s
      exact Prod.ext rfl (Nat.mul_left_cancel hr.pos heq)
    have e := (Nat.prime_dvd_prime_iff_eq hr ht).mp h
    subst t
    rw [Nat.mul_comm s r] at heq
    have hqs := Nat.mul_left_cancel hr.pos heq
    exact Prod.ext (by change r = s; omega) (by change q = r; omega)
  rw [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h
  exact h

def primeBox (N : ℕ) := survivors (small N) (tall N) N
def primeShell (N : ℕ) := survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N

theorem joined (hn : threshold ≤ N) :
    2 * (primeBox N).card + (survivors (outer N) (outer N) N).card ≤ 2 * D12 N := by
  let R := primeBox N
  let V := R.image Prod.swap
  let O := survivors (outer N) (outer N) N
  have h₀ {x : ℕ × ℕ} (hx : x ∈ R) : x.1 ∈ small N ∧ x.2 ∈ outer N := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
    exact ⟨a,tall_sub hn b⟩
  have h₁ {x : ℕ × ℕ} (hx : x ∈ V) : x.1 ∈ outer N ∧ x.2 ∈ small N := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (h₀ hy).symm
  have h₂ {x : ℕ × ℕ} (hx : x ∈ O) : x.1 ∈ outer N ∧ x.2 ∈ outer N :=
    mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have sep := disjoint_left.mp (separate hn)
  have d₁ : Disjoint R V := disjoint_left.mpr fun _ a b ↦ sep (h₀ a).1 (h₁ b).1
  have d₂ : Disjoint (R ∪ V) O := by
    refine disjoint_left.mpr fun x hx ho ↦ ?_
    rcases mem_union.mp hx with a|a
    · exact sep (h₀ a).1 (h₂ ho).1
    · exact sep (h₁ a).2 (h₂ ho).2
  have rsub : R ⊆ survivors (support N) (support N) N :=
    filter_subset_filter _ (filter_subset_filter _ (product_subset_product
      (filter_subset _ _) ((tall_sub hn).trans (outer_sub hn))))
  have vsub : V ⊆ survivors (support N) (support N) N := by
    intro x hx
    obtain ⟨⟨r,q⟩,hy,rfl⟩ := mem_image.mp hx
    have h := rsub hy
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hc).symm,?_⟩,?_⟩
    · exact (Nat.mul_comm q r).trans_le hd
    · change (N-q*r).Prime
      rw [Nat.mul_comm q r]
      exact hb
  have osub : O ⊆ survivors (support N) (support N) N :=
    filter_subset_filter _ (filter_subset_filter _ (product_subset_product (outer_sub hn) (outer_sub hn)))
  have h := (card_le_card (union_subset (union_subset rsub vsub) osub)).trans (support_card N)
  rw [card_union_of_disjoint d₂,card_union_of_disjoint d₁,show V = R.image Prod.swap from rfl,
    card_image_of_injective _ Prod.swap_injective,← two_mul] at h
  exact h

theorem combined (hn : threshold ≤ N) :
    2 * ((primeBox N).card:ℝ) + (primeShell N).card + 2 * (hits N).card ≤
      2 * (D b170 N:ℝ) + 2 * defect N := by
  have hs : survivors (mid N) (mid N) N ⊆ survivors (outer N) (outer N) N :=
    filter_subset_filter _ (filter_subset_filter _ (product_subset_product (nested hn) (nested hn)))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (joined hn)
  rw [← card_sdiff_add_card_eq_card hs] at hc
  push_cast at hc
  have hl : B90N09.primeMass N ≤ ((survivors (mid N) (mid N) N).card:ℝ) := by
    rw [A93N10.mass_card]
    exact Nat.cast_le.mpr (card_le_card (Shell93.inner_live hn))
  unfold primeShell
  linarith only [hc,hl,A93N10.gap_identity hn]

def harvest (N : ℕ) :=
  Clip94.kept N (small N) (tall N) + Clip94.total N / 2 + ((hits N).card:ℝ)
theorem bound (hn : threshold ≤ N) (he : Even N) :
    harvest N < (D b170 N:ℝ) + 3 * (H N / 10^99) := by
  have h₀ := Clip94.rectangle hn he (S:=small N) (T:=tall N) (filter_subset _ _)
    ((tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num))
  have h₁ := Clip94.rectangle hn he (S:=strip N) (T:=outer N)
    (sdiff_subset.trans (outer_sub hn)) (outer_sub hn) (A88N05.band_above hn (by norm_num))
  have h₂ := Clip94.rectangle hn he ((nested hn).trans (outer_sub hn)) (T:=strip N)
    (sdiff_subset.trans (outer_sub hn)) (A93N11.band_strip hn)
  have hu := combined hn
  unfold primeBox primeShell at hu
  unfold harvest Clip94.total
  linarith only [h₀,h₁,h₂,hu,Clip94.prime_split hn,(A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : ((3439258:ℝ)/10^12 + 3/10^99) * H N ≤ harvest N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,bound hn he]

#print axioms fits
#print axioms joined
#print axioms combined
#print axioms bound
#print axioms point
end Article169.Cover94
