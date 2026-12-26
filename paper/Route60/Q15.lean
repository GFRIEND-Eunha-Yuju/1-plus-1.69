import Route60.Base60

/-! Three anchor intervals and 22 partner intervals. Interpolate the numerator
of the upper sieve function before applying the payment. The joint version
combines the ordered debit, repeated-anchor correction and isolation charge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.BQ15
open Real Finset Filter Sift GoldbachBelowTwo.Sieve
open private Article169.BN05.edge Article169.BN05.tile Article169.BN05.width
  Article169.BN05.tile_upper Article169.BN05.moment Article169.BN05.tile_band
  Article169.BN05.point Article169.BN05.area Article169.BN05.idx
  Article169.BN05.integral_cap from Route58.N05
open private Article169.BE15.J Article169.BE15.panel from Route56.E15
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BM04.price_pair from Route57.M04
attribute [local irreducible] Mertens52.eps
variable {i j N r q : ℕ} {b : Bool}

private def e (i : ℕ) : ℚ :=
  if i < 9 then Article169.BN05.edge i else Tables.edges.getD (i-6) 0
private def w (i : ℕ) := if i < 9 then Article169.BN05.width i else BL09.width (i-6)
private def len (i : ℕ) := e (i+1) - e i
private def level (j : ℕ) := 0.499899 - e j
private def s (j i : ℕ) := (level j - e i)*11.49

-- The earlier mesh has all delayed vertices except three short final panels.
private def idx (j i : ℕ) :=
  if i < 10 then Article169.BN05.idx j i else if i = 10 then (if j = 0 then 12 else 3) else 0
private def y (j i : ℕ) : ℚ :=
  if i < 10 then 0 else if i = 10 then (if j = 0 then 0.09748126 else 0.03201794)
  else 0.00011602
private def left (j i : ℕ) := Article169.BN05.point (idx j i)
private def mid (j i : ℕ) := (left j i + (s j i - 1))/2
private def area (j i : ℕ) :=
  Article169.BN05.area (idx j i) + (s j i - 1 - left j i)*(y j i/mid j i)
private def cap (j i : ℕ) :=
  3.5621452 / s j i * (1 + if 3 < s j i then area j i else 0)
private def poly (x : ℚ) := ∑ n ∈ range 8, x^n / (n.factorial:ℚ)
private theorem knots : ∀ j ∈ range 4, ∀ i ∈ range 23,
    1 ≤ s j i ∧ s j i ≤ 5 ∧ (3 < s j i →
    idx j i ≤ 94 ∧ 0 ≤ area j i ∧
    (left j i = s j i - 1 ∨ (2 ≤ left j i ∧ left j i ≤ s j i - 1 ∧
    0 ≤ y j i ∧ y j i * (mid j i - 1) ≤ mid j i ∧ mid j i - 1 ≤ poly (y j i)))) := by
  decide +kernel

private theorem vertex (hj : j < 4) (hi : i < 23) :
    buchstabF cBuchstab (s j i) ≤ (cap j i:ℝ) := by
  obtain ⟨ha,hb,hc⟩ := knots j (mem_range.mpr hj) i (mem_range.mpr hi)
  have hp : (0:ℝ) < s j i := by exact_mod_cast zero_lt_one.trans_le ha
  unfold cap
  split
  · rename_i h
    obtain ⟨hk,hn,hu⟩ := hc h
    have hn' : (0:ℝ) ≤ area j i := by exact_mod_cast hn
    have hJ : Article169.BE15.J ((s j i:ℝ)-1) ≤ (area j i:ℝ) := by
      have hc' : Article169.BE15.J (left j i) ≤ (Article169.BN05.area (idx j i):ℝ) :=
        Article169.BN05.integral_cap _ hk
      unfold area
      rcases hu with he|⟨hl,hr,hy,hv,hu⟩
      · rw [he,sub_self,zero_mul,add_zero]
        rwa [he,Rat.cast_sub,Rat.cast_one] at hc'
      have hl' : (2:ℝ) ≤ left j i := by exact_mod_cast hl
      have hr' := (Rat.cast_le (K := ℝ)).mpr hr
      have hy' : (0:ℝ) ≤ y j i := by exact_mod_cast hy
      have hv' := (Rat.cast_le (K := ℝ)).mpr hv
      have hu' := (Rat.cast_le (K := ℝ)).mpr hu
      unfold mid at hv' hu' ⊢
      unfold poly at hu'
      push_cast at hr' hv' hu' ⊢
      have ht := (log_le_iff_le_exp (by linarith only [hl',hr'] :
        (0:ℝ) < ((left j i:ℝ) + ((s j i:ℝ)-1))/2-1)).mpr
        (hu'.trans (sum_le_exp_of_nonneg hy' 8))
      exact (Article169.BE15.panel hl' hr' ht hv').trans (add_le_add hc' le_rfl)
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h.le) (by exact_mod_cast hb)]
    push_cast
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
      (div_nonneg cBuchstab_pos.le hp.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BP15.constant_upper hp.le)
        (by positivity))
  · rename_i h
    rw [buchstabF_on_zero_three _ hp (by exact_mod_cast le_of_not_gt h),add_zero,mul_one]
    push_cast
    exact div_le_div_of_nonneg_right BP15.constant_upper hp.le

private def special (b : Bool) (i : ℕ) := b && decide (i < 3)
private def p (b : Bool) (j i : ℕ) : ℚ :=
  if special b i then 0.4725 + e j else 0.2945
private def z (b : Bool) (i : ℕ) : ℚ := if special b i then 0 else 1
private def m (i : ℕ) := len i / w i
private def num (j i : ℕ) := (level j - e i)*cap j i
private def k (j i : ℕ) := (num j i - num j (i+1))/len i
private def v (j i : ℕ) := num j i + k j i*e i
private def c (j i : ℕ) := (v j i - level j*k j i)*(level j - 0.2945)/(level j - m i)^2
private def d (b : Bool) (j i : ℕ) :=
  if special b i then p b j i * (cap j i - cap j (i+1))/len i else k j i + c j i
private def a (b : Bool) (j i : ℕ) :=
  if special b i then p b j i*cap j i+d b j i*e i
  else 0.2945*k j i + v j i - d b j i * level j + 2*c j i * m i
private def amount (b : Bool) (j i : ℕ) :=
  (a b j i + 1/10^10)*w i - d b j i *
    (if 0 ≤ d b j i then len i - 1/10^10 else len i + 1/10^12)
private def row (b : Bool) (j : ℕ) : ℚ :=
  (((if b then [2548042390,2600867858,2658293570,2720448258]
     else [1838174200,1873941906,1913222997,1956068622] : List ℕ).getD j 0 : ℕ):ℚ)/10^10
private def grad (b : Bool) (j : ℕ) := (row b (j+1) - row b j)/len j
private def base (b : Bool) (j : ℕ) := row b j - grad b j*e j
private def total (b : Bool) :=
  ∑ j ∈ range 3, (base b j * w j + grad b j * (len j + 1/10^12))

private theorem rows : ∀ b ∈ [false,true], ∀ j ∈ range 4,
    (∑ i ∈ range 22, amount b j i) ≤ row b j := by decide +kernel

private theorem lineData : ∀ j ∈ range 4, ∀ i ∈ range 22,
    (2 ≤ s j (i+1) ∨ s j i ≤ 3) ∧
    num j i = v j i - k j i * e i ∧ num j (i+1) = v j i - k j i * e (i+1) ∧
    ∀ b ∈ [false,true], 0 ≤ a b j i ∧
    let g := d b j i - z b i * k j i
    let h := p b j i*k j i + z b i*v j i - a b j i - d b j i * level j
    let f := a b j i * level j - p b j i * v j i
    (0 ≤ g ∧ h = -2*g*m i ∧ f = g*m i^2) ∨
      (g ≤ 0 ∧ h = -g*(e i+e (i+1)) ∧ f = g*e i*e (i+1)) := by
  decide +kernel


private theorem casesB (b : Bool) : b ∈ [false,true] := by cases b <;> simp
private theorem grid : ∀ i ∈ range 22,
    100/1149 ≤ e i ∧ e i < e (i+1) ∧ e (i+1) ≤ 0.2945 ∧
    (i < 3 → e (i+1) ≤ 0.105) := by decide +kernel
private theorem anchors : ∀ b ∈ [false,true], ∀ j ∈ range 3,
    0 ≤ base b j ∧ 0 ≤ grad b j ∧
    row b j = base b j + grad b j * e j ∧
    row b (j+1) = base b j + grad b j * e (j+1) := by decide +kernel

private theorem bounds (hi : i < 22) :
    100/1149 ≤ (e i:ℝ) ∧ (e i:ℝ) < e (i+1) ∧ (e (i+1):ℝ) ≤ 0.2945 ∧
    (i < 3 → (e (i+1):ℝ) ≤ 0.105) := by
  obtain ⟨hl,hu,hv,hq⟩ := grid i (mem_range.mpr hi)
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at h₁ h₂
  refine ⟨h₁,by exact_mod_cast hu,h₂,fun h => ?_⟩
  have h₃ := (Rat.cast_le (K := ℝ)).mpr (hq h)
  push_cast at h₃
  exact h₃

/-- The delayed term gives a supporting line for the numerator, including
intervals crossing the junction at three. -/
theorem numerator {l x u A B : ℝ} (hl : 0 < l) (hx : l ≤ x) (hu : x ≤ u)
    (hw : 2 ≤ l ∨ u ≤ 3)
    (h₁ : l * buchstabF cBuchstab l ≤ A+B*l)
    (h₂ : u * buchstabF cBuchstab u ≤ A+B*u) :
    x * buchstabF cBuchstab x ≤ A+B*x := by
  rcases hw with h|h
  · rcases le_total (buchstabf cBuchstab (x-1)) B with hf|hf
    · linarith only [h₁,(buchstabF_sandwich cBuchstab_pos h hx).2,
        mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hx)]
    · linarith only [h₂,(buchstabF_sandwich cBuchstab_pos (h.trans hx) hu).1,
        mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hu)]
  have hp := hl.trans_le hx
  have ht := hp.trans_le hu
  rw [buchstabF_on_zero_three _ hl (hx.trans (hu.trans h)),mul_div_cancel₀ _ hl.ne'] at h₁
  rw [buchstabF_on_zero_three _ ht h,mul_div_cancel₀ _ ht.ne'] at h₂
  rw [buchstabF_on_zero_three _ hp (hu.trans h),mul_div_cancel₀ _ hp.ne']
  rcases le_total 0 B with hb|hb
  · linarith only [h₁,mul_le_mul_of_nonneg_left hx hb]
  · linarith only [h₂,mul_le_mul_of_nonpos_left hu hb]

private def F (r x : ℝ) := buchstabF cBuchstab ((0.499899-r-x)*11.49)
private def fee (b : Bool) (i : ℕ) (r x : ℝ) :=
  if special b i then 0.4725+r else 0.2945-x

private theorem affine (hj : j < 4) (hi : i < 22) {x : ℝ}
    (hl : (e i:ℝ) ≤ x) (hu : x ≤ (e (i+1):ℝ)) :
    ((level j:ℝ)-x)*F (e j) x ≤ (v j i:ℝ) - (k j i:ℝ)*x := by
  obtain ⟨hw,h₁,h₂,_⟩ := lineData j (mem_range.mpr hj) i (mem_range.mpr hi)
  have node (n : ℕ) (hn : n < 23) (h : num j n = v j i - k j i*e n) :
      (s j n:ℝ)*buchstabF cBuchstab (s j n) ≤
        11.49*((v j i:ℝ)-(k j i:ℝ)*level j) + (k j i:ℝ)*(s j n:ℝ) := by
    have hp : (1:ℝ) ≤ s j n := by
      exact_mod_cast (knots j (mem_range.mpr hj) n (mem_range.mpr hn)).1
    refine (mul_le_mul_of_nonneg_left (vertex hj hn) (zero_le_one.trans hp)).trans_eq ?_
    have he := congrArg (fun z : ℚ => (z:ℝ)) h
    unfold num at he
    unfold s
    push_cast at he ⊢
    linarith only [he]
  have hp : (1:ℝ) ≤ s j (i+1) := by
    exact_mod_cast (knots j (mem_range.mpr hj) (i+1) (mem_range.mpr (by omega))).1
  have h := numerator (zero_lt_one.trans_le hp)
    (show (s j (i+1):ℝ) ≤ ((level j:ℝ)-x)*11.49 by unfold s; push_cast; linarith only [hu])
    (show ((level j:ℝ)-x)*11.49 ≤ (s j i:ℝ) by unfold s; push_cast; linarith only [hl])
    (by exact_mod_cast hw) (node _ (by omega) h₂) (node _ (by omega) h₁)
  rw [F,← show (level j:ℝ) = 0.499899 - (e j:ℝ) by unfold level; push_cast; rfl]
  linarith only [h]

/-- For the ordinary payment the remainder is a nonnegative square.
The constant-in-partner payment uses a product of distances to the ends. -/
private theorem quadratic {A D P Z V K L X M U T : ℝ}
    (hx : L ≤ X) (hy : X ≤ U)
    (h : let g := D-Z*K
         let f := A*T-P*V
         let h' := P*K+Z*V-A-D*T
         (0 ≤ g ∧ h' = -2*g*M ∧ f = g*M^2) ∨
         (g ≤ 0 ∧ h' = -g*(L+U) ∧ f = g*L*U)) :
    (P-Z*X)*(V-K*X) ≤ (A-D*X)*(T-X) := by
  dsimp only at h
  rcases h with ⟨hg,he,hf⟩|⟨hg,he,hf⟩
  · linarith only [congrArg (fun t : ℝ => t*X) he,hf,mul_nonneg hg (sq_nonneg (X-M))]
  · linarith only [congrArg (fun t : ℝ => t*X) he,hf,
      mul_nonpos_of_nonpos_of_nonneg hg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

private theorem tangent (b : Bool) (hj : j < 4) (hi : i < 22) {x : ℝ}
    (hl : (e i:ℝ) ≤ x) (hu : x ≤ (e (i+1):ℝ)) :
    fee b i (e j) x * (F (e j) x + 1/10^10) ≤
      ((a b j i:ℝ) + 1/10^10) - (d b j i:ℝ)*x := by
  have he : (e j:ℝ) ≤ 0.105 := by
    have h : ∀ j ∈ range 4, e j ≤ 0.105 := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr (h j (mem_range.mpr hj))
    push_cast at h'
    exact h'
  have hx := hu.trans (bounds hi).2.2.1
  have hy := (bounds hi).1.trans hl
  have hr := (bounds (show j < 22 by omega)).1
  have hp : 0 < (level j:ℝ)-x := by unfold level; push_cast; linarith only [he,hx]
  have hf : fee b i (e j) x = (p b j i:ℝ) - (z b i:ℝ)*x := by
    unfold fee p z
    split <;> push_cast <;> ring
  have hh : 0 ≤ fee b i (e j) x ∧ fee b i (e j) x ≤ 1 := by
    unfold fee
    split <;> constructor <;> linarith only [he,hx,hy,hr]
  have hq := ((lineData j (mem_range.mpr hj) i (mem_range.mpr hi)).2.2.2 b (casesB b)).2
  dsimp only at hq
  have h : fee b i (e j) x * F (e j) x ≤ (a b j i:ℝ) - (d b j i:ℝ)*x := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,mul_comm (F _ _)]
    refine (mul_le_mul_of_nonneg_left (affine hj hi hl hu) hh.1).trans ?_
    rw [hf]
    exact quadratic (M := (m i:ℝ)) hl hu (by dsimp only; exact_mod_cast hq)
  linarith only [h,hh.2]


private def cell (N i : ℕ) :=
  (primes (Cut.z N (e (i+1))) \ primes (Cut.z N (e i))).filter fun t => ¬t ∣ N
private def label (i : ℕ) := if i < 9 then i/3 else i-6

private theorem tile (hi : i < 9) : cell N i = Article169.BN05.tile N i := by
  have h : ∀ n ∈ range 10, e n = Article169.BN05.edge n := by decide +kernel
  rw [cell,h i (mem_range.mpr (by omega)),h (i+1) (mem_range.mpr (by omega))]
  rfl

private theorem tail (hn : threshold ≤ N) (hl : 9 ≤ i) (hi : i < 22) :
    cell N i = J12a.band N (i-6) := by
  rw [BD11.band_eq hn (by omega),cell,e,e,ite_eq_right (by omega),ite_eq_right (by omega),
    show i+1-6 = i-6+1 by omega]
  rfl

private theorem parent (hn : threshold ≤ N) (hi : i < 22) :
    cell N i ⊆ J12a.band N (label i) := by
  unfold label
  split
  · rename_i h
    rw [tile h]
    exact Article169.BN05.tile_band hn h
  · rw [tail hn (by omega) hi]

private theorem split3 (hn : threshold ≤ N) (hi : i < 3) (f : ℕ → ℝ) :
    (∑ q ∈ J12a.band N i, f q) = (∑ q ∈ cell N (3*i), f q) +
      (∑ q ∈ cell N (3*i+1), f q) + ∑ q ∈ cell N (3*i+2), f q := by
  have eq : ∀ n ∈ range 4, e (3*n) = Tables.edges.getD n 0 := by decide +kernel
  have he (n : ℕ) (h : n < 4) : Range52.edge n = (e (3*n):ℝ) := by
    rw [eq n (mem_range.mpr h)]
    rfl
  have sub (n : ℕ) (h : n < 22) :
      primes (Cut.z N (e n)) ⊆ primes (Cut.z N (e (n+1))) := by
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hp).1).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn' (bounds h).2.1.le))),(mem_filter.mp hp).2⟩
  have h₀ := sub (3*i) (by omega)
  have h₁ := sub (3*i+1) (by omega)
  have h₂ := sub (3*i+2) (by omega)
  rw [BD11.band_eq hn (by omega),he _ (by omega),he _ (by omega),
    show 3*(i+1) = 3*i+2+1 by omega]
  simp only [cell,sum_filter]
  rw [sum_sdiff_eq_sub ((h₀.trans h₁).trans h₂),sum_sdiff_eq_sub h₀,sum_sdiff_eq_sub h₁,
    sum_sdiff_eq_sub h₂]
  ring

private theorem partition (hn : threshold ≤ N) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, f i q) =
      ∑ i ∈ range 22, ∑ q ∈ cell N i, f (label i) q := by
  rw [show 16 = 3+13 by decide,show 22 = 9+13 by decide,sum_range_add,sum_range_add]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_)
  · have h0 := split3 hn (by decide : 0 < 3) (f 0)
    have h1 := split3 hn (by decide : 1 < 3) (f 1)
    have h2 := split3 hn (by decide : 2 < 3) (f 2)
    simp only [sum_range_succ,sum_range_zero,zero_add,h0,h1,h2]
    simp [label,add_assoc]
  · have h := mem_range.mp hi
    rw [tail hn (by omega) (by omega),label,ite_eq_right (by omega),
      show 9+i-6 = 3+i by omega]

open private Article169.BD11.inside from Route55.D11
private theorem location (hn : threshold ≤ N) (hq : q ∈ cell N i) :
    (e i:ℝ) ≤ V04.size N q ∧ V04.size N q ≤ e (i+1) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hp,hl,hu⟩ := Article169.BD11.inside (mem_filter.mp hq).1
  rw [V04.size,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),
    ← log_rpow (zero_lt_one.trans hN),← log_rpow (zero_lt_one.trans hN)]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hl),
    log_le_log (by exact_mod_cast hp.pos) (Nat.lt_ceil.mp hu).le⟩

private theorem moments (hn : threshold ≤ N) (hi : i < 22) :
    (∑ q ∈ cell N i, Z13.a q) ≤ (w i:ℝ) ∧
    (len i:ℝ) - 1/10^10 ≤ (∑ q ∈ cell N i, V04.size N q * Z13.a q) ∧
    (∑ q ∈ cell N i, V04.size N q * Z13.a q) ≤ (len i:ℝ)+1/10^12 := by
  have hl := (bounds hi).1
  have h := BG03.interval_lower hn (show 0.01 ≤ (e i:ℝ) by linarith only [hl]) (bounds hi).2.1.le
  simp only [Z13.a,mul_one_div,V04.size,len,Rat.cast_sub]
  refine ⟨?_,?_,?_⟩
  · by_cases ht : i < 9
    · rw [tile ht,w,ite_eq_left ht]
      exact Article169.BN05.tile_upper hn ht
    · rw [tail hn (by omega) hi,w,ite_eq_right ht]
      exact BL09.band_numeric hn (by omega)
  · simp_rw [div_right_comm (log _) (log N) _]
    rw [← sum_div,le_div_iff₀ (show (0:ℝ) < log N by linarith only [K15.huge hn])]
    unfold cell
    linarith only [h,K15.huge hn]
  · by_cases ht : i < 9
    · have eq : ∀ n ∈ range 10, e n = Article169.BN05.edge n := by decide +kernel
      rw [tile ht,eq _ (mem_range.mpr (by omega)),eq _ (mem_range.mpr (by omega))]
      exact Article169.BN05.moment hn ht
    · rw [tail hn (by omega) hi,e,e,ite_eq_right (by omega),ite_eq_right ht,
        show i+1-6 = i-6+1 by omega]
      exact BE15.moment hn (by omega)


private def value (b : Bool) (j i : ℕ) (x : ℝ) :=
  fee b i (e j) x * (F (e j) x + 1/10^10)

private theorem column (b : Bool) (hn : threshold ≤ N) (hj : j < 4) (hi : i < 22) :
    (∑ q ∈ cell N i, value b j i (V04.size N q)*Z13.a q) ≤ (amount b j i:ℝ) := by
  obtain ⟨hw,hl,hu⟩ := moments hn hi
  have ha : (0:ℝ) ≤ a b j i := by
    exact_mod_cast ((lineData j (mem_range.mpr hj) i (mem_range.mpr hi)).2.2.2 b (casesB b)).1
  refine le_trans (b := ∑ q ∈ cell N i, (((a b j i:ℝ)+1/10^10)*Z13.a q -
    (d b j i:ℝ)*(V04.size N q * Z13.a q))) (sum_le_sum fun q hq => ?_) ?_
  · obtain ⟨hx,hy⟩ := location hn hq
    rw [← mul_assoc,← sub_mul]
    exact mul_le_mul_of_nonneg_right (tangent b hj hi hx hy)
      (Article169.BN15.local_pos hn (parent hn hi hq))
  rw [sum_sub_distrib,← mul_sum,← mul_sum,amount,Rat.cast_sub,Rat.cast_mul,Rat.cast_mul]
  refine sub_le_sub ?_ ?_
  · push_cast
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  · split
    · rename_i h
      push_cast
      exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast h)
    · rename_i h
      push_cast
      exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast le_of_not_ge h)

private def t (j : ℕ) (r : ℝ) := ((e (j+1):ℝ) - r)/(len j:ℝ)
private theorem blend (hj : j < 3) {r : ℝ}
    (hl : (e j:ℝ) ≤ r) (hu : r ≤ (e (j+1):ℝ)) :
    0 ≤ t j r ∧ t j r ≤ 1 ∧
    t j r*(e j:ℝ) + (1-t j r)*(e (j+1):ℝ) = r := by
  have hp : 0 < (e (j+1):ℝ) - e j := sub_pos.mpr (bounds (show j < 22 by omega)).2.1
  unfold t len
  rw [Rat.cast_sub]
  exact ⟨div_nonneg (sub_nonneg.mpr hu) hp.le,
    (div_le_one hp).mpr (by linarith only [hl]),
    by field_simp; ring⟩

private theorem interpolate (b : Bool) (hj : j < 3) (_hi : i < 22) {r x : ℝ}
    (hl : (e j:ℝ) ≤ r) (hu : r ≤ (e (j+1):ℝ)) (hx : x ≤ 0.2945) :
    fee b i r x * (F r x + 1/10^10) ≤
      t j r*value b j i x + (1-t j r)*value b (j+1) i x := by
  obtain ⟨h₀,h₁,h₂⟩ := blend hj hl hu
  have ⟨he,hg,_,hk⟩ := bounds (show j < 22 by omega)
  have ht := hk hj
  let l := (0.499899-(e (j+1):ℝ)-x)*11.49
  let u := (0.499899-(e j:ℝ)-x)*11.49
  have ha : 1 ≤ l := by unfold l; linarith only [ht,hx]
  have hab : l < u := by unfold l u; linarith only [hg]
  have hb : u-l ≤ 1 := by unfold l u; linarith only [ht,he]
  have hv := BP15.secant ha hab hb h₀ h₁
  rw [show l+t j r*(u-l) = (0.499899-r-x)*11.49 by unfold l u; linarith only [h₂]] at hv
  have hfac : F r x + 1/10^10 ≤
      t j r*(F (e j) x+1/10^10) + (1-t j r)*(F (e (j+1)) x+1/10^10) := by
    unfold F
    unfold l u at hv
    linarith only [hv]
  have hf : 0 ≤ fee b i r x := by
    unfold fee
    split <;> linarith only [he,hl,hx]
  refine (mul_le_mul_of_nonneg_left hfac hf).trans ?_
  unfold value fee
  split
  · have hd : F (e j) x ≤ F (e (j+1)) x :=
      buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr (zero_lt_one.trans_le ha))
        (Set.mem_Ioi.mpr ((zero_lt_one.trans_le ha).trans hab)) hab.le
    have hh := mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr hl)) (sub_nonneg.mpr hd)
    linarith only [hh,congrArg (fun y : ℝ => y * (F (e (j+1)) x+1/10^10)) h₂]
  · exact le_of_eq (by ring)

private def tax (b : Bool) (N i r q : ℕ) : ℝ :=
  if b && decide (i = 0) then 0.4725+V04.size N r else Base57.pay N q
private def main (b : Bool) (N i r q : ℕ) :=
  tax b N i r q * BN15.actual N r q * Z13.a q

open private Article169.BN15.param from Route58.N15
private theorem atSize (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N i) :
    BN15.actual N r q ≤ F (V04.size N r) (V04.size N q) + 1/10^10 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  have hx : V04.size N q < 0.2945 :=
    (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).2
  let u := 0.499899 - V04.size N r - V04.size N q
  have hu : ordinary ≤ u := by unfold u ordinary; linarith only [hx,(BM19.band_size hr).2]
  have pow (p : ℕ) (h : (0:ℝ) < p) : (N:ℝ)^V04.size N p = p := by
    rw [V04.size,rpow_def_of_pos hp,mul_div_cancel₀ _ (log_pos hN).ne',exp_log h]
  have he : (N:ℝ)^u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    unfold u
    rw [rpow_sub hp,rpow_sub hp,pow r hr',pow q hq',div_div]
  rw [BN15.actual,← he,Article169.BN15.param hn hu]
  refine add_le_add le_rfl ?_
  rw [S12.preGen_error]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))

private theorem tax_bounds (b : Bool) (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N i) : 0 ≤ tax b N i r q ∧ tax b N i r q ≤ 1 := by
  obtain ⟨hl,hu⟩ := BM19.band_size hr
  have he : 100/1149 ≤ V04.size N q :=
    (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).1
  unfold ordinary at hl
  unfold tax
  split
  · constructor <;> linarith only [hl,hu]
  · refine ⟨BG01.pay_nonneg _ _,?_⟩
    rw [BG01.pay_eq hn (mem_filter.mp hq).1,Base57.y]
    linarith only [he]

private theorem perAnchor (b : Bool) (hn : threshold ≤ N) (hj : j < 3) (hr : r ∈ cell N j) :
    (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, main b N i r q) ≤
      (base b j:ℝ) + (grad b j:ℝ) * V04.size N r := by
  have h0 : r ∈ J12a.band N 0 := by
    have h := parent hn (show j < 22 by omega) hr
    rwa [label,ite_eq_left (by omega),Nat.div_eq_of_lt hj] at h
  obtain ⟨hl,hu⟩ := location hn hr
  obtain ⟨ht,hv,he⟩ := blend hj hl hu
  have rowBound (k : ℕ) (hk : k < 4) :
      (∑ i ∈ range 22, ∑ q ∈ cell N i, value b k i (V04.size N q)*Z13.a q) ≤ (row b k:ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (rows b (casesB b) k (mem_range.mpr hk))
    rw [Rat.cast_sum] at h
    exact (sum_le_sum fun i hi => column b hn hk (mem_range.mp hi)).trans h
  have h := add_le_add (mul_le_mul_of_nonneg_left (rowBound j (by omega)) ht)
    (mul_le_mul_of_nonneg_left (rowBound (j+1) (by omega)) (sub_nonneg.mpr hv))
  refine le_trans ?_ (h.trans_eq ?_)
  · rw [partition hn (fun i q => main b N i r q),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have hi' := mem_range.mp hi
    have hq' := parent hn hi' hq
    have hx := (location hn hq).2.trans (bounds hi').2.2.1
    have hf := mul_le_mul_of_nonneg_left (atSize hn h0 hq') (tax_bounds b hn h0 hq').1
    have ht' : tax b N (label i) r q = fee b i (V04.size N r) (V04.size N q) := by
      have eq : label i = 0 ↔ i < 3 := by unfold label; split <;> omega
      cases b <;> by_cases h : i < 3 <;> simp [tax,fee,special,eq,h,BG01.pay_eq hn (mem_filter.mp hq').1,Base57.y]
    conv_rhs at hf => rw [ht']
    refine (mul_le_mul_of_nonneg_right (hf.trans (interpolate b hj hi' hl hu hx))
      (Article169.BN15.local_pos hn hq')).trans_eq ?_
    ring
  · obtain ⟨_,_,h₁,h₂⟩ := anchors b (casesB b) j (mem_range.mpr hj)
    rw [h₁,h₂]
    push_cast
    linarith only [congrArg (fun y : ℝ => (grad b j:ℝ)*y) he]


private def model (b : Bool) (N i : ℕ) (x : ℕ × ℕ) :=
  Z13.a x.1 * main b N i x.1 x.2

private theorem integrated (b : Bool) (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ x ∈ Anchor57.pairs N i, model b N i x) ≤ (total b:ℝ) := by
  let G (r : ℕ) := Z13.a r * ∑ i ∈ range 16, ∑ q ∈ J12a.band N i, main b N i r q
  have hh : (∑ i ∈ range 16, ∑ x ∈ Anchor57.pairs N i, model b N i x) ≤
      ∑ r ∈ J12a.band N 0, G r := by
    unfold G
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have h : (∑ x ∈ Anchor57.pairs N i, model b N i x) ≤
        ∑ x ∈ J12a.band N 0 ×ˢ J12a.band N i, model b N i x := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => ?_
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mul_nonneg (Article169.BN15.local_pos hn hr)
        (mul_nonneg (mul_nonneg (tax_bounds b hn hr hq).1
          (BN15.factor hn (mem_range.mp hi) hr hq).1) (Article169.BN15.local_pos hn hq))
    rw [sum_product] at h
    exact h
  have hs : (∑ r ∈ J12a.band N 0, G r) = ∑ j ∈ range 3, ∑ r ∈ cell N j, G r := by
    rw [split3 hn (by decide : 0 < 3)]
    simp [sum_range_succ]
  rw [hs] at hh
  unfold total
  rw [Rat.cast_sum]
  refine hh.trans (sum_le_sum fun j hj => ?_)
  have hj' := mem_range.mp hj
  have hj'' : j < 22 := by omega
  obtain ⟨hw,_,hu⟩ := moments hn hj''
  obtain ⟨hb,hg,_⟩ := anchors b (casesB b) j hj
  have hb' : (0:ℝ) ≤ base b j := by exact_mod_cast hb
  have hg' : (0:ℝ) ≤ grad b j := by exact_mod_cast hg
  push_cast
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hw hb')
    (mul_le_mul_of_nonneg_left hu hg'))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  exact (mul_le_mul_of_nonneg_left (perAnchor b hn hj' hr)
    (Article169.BN15.local_pos hn (parent hn hj'' hr))).trans_eq (by ring)

private def maxTax (b : Bool) : ℝ := if b then 0.5775 else 0.207468
private def raw (b : Bool) (N i : ℕ) :=
  ∑ x ∈ Anchor57.pairs N i, tax b N i x.1 x.2 * Anchor57.actual N x

open private Article169.BM15.discrepancy from Route57.M15
private theorem compare (b : Bool) (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    raw b N i ≤ 12.902353 * H N * (∑ x ∈ Anchor57.pairs N i, model b N i x) +
      maxTax b * (6 * Charge55.totalErr N) := by
  have hu : 0 ≤ maxTax b := by cases b <;> norm_num [maxTax]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (BM15.error hn he hi) hu))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have ht : tax b N i x.1 x.2 ≤ maxTax b := by
    have h := (BM19.band_size hr).2
    have hl : 100/1149 ≤ V04.size N x.2 :=
      (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).1
    rw [tax,BG01.pay_eq hn (mem_filter.mp hq).1,Base57.y]
    cases b <;> simp only [maxTax,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,
      ite_true] <;> first | linarith only [hl] | split <;> linarith only [hl,h]
  let T : Finset ℕ := {x.1,x.2}
  have hlev : Kernel53.factor true N ordinary (BE07.radius N T) ≤ BN15.actual N x.1 x.2 := by
    unfold T
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have hc := Article169.BM04.price_pair hn he pr pq hne hlev (BN15.factor hn hi hr hq).1
  have ha : Anchor57.actual N x ≤
      Ideal53.price true N (modulus T) ordinary (BE07.radius N T) (T09.X N) +
      Article169.BM15.discrepancy N T := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus T) (BE07.radius N T)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := (tax_bounds b hn hr hq).1
  refine (mul_le_mul_of_nonneg_left ha hp).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left hc hp).trans_eq (by unfold model main Z13.a; ring)

private theorem cost (b : Bool) (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, raw b N i) ≤
      12.902353 * H N * (total b:ℝ) + 96 * maxTax b * Charge55.totalErr N := by
  refine (sum_le_sum fun _ hi => compare b hn he (mem_range.mp hi)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have hp := P13.hpos (above hn)
  exact add_le_add (mul_le_mul_of_nonneg_left (integrated b hn) (by positivity))
    (le_of_eq (by norm_num; ring))

theorem debit (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, Anchor57.paid N i) ≤
      0.45839597092 * H N + 19.916928 * Charge55.totalErr N := by
  have h := cost false hn he
  have hc : 12.902353 * total false ≤ (0.45839597092:ℚ) := by decide +kernel
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hc'
  change (∑ i ∈ range 16, raw false N i) ≤ _
  refine h.trans (add_le_add ?_ (le_of_eq ?_))
  · linarith only [mul_le_mul_of_nonneg_right hc' (P13.hpos (above hn)).le]
  · norm_num [maxTax]


private def repeatCost (N : ℕ) := ∑ x ∈ Anchor57.pairs N 0,
  (V04.size N x.1 + V04.size N x.2 - 0.1165) * Anchor57.actual N x

/-- Combining the three charges eliminates the partner exponent exactly
when both coordinates belong to the anchor band. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, Anchor57.paid N i) + Base59.multi N + 0.2945 * Anchor57.block N 0 ≤
      0.63651369853 * H N + 55.44 * Charge55.totalErr N := by
  have hx : (∑ i ∈ range 16, raw true N i) =
      (∑ i ∈ range 16, Anchor57.paid N i) + (repeatCost N + 0.2945 * Anchor57.block N 0) := by
    have hp (i : ℕ) : raw true N i = Anchor57.paid N i +
        (if i = 0 then repeatCost N + 0.2945 * Anchor57.block N 0 else 0) := by
      by_cases h : i = 0
      · subst i
        rw [ite_eq_left rfl,raw,Anchor57.paid,repeatCost,Anchor57.block,mul_sum,
          ← sum_add_distrib,← sum_add_distrib]
        refine sum_congr rfl fun x h => ?_
        have hq := (mem_product.mp (mem_filter.mp h).1).2
        rw [BG01.pay_eq hn (mem_filter.mp hq).1,Base57.y]
        simp only [tax,decide_true,Bool.true_and,ite_true]
        ring
      · simp [h,raw,tax,Anchor57.paid]
    simp_rw [hp]
    rw [sum_add_distrib,sum_ite_eq' _ 0,ite_eq_left (by decide)]
  have h := cost true hn he
  rw [hx] at h
  have hm : Base59.multi N ≤ repeatCost N := BP07.multi hn
  have hc : 12.902353 * total true ≤ (0.63651369853:ℚ) := by decide +kernel
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hc'
  rw [show maxTax true = 0.5775 by rfl] at h
  linarith only [h,hm,mul_le_mul_of_nonneg_right hc' (P13.hpos (above hn)).le]

private theorem credit (hn : threshold ≤ N) (he : Even N) :
    0.65980571509119 * H N - 0.849 * Charge55.totalErr N ≤
      Base58.bonus N + ∑ i ∈ range 16, Anchor57.paid N i := by
  have h := BP10.credit_lower hn he
  simp_rw [add_mul] at h
  rw [sum_add_distrib,← mul_sum] at h
  rw [Base58.bonus,BM19.boosted_mass,BM01.mass hn,Band55.count_band]
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [h,AnchorPrice57.scale hn he,P13.hpos (above hn)]

theorem bonus (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.20140974417 * H N < Base58.bonus N := by
  linarith only [credit hn he,debit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem combine (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.02329201656118 * H N + 0.2945 * J12a.bandCount N 0 < Base60.charge N := by
  have hs : (V20.survivors N).filter (fun p => (Anchor57.start N p).card = 1) ⊆
      Base59.single N ∪ (V20.survivors N \ Base57.clean N) := by
    intro p hp
    obtain ⟨h,hk⟩ := mem_filter.mp hp
    by_cases hc : p ∈ Base57.clean N
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,hk⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hc⟩)
  have hi := (BN07.isolate N).trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _)))
  rw [Nat.cast_add] at hi
  unfold Base60.charge
  linarith only [hi,BN09.exceptional_card hn,credit hn he,joint hn he,BP09.clean hn,
    Band55.small_error hn hb,P13.hpos (above hn),Shift59.identity N 0.2945,(Band59.bounds hn).2]


open private Article169.BP10.arg Article169.BP10.lower Article169.BP10.left_nodes
  Article169.BP10.third_node Article169.BP10.last_node from Route59.P10
open private Article169.BN05.tile_lower from Route58.N05
open private Article169.BE11.band_error from Route56.E11

private def low (N r : ℕ) := Kernel53.factor false N ordinary (BL18.radius N r) * Z13.a r

-- The same three intervals are used on the lower side of the isolation step.
private theorem slice (hn : threshold ≤ N) (hj : j < 3) {l u L U : ℝ}
    (hel : (e j:ℝ) = l) (heu : (e (j+1):ℝ) = u)
    (hlo : L ≤ Article169.BP10.lower l) (hhi : U ≤ Article169.BP10.lower u)
    (hLU : U ≤ L) (hL : 0 ≤ L) :
    (L + (L-U)/(u-l)*l)*((w j:ℝ)-2/10^9) - (L-U)/(u-l)*(u-l+1/10^12) ≤
      ∑ r ∈ cell N j, low N r := by
  have hj' : j < 22 := by omega
  have h9 : j < 9 := by omega
  obtain ⟨hl,hlu,_,hu⟩ := bounds hj'
  specialize hu hj
  rw [hel] at hl hlu
  rw [heu] at hlu hu
  have h₀ : (w j:ℝ)-2/10^9 ≤ ∑ r ∈ cell N j, Z13.a r := by
    rw [tile h9,w,ite_eq_left h9]
    exact Article169.BN05.tile_lower hn h9
  have h₁ := (moments hn hj').2.2
  rw [len,Rat.cast_sub,hel,heu] at h₁
  have hd := div_nonneg (sub_nonneg.mpr hLU) (sub_nonneg.mpr hlu.le)
  have hp : 0 ≤ l := by linarith only [hl]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h₀ (add_nonneg hL (mul_nonneg hd hp)))
    (mul_le_mul_of_nonneg_left h₁ hd)).trans ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have hr' := parent hn hj' hr
  rw [label,ite_eq_left h9,Nat.div_eq_of_lt hj] at hr'
  have hx := location hn hr
  rw [hel,heu] at hx
  let x := V04.size N r
  have hx₁ : l ≤ x := hx.1
  have hx₂ : x ≤ u := hx.2
  rw [← mul_assoc,← sub_mul,low]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (BP10.full_factor hn hr'))
    (Article169.BN15.local_pos hn hr')
  change L + (L-U)/(u-l)*l - (L-U)/(u-l)*x ≤ Article169.BP10.lower x
  have ha : 2 ≤ Article169.BP10.arg u := by unfold Article169.BP10.arg; linarith only [hu]
  have hb : Article169.BP10.arg u ≤ Article169.BP10.arg x := by
    unfold Article169.BP10.arg; linarith only [hx₂]
  have hc : Article169.BP10.arg x ≤ Article169.BP10.arg l := by
    unfold Article169.BP10.arg; linarith only [hx₁]
  have hpos : 0 < Article169.BP10.arg x := by linarith only [ha,hb]
  have h₃ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos ha hb).1
    (sub_nonneg.mpr hx₁)
  have h₄ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos (ha.trans hb) hc).2
    (sub_nonneg.mpr hx₂)
  have h₅ := mul_le_mul_of_nonneg_left hlo
    (mul_nonneg (sub_nonneg.mpr hx₂) (hpos.le.trans hc))
  have h₆ := mul_le_mul_of_nonneg_left hhi
    (mul_nonneg (sub_nonneg.mpr hx₁) (by linarith only [ha] : 0 ≤ Article169.BP10.arg u))
  have h₇ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂)) (sub_nonneg.mpr hLU)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlu)
  rw [show (u-l)*(L+(L-U)/(u-l)*l-(L-U)/(u-l)*x) = (u-x)*L + (x-l)*U by
    have hh := sub_pos.mpr hlu
    field_simp
    ring]
  apply le_of_mul_le_mul_left _ hpos
  unfold Article169.BP10.lower at h₅ h₆ ⊢
  unfold Article169.BP10.arg at h₃ h₄ h₅ h₆ ⊢
  linarith only [h₃,h₄,h₅,h₆,h₇]

private theorem lowerSum (hn : threshold ≤ N) :
    0.1868199957116 ≤ ∑ r ∈ J12a.band N 0, low N r := by
  have h₀ := slice hn (by decide : 0 < 3)
    (by norm_num [e,Article169.BN05.edge,List.getD] : (e 0:ℝ) = 100/1149)
    (by norm_num [e,Article169.BN05.edge,List.getD] : (e (0+1):ℝ) = 0.093)
    Article169.BP10.left_nodes.1 Article169.BP10.left_nodes.2 (by norm_num) (by norm_num)
  have h₁ := slice hn (by decide : 1 < 3)
    (by norm_num [e,Article169.BN05.edge,List.getD] : (e 1:ℝ) = 0.093)
    (by norm_num [e,Article169.BN05.edge,List.getD] : (e (1+1):ℝ) = 0.099)
    Article169.BP10.left_nodes.2 Article169.BP10.third_node (by norm_num) (by norm_num)
  have h₂ := slice hn (by decide : 2 < 3)
    (by norm_num [e,Article169.BN05.edge,List.getD] : (e 2:ℝ) = 0.099)
    (by norm_num [e,Article169.BN05.edge,List.getD] : (e (2+1):ℝ) = 0.105)
    Article169.BP10.third_node (Article169.BP10.last_node hn) (by norm_num) (by norm_num)
  rw [split3 hn (by decide : 0 < 3)]
  refine le_trans ?_ (add_le_add (add_le_add h₀ h₁) h₂)
  norm_num [w,Article169.BN05.width,List.getD]

theorem band (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    2.41041487978 * H N < J12a.bandCount N 0 := by
  let err (r : ℕ) := |Kernel53.test false N r ordinary (BL18.radius N r) (Kernel53.realAP N) -
    Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N)|
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := err) hs
    (fun _ _ _ => abs_nonneg _)).trans (Article169.BE11.band_error hn he _ (BD19.admissible hn))
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine lt_of_lt_of_le ?_ ((sub_le_sub (mul_le_mul_of_nonneg_left (lowerSum hn) hp) herr).trans ?_)
  · linarith only [AnchorPrice57.scale hn he,Band55.small_error hn hb,P13.hpos (above hn)]
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have pr := (Prime55.facts hn (hs hr)).1
  have h : BE11.base N * low N r = Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N) := by
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,BE11.base,low,Z13.a]
    ring
  rw [h,Prime55.count_eq]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    r (BL18.radius N r)).1
  unfold err
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.73315919865 * H N < Base60.charge N := by
  linarith only [combine hn he hb,band hn he hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → 0.73315919865 * H N < Base60.charge N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact residual hn he hb

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Shift59.shiftedNet N 0.2945 ≤ 0.73315721247 * H N)
    {b : ℝ} (hb' : Band59.index ≤ b) :
    (3439258:ℝ)/10^12 * H N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb'))
  have hu := residual hn he hb
  unfold Base60.charge at hu
  linarith only [hu,h,P13.hpos (above hn)]

end Article169.BQ15
