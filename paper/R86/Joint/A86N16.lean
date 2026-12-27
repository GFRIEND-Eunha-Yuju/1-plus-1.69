import Close85
import A79N11
import Page81
import A81N11

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical LSeries.notation
namespace Article169.A86N16
open Finset Real Wider51 LeanLab.PNTPort Product85
open A80N05 (Pair atMod active low packet)
open A81N05 (bad)
open ArithmeticFunction hiding log id
variable {N q d z : ℕ} {p : Pair} {ρ : ℂ} {a : ℕ → ℝ}

def mass (N d : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ q ∈ (moduli N).filter (d ∣ ·), a q / (q.totient:ℝ)

def regular (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  (region N).card * mass N 1 a +
    ∑ p ∈ low N N \ bad N, proj N p * mass N p.1 a

def exc (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ bad N, proj N p * mass N p.1 a

lemma low_of_bad (hp : p ∈ bad N) : p ∈ low N N :=
  (mem_filter.mp (mem_filter.mp hp).1).1

lemma candidate_of_bad (hp : p ∈ bad N) : ∃ ρ, Page81.Candidate N p ρ := by
  obtain ⟨h,ρ,hρ⟩ := mem_filter.mp hp
  exact ⟨ρ,h,hρ⟩

lemma small_eq (hq : q ∈ moduli N) :
    small N q = ∑ p ∈ low N N, if p.1 ∣ q then proj N p else 0 := by
  have hc : q.Coprime N := (mem_filter.mp (mem_filter.mp hq).1).2
  have e : (atMod (capN N) q).filter (fun p => ¬ U N < p.1) =
      (low N N).filter (fun p => p.1 ∣ q) := by
    ext p
    simp only [low,active,atMod,mem_filter,not_lt,U]
    exact ⟨fun ⟨⟨h,d⟩,b⟩ => ⟨⟨⟨h,hc.of_dvd_left d⟩,b⟩,d⟩,
      fun ⟨⟨⟨h,_⟩,b⟩,d⟩ => ⟨⟨h,d⟩,b⟩⟩
  rw [← sum_filter,← e,sum_filter]
  simp only [small,ite_not]

theorem decompose (N : ℕ) (a : ℕ → ℝ) :
    mainCost N a = regular N a + exc N a := by
  unfold regular exc
  rw [add_assoc,sum_sdiff (show bad N ⊆ low N N from fun _ h => low_of_bad h)]
  unfold mass mainCost
  simp only [sum_filter,one_dvd,ite_true,mul_sum]
  rw [sum_comm (s := low N N), ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [model,small_eq hq,add_div,mul_add,mul_div_assoc',mul_div_assoc',
    mul_sum,sum_div]
  congr 1
  · ring
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.1 ∣ q <;> simp [h]; ring

theorem single (hn : threshold ≤ N) (hc : Page81.Candidate N p ρ) :
    exc N a = proj N p * mass N p.1 a := by
  have hp : p ∈ bad N := mem_filter.mpr ⟨hc.1,ρ,hc.2⟩
  have e : bad N = {p} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => card_le_one.mp (A81N05.bad_card hn) r hr p hp,fun h => h ▸ hp⟩
  rw [exc,e,sum_singleton]

theorem mass_le (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1) (hd : 0 < d) :
    |mass N d a| ≤ 0.324021 * log N * (d.totient:ℝ)⁻¹ := by
  refine le_trans ?_ (A78N12.multiple_phi hn he hd)
  unfold mass
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q.totient:ℝ)⁻¹)
      (s := (moduli N).filter (d ∣ ·)) (t := A76N12.multiples N d)
      ?_ (fun _ _ _ => by positivity)))
  · intro q hq
    rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from Nat.cast_nonneg _),← one_div]
    exact div_le_div_of_nonneg_right (ha _ (mem_filter.mp hq).1) (by positivity)
  · intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩

theorem proj_le (N : ℕ) (p : Pair) : |proj N p| ≤ (region N).card := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [raw,norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)).trans ?_
  unfold twist
  refine (norm_sum_le _ _).trans ?_
  simpa using (sum_le_sum (s := region N) (fun r _ =>
    p.2.norm_le_one ((r.1*r.2:ℕ):ZMod p.1)))

lemma slice_of_bad (hp : p ∈ bad N) : p.1 ∈ slice N := by
  obtain ⟨h,hc⟩ := mem_filter.mp (mem_filter.mp (low_of_bad hp)).1
  obtain ⟨hl,hu,_⟩ := A80N05.in_packet.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (by decide) hl,hu⟩,hc⟩

theorem phi_floor (hn : threshold ≤ N) (he : Even N) (hp : p ∈ bad N) :
    5 * 10^98 ≤ (p.1.totient:ℝ) := by
  obtain ⟨ρ,hc⟩ := candidate_of_bad hp
  have hd : (10:ℝ)^100 ≤ p.1 := by exact_mod_cast Page81.large hn hc
  have hd0 : 0 < (p.1:ℝ) := lt_of_lt_of_le (by norm_num) hd
  have hlog := log_le_sub_one_of_pos (div_pos hd0 (by norm_num : (0:ℝ) < 10^100))
  rw [log_div hd0.ne' (by norm_num),log_pow] at hlog
  have hE := A79N11.euler (n := 256) he (slice_of_bad hp) (by decide)
  have h256 : log 256 ≤ 5.55 := by
    rw [show (256:ℝ) = 2^8 by norm_num,log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  norm_num only [Nat.cast_ofNat] at hlog hE
  have h10 : log 10 ≤ 9 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  by_contra! h
  have h' := mul_le_mul_of_nonneg_left h.le (show 0 ≤ log 256 + log p.1 / 256 + 2 by
    have := log_natCast_nonneg p.1
    positivity)
  linarith only [h',hE,h256,hd,hlog,h10]

theorem exc_le (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1) (hc : Page81.Candidate N p ρ) :
    |exc N a| ≤ (region N).card * (0.324021 * log N * (p.1.totient:ℝ)⁻¹) := by
  rw [single hn hc,abs_mul]
  exact mul_le_mul (proj_le _ _) (mass_le hn he ha
    (lt_of_lt_of_le (by norm_num) (Page81.large hn hc))) (abs_nonneg _) (by positivity)


open private Article169.Z12.triangular from Article169.Z12

set_option maxHeartbeats 330000
private lemma lower_mertens (hn : threshold ≤ N) :
    0.411747 * log N ≤
      ∑ n ∈ Ioc 0 ⌊exp (0.41175 * log N)⌋₊, Λ n / (n:ℝ) := by
  let m := ⌊exp (0.41175 * log N)⌋₊
  have hL := Grid80.tall hn
  have hm : 1 ≤ m := Nat.le_floor (by simp only [Nat.cast_one]; exact Real.one_le_exp (by linarith only [hL]))
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith only [hm1]
  have hlog : 0.41175 * log N ≤ 1 + log m := by
    have hm2 : exp (0.41175 * log N) < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    have h := log_le_log (exp_pos (0.41175 * log N))
      (show exp (0.41175 * log N) ≤ 2 * (m:ℝ) by
        linarith only [hm2,hm1])
    rw [log_exp,log_mul (by norm_num) hm0.ne'] at h
    linarith only [h, log_two_lt_d9]
  let k := ⌊(m:ℝ) / 10^6⌋₊
  have hk : (k:ℝ) ≤ (m:ℝ) / 10^6 := Nat.floor_le (by positivity)
  have hk' : k ≤ m := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hk,hm0])
  have hsum : ∑ i ∈ Ioc k m, 0.411748 * log N ≤ ∑ i ∈ Ioc 0 m, log (i:ℝ) := by
    refine (sum_le_sum (g := fun i : ℕ => log (i:ℝ)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
        (fun i _ _ => log_natCast_nonneg i))
    intro i hi
    have hi1 := (mem_Ioc.mp hi).1
    have hi0 : 0 < (i:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hi1)
    have hi' : (m:ℝ) / 10^6 < i :=
      lt_of_lt_of_le (Nat.lt_floor_add_one ((m:ℝ) / 10^6))
        (show (k:ℝ)+1 ≤ (i:ℝ) by exact_mod_cast (show k+1 ≤ i from hi1))
    have h := log_le_log hm0 ((div_lt_iff₀ (by norm_num : (0:ℝ)<10^6)).mp hi').le
    rw [log_mul hi0.ne' (by norm_num),log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,hlog,hL,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hk',
    Article169.Z12.triangular (le_refl m)] at hsum
  change _ ≤ ∑ n ∈ Ioc 0 m, Λ n / (n:ℝ)
  apply le_of_mul_le_mul_left _ hm0
  rw [mul_sum]
  refine le_trans ?_ (hsum.trans (sum_le_sum ?_))
  · have h := mul_le_mul_of_nonneg_right hk (log_natCast_nonneg N)
    linarith only [h,mul_nonneg hm0.le (log_natCast_nonneg N)]
  · intro i _
    exact (mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := m) (n := i)) (vonMangoldt_nonneg (n := i))).trans_eq
      (by ring)

def band (N : ℕ) := (OffDiagonal.outer N).filter (fun r : ℕ => log r ≤ 0.58825 * log N)

theorem band_le (hn : threshold ≤ N) :
    (∑ r ∈ band N, Λ r / (r:ℝ)) ≤ 0.176504 * log N := by
  let l := ⌊exp (0.41175 * log N)⌋₊
  let u := ⌊exp (0.58825 * log N)⌋₊
  have hL := Grid80.tall hn
  have hlu : l ≤ u := Nat.floor_mono (exp_le_exp.mpr (by linarith only [hL]))
  have hsub : band N ⊆ Ioc 0 u \ Ioc 0 l := by
    intro r hr
    obtain ⟨hr,hu⟩ := mem_filter.mp hr
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    have hr0 := (mem_filter.mp hr).2.pos
    have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr0
    refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hr0,Nat.le_floor
      ((log_le_iff_le_exp hp).mp hu)⟩,fun h => ?_⟩
    exact hl.not_ge ((log_le_iff_le_exp hp).mpr ((Nat.cast_le.mpr (mem_Ioc.mp h).2).trans
      (Nat.floor_le (exp_pos _).le)))
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))).trans ?_
  rw [sum_sdiff_eq_sub (Ioc_subset_Ioc le_rfl hlu)]
  have hu : 1 ≤ u := Nat.le_floor (by simp only [Nat.cast_one]; exact Real.one_le_exp (by linarith only [hL]))
  have hu' : log u ≤ 0.58825 * log N :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr hu)).mpr (Nat.floor_le (exp_pos _).le)
  have hl : 0.411747 * log N ≤ ∑ n ∈ Ioc 0 l, Λ n / (n:ℝ) := lower_mertens hn
  linarith only [hu',hL,hl,A81N05.mertens_upper u]

theorem prime_count {x : ℝ} (hx : 2 ≤ x) (hl : 10^38 ≤ log x)
    (s : Finset ℕ) (hs : ∀ t ∈ s, t.Prime ∧ (t:ℝ) ≤ x) :
    (s.card:ℝ) * log x ≤ 1.00002 * x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hl0 : 0 < log x := by linarith only [hl]
  let y := x / (10^6 * log x)
  have hy : 0 < y := by unfold y; positivity
  have hy' : log x ≤ 1.00001 * log y := by
    have h := log_le_sub_one_of_pos (div_pos hl0 (by norm_num : (0:ℝ) < 10^6))
    rw [log_div hl0.ne' (by norm_num),log_pow] at h
    unfold y
    rw [log_div hx0.ne' (by positivity),log_mul (by norm_num) hl0.ne',log_pow]
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith only [h,hl,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hs1 : (∑ t ∈ s, Λ t) ≤ 1.000001 * x := by
    have sub : s ⊆ Ioc 0 ⌊x⌋₊ := fun t ht =>
      mem_Ioc.mpr ⟨(hs t ht).1.pos,Nat.le_floor (hs t ht).2⟩
    have hv := (le_abs_self _).trans (A81N11.psi_fourteen hx hl)
    have hp : (10:ℝ)^6 ≤ log x ^ 14 :=
      le_trans (by norm_num : (10:ℝ)^6 ≤ 10^14)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hl] : (10:ℝ) ≤ log x) _)
    have h := div_le_div_of_nonneg_left hx0.le (by norm_num : (0:ℝ) < 10^6) hp
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    change Chebyshev.psi x ≤ _
    linarith only [hv,h]
  have hs2 : (∑ t ∈ s, if (t:ℝ) ≤ y then log x else 0) ≤ x / 10^6 := by
    have sub : s.filter (fun t : ℕ => (t:ℝ) ≤ y) ⊆ Ioc 0 ⌊y⌋₊ := by
      intro t ht
      exact mem_Ioc.mpr ⟨(hs t (mem_filter.mp ht).1).1.pos,Nat.le_floor (mem_filter.mp ht).2⟩
    have h := card_le_card sub
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans (Nat.floor_le hy.le)) hl0.le).trans_eq ?_
    unfold y
    field_simp
  have hs3 : ∑ _ ∈ s, log x ≤ ∑ t ∈ s, (1.00001 * Λ t + if (t:ℝ) ≤ y then log x else 0) := by
    refine sum_le_sum fun t ht => ?_
    split
    · exact le_add_of_nonneg_left (mul_nonneg (by norm_num) vonMangoldt_nonneg)
    · rename_i h
      rw [add_zero,vonMangoldt_apply_prime (hs t ht).1]
      exact hy'.trans (mul_le_mul_of_nonneg_left (log_le_log hy ((lt_of_not_ge h).le)) (by norm_num))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hs3
  linarith only [hs1,hs2,hs3,hx0]

def partners (N r : ℕ) := (OffDiagonal.outer N).filter (fun t => r*t ≤ N)

lemma admissible {r t : ℕ} (hr : r ∈ OffDiagonal.outer N) (ht : t ∈ partners N r) :
    r ∈ band N ∧ 0.41175 * log N < log ((N:ℝ) / r) := by
  obtain ⟨ht,h⟩ := mem_filter.mp ht
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hr).1).2.pos
  have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp ht).1).2.pos
  have h' : (r:ℝ)*t ≤ N := by exact_mod_cast h
  have hlog := log_le_log (mul_pos hr0 ht0) h'
  rw [log_mul hr0.ne' ht0.ne'] at hlog
  have hl := (mem_filter.mp ht).2
  exact ⟨mem_filter.mpr ⟨hr,by linarith only [hlog,hl]⟩,
    hl.trans_le (log_le_log ht0 ((le_div_iff₀ hr0).mpr (by rw [mul_comm]; exact h')))⟩

lemma per_row (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ band N) :
    (partners N r).card * (0.2422119375 * log N ^ 2) ≤
      1.00002 * N * (Λ r / (r:ℝ)) := by
  obtain ⟨hr,hu⟩ := mem_filter.mp hr
  have hl := (mem_filter.mp hr).2
  have hprime := (mem_filter.mp (mem_filter.mp hr).1).2
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hprime.pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  rw [vonMangoldt_apply_prime hprime]
  have hrlog := log_natCast_nonneg r
  by_cases h : (partners N r).Nonempty
  · obtain ⟨t,ht⟩ := h
    have hlog := (admissible hr ht).2
    have hL := Grid80.tall hn
    have hp := prime_count (x := (N:ℝ)/r)
      (by linarith only [hL,hlog,log_le_sub_one_of_pos (div_pos hN hr0)])
      (by linarith only [hL,hlog]) (partners N r) (by
        intro i hi
        obtain ⟨hi,hri⟩ := mem_filter.mp hi
        refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(le_div_iff₀ hr0).mpr ?_⟩
        rw [mul_comm]
        exact_mod_cast hri)
    have hh : 0.2422119375 * log N ^ 2 ≤ log ((N:ℝ)/r) * log r := by
      rw [log_div hN.ne' hr0.ne']
      linarith only [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hu)]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hp hrlog).trans_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    positivity

theorem region_bound (hn : threshold ≤ N) :
    (region N).card * log N ≤ 0.72874 * N := by
  have eq : ((region N).card:ℝ) = ∑ r ∈ band N, ((partners N r).card:ℝ) := by
    have h : (region N) = (band N ×ˢ OffDiagonal.outer N).filter (fun p => p.1 * p.2 ≤ N) := by
      ext ⟨r,t⟩
      simp only [region,mem_filter,mem_product]
      exact ⟨fun ⟨⟨hr,ht⟩,h⟩ => ⟨⟨(admissible hr (t := t) (mem_filter.mpr ⟨ht,h⟩)).1,ht⟩,h⟩,
        fun ⟨⟨hr,ht⟩,h⟩ => ⟨⟨(mem_filter.mp hr).1,ht⟩,h⟩⟩
    rw [h,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have h := sum_le_sum (fun r hr => per_row hn (r := r) hr)
  rw [←sum_mul,←mul_sum,←eq] at h
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  apply le_of_mul_le_mul_right _ hL
  linarith only [h,mul_le_mul_of_nonneg_left (band_le hn) (Nat.cast_nonneg N),
    mul_nonneg (Nat.cast_nonneg N) hL.le]


theorem exc_scaled (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1) (hc : Page81.Candidate N p ρ) :
    |exc N a| * (p.1.totient:ℝ) ≤ 0.23612706354 * N := by
  have hd : 0 < p.1 := lt_of_lt_of_le (by norm_num) (Page81.large hn hc)
  have ht : 0 < (p.1.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  refine (mul_le_mul_of_nonneg_right (exc_le hn he ha hc) ht.le).trans ?_
  rw [mul_assoc,mul_assoc (0.324021 * _),inv_mul_cancel₀ ht.ne',mul_one]
  linarith only [region_bound hn]

theorem all_weights (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1) :
    |mainCost N a - regular N a| ≤ (5:ℝ) * N / 10^100 := by
  rw [decompose,add_sub_cancel_left]
  by_cases h : (bad N).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨ρ,hc⟩ := candidate_of_bad hp
    linarith only [mul_le_mul_of_nonneg_left (phi_floor hn he hp) (abs_nonneg (exc N a)),
      exc_scaled hn he ha hc,Nat.cast_nonneg (α := ℝ) N]
  · rw [exc,not_nonempty_iff_eq_empty.mp h,sum_empty,abs_zero]
    positivity

open private Article169.A77N12.cn from A77N12

theorem exceptional_cases (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1) :
    |mainCost N a - regular N a| ≤ 0.00003578 * H N ∨
      ∃ p ρ, Page81.Candidate N p ρ ∧ 10^100 ≤ p.1 ∧
        5 * 10^98 ≤ (p.1.totient:ℝ) ∧ (p.1.totient:ℝ) < 10000 * log N ^ 2 ∧
        0.0000324 < |mass N p.1 a| * log N ∧
        mainCost N a = regular N a + proj N p * mass N p.1 a := by
  rw [decompose,add_sub_cancel_left]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hH : 0.66004 * (N:ℝ) ≤ H N * log N ^ 2 := by
    rw [H,div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N)
  rcases le_or_gt |exc N a| (0.00003578 * H N) with h|h
  · exact Or.inl h
  right
  have hne : (bad N).Nonempty := by
    by_contra h0
    rw [exc,not_nonempty_iff_eq_empty.mp h0,sum_empty,abs_zero] at h
    linarith only [h,P13.hpos (above hn)]
  obtain ⟨p,hp⟩ := hne
  obtain ⟨ρ,hc⟩ := candidate_of_bad hp
  have h' := mul_lt_mul_of_pos_right h (pow_pos hL 2)
  refine ⟨p,ρ,hc,Page81.large hn hc,phi_floor hn he hp,?_,?_,by rw [single hn hc]⟩
  · by_contra! hq
    linarith only [h',hH,exc_scaled hn he ha hc,
      mul_le_mul_of_nonneg_left hq (abs_nonneg (exc N a)),Nat.cast_nonneg (α:=ℝ) N]
  · by_contra! hm
    have h1 := mul_le_mul (region_bound hn) hm (mul_nonneg (abs_nonneg _) hL.le)
      (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (proj_le N p)
      (mul_nonneg (abs_nonneg (mass N p.1 a)) (sq_nonneg (log N)))
    rw [single hn hc,abs_mul] at h'
    linarith only [h1,h2,h',hH,Nat.cast_nonneg (α:=ℝ) N]


/-- Remove every modulus divisible by one prime factor of the conductor. -/
def avoid (r : ℕ) (a : ℕ → ℝ) (q : ℕ) : ℝ := if r ∣ q then 0 else a q

def divisorSum (N : ℕ) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ q ∈ moduli N, if q ∣ n then a q else 0

lemma div_payment {x : ℕ × ℕ} (hx : x ∈ region N) (a : ℕ → ℝ) :
    payment N a x = divisorSum N a (N - x.1*x.2) := by
  unfold payment divisorSum
  refine sum_congr rfl fun q _ => ?_
  have h : (N : ZMod q) = ((x.1*x.2:ℕ):ZMod q) ↔ q ∣ N - x.1*x.2 := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (mem_filter.mp hx).2]
  simp only [h]

private lemma misses {r : ℕ} (hr : r.Prime) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ¬ r ∣ i) : ¬ r ∣ ∏ i ∈ s, i := by
  induction s using Finset.induction_on with
  | empty => simpa using hr.not_dvd_one
  | @insert t s ht ih =>
    rw [prod_insert ht]
    intro h
    rcases hr.dvd_mul.mp h with h|h
    · exact hs t (mem_insert_self _ _) h
    exact ih (fun i hi => hs i (mem_insert_of_mem hi)) h

/-- Erasure preserves the divisor-sum inequality, including at zero. -/
theorem erase_trace {r : ℕ} (hr : r.Prime) (N n : ℕ) :
    ∃ m : ℕ, m ∣ n ∧ ¬ r ∣ m ∧
      ∀ a, divisorSum N (avoid r a) n = divisorSum N a m := by
  let S := (moduli N).filter fun q => ¬ r ∣ q
  let P := ∏ q ∈ S, q
  have hP : ¬ r ∣ P := misses hr S (fun _ h => (mem_filter.mp h).2)
  let m := Nat.gcd n P
  have hm : ¬ r ∣ m := fun h => hP (dvd_trans h (Nat.gcd_dvd_right _ _))
  refine ⟨m,Nat.gcd_dvd_left _ _,hm,fun a => ?_⟩
  unfold divisorSum
  refine sum_congr rfl fun q hq => ?_
  by_cases h : r ∣ q
  · have h' : ¬ q ∣ m := fun e => hm (dvd_trans h e)
    simp [avoid,h,h']
  · have hq' : q ∣ P := dvd_prod_of_mem (fun i : ℕ => i) (show q ∈ S from mem_filter.mpr ⟨hq,h⟩)
    simp [avoid,h,m,Nat.dvd_gcd_iff,hq']

theorem erase_upper {r : ℕ} (hr : r.Prime) (ha : Upper N z a)
    (hdiv : ∀ n : ℕ, 0 ≤ divisorSum N a n) :
    Upper N (max z r) (avoid r a) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    unfold avoid
    split
    · norm_num
    exact ha.unit q hq
  · intro x hx
    obtain ⟨m,_,_,h⟩ := erase_trace hr N (N-x.1*x.2)
    rw [div_payment hx,h]
    exact hdiv m
  · intro x hx hz
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    have hl := (max_lt_iff.mp hz).2
    have hu := ha.prime x (mem_filter.mpr ⟨hx,hp⟩) (max_lt_iff.mp hz).1
    rw [div_payment hx] at hu ⊢
    refine hu.trans_eq (sum_congr rfl fun q _ => ?_)
    by_cases hq : q ∣ N - x.1*x.2
    · have h : ¬ r ∣ q := fun h =>
        hl.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp (dvd_trans h hq))
      simp [avoid,h]
    simp [hq]

theorem erase_cost {r : ℕ} (hn : threshold ≤ N) (hc : Page81.Candidate N p ρ)
    (hr : r ∣ p.1) (a : ℕ → ℝ) :
    mainCost N (avoid r a) = regular N (avoid r a) := by
  have h : mass N p.1 (avoid r a) = 0 := by
    refine sum_eq_zero fun q hq => ?_
    simp [avoid,dvd_trans hr (mem_filter.mp hq).2]
  rw [decompose,single hn hc,h,mul_zero,add_zero]

def regularPrice (N z : ℕ) (a : ℕ → ℝ) :=
  (z:ℝ) + 1 + (regular N a + (N:ℝ)/(10^25 * log N ^ 4)) / 2

theorem erase_sieve {r : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hc : Page81.Candidate N p ρ) (hr : r.Prime) (hd : r ∣ p.1)
    (ha : Upper N z a) (hdiv : ∀ n : ℕ, 0 ≤ divisorSum N a n) :
    (OffDiagonal.count N:ℝ) ≤ regularPrice N (max z r) (avoid r a) := by
  have h := sieve hn he (erase_upper hr ha hdiv)
  rw [price,erase_cost hn hc hd] at h
  exact h


open private Article169.Q11.cast_totient_prod from Article169.Q11

private def mix (s : Finset ℕ) (a : ℕ → ℝ) (q : ℕ) :=
  a q * ∏ r ∈ s, if r ∣ q then ((r:ℝ)-1)⁻¹ else 1

private lemma mix_step {s : Finset ℕ} {r : ℕ} (hr : r ∉ s) (N n : ℕ) (a : ℕ → ℝ) :
    divisorSum N (mix (insert r s) a) n =
      ((r:ℝ)-1)⁻¹ * divisorSum N (mix s a) n +
      (1-((r:ℝ)-1)⁻¹) * divisorSum N (avoid r (mix s a)) n := by
  unfold divisorSum
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q ∣ n
  · by_cases h : r ∣ q <;> simp [hq,mix,prod_insert hr,h,avoid] <;> ring
  simp [hq]

private lemma mix_nonneg (hdiv : ∀ n, 0 ≤ divisorSum N a n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime) (n : ℕ) : 0 ≤ divisorSum N (mix s a) n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [show mix ∅ a = a from by funext q; simp [mix]]
    exact hdiv n
  | @insert r s hr ih =>
    have hp := hs r (mem_insert_self _ _)
    have hs' : ∀ t ∈ s, t.Prime := fun _ h => hs _ (mem_insert_of_mem h)
    have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hp.two_le
    have hl : 1 ≤ (r:ℝ)-1 := by linarith
    have hu := inv_le_one_of_one_le₀ hl
    obtain ⟨m,_,_,hm⟩ := erase_trace hp N n
    rw [mix_step hr,hm]
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith only [hl])) (ih hs' n))
      (mul_nonneg (sub_nonneg.mpr hu) (ih hs' m))

private lemma mix_mass {s : Finset ℕ} (hs : ∀ r ∈ s, r.Prime)
    (hsub : ∀ q ∈ moduli N, q.primeFactors ⊆ s)
    (hsq : ∀ q ∈ moduli N, a q ≠ 0 → Squarefree q) :
    mass N 1 a = divisorSum N (mix s a) 0 := by
  simp only [mass,divisorSum,sum_filter,one_dvd,dvd_zero,ite_true]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : a q = 0
  · simp [mix,h]
  have hsf := hsq q hq h
  have ht := Article169.Q11.cast_totient_prod q.primeFactors
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
  rw [Nat.prod_primeFactors_of_squarefree hsf] at ht
  have hq0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have eq : s.filter (· ∣ q) = q.primeFactors := by
    ext r
    rw [mem_filter]
    exact ⟨fun ⟨h1,h2⟩ => Nat.mem_primeFactors.mpr ⟨hs r h1,h2,hq0⟩,
      fun ht => ⟨hsub q hq ht,(Nat.mem_primeFactors.mp ht).2.1⟩⟩
  rw [mix,←prod_filter,eq,ht,div_eq_mul_inv,prod_inv_distrib]

/-- The extra cost in the principal coefficient has a relative bound,
even when log N exceeds every fixed power of the conductor. -/
theorem erase_mass {r : ℕ} (hr : r.Prime)
    (hdiv : ∀ n, 0 ≤ divisorSum N a n)
    (hsq : ∀ q ∈ moduli N, a q ≠ 0 → Squarefree q) :
    (1 - ((r:ℝ)-1)⁻¹) * mass N 1 (avoid r a) ≤ mass N 1 a := by
  let s := ((moduli N).biUnion Nat.primeFactors).erase r
  have hs : ∀ u ∈ s, u.Prime := by
    intro u hu
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp (mem_erase.mp hu).2
    exact (Nat.mem_primeFactors.mp hq).1
  have ht : ∀ u ∈ insert r s, u.Prime := by
    intro u hu
    rcases mem_insert.mp hu with h|h
    · exact h.symm ▸ hr
    exact hs u h
  have hsub : ∀ q ∈ moduli N, q.primeFactors ⊆ insert r s := by
    intro q hq u hu
    by_cases h : u = r
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,mem_biUnion.mpr ⟨q,hq,hu⟩⟩))
  have hsq' : ∀ q ∈ moduli N, avoid r a q ≠ 0 → Squarefree q := by
    intro q hq h
    exact hsq q hq (fun eq => h (by simp [avoid,eq]))
  have hmix : mix (insert r s) (avoid r a) = avoid r (mix s a) := by
    funext q
    by_cases hd : r ∣ q <;> simp [mix,avoid,hd,prod_insert (show r ∉ s from notMem_erase _ _)]
  rw [mix_mass ht hsub hsq',hmix,mix_mass ht hsub hsq,
    mix_step (show r ∉ s from notMem_erase _ _)]
  have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
  exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (by linarith only [h2]))
    (mix_nonneg hdiv s hs _))


private theorem primorial : (∏ r ∈ (range 251).filter Nat.Prime, r) < 10^100 := by
  decide +kernel

theorem large_factor_of_sq (hd : 10^100 ≤ d) (hsq : Squarefree d) :
    ∃ r, r.Prime ∧ 251 ≤ r ∧ r ∣ d := by
  by_contra! h
  have hsub : d.primeFactors ⊆ (range 251).filter Nat.Prime := by
    intro r hr
    obtain ⟨hp,hd',_⟩ := Nat.mem_primeFactors.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun hl => h r hp hl hd'),hp⟩
  have ht := prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hsub
  rw [Nat.prod_primeFactors_of_squarefree hsq] at ht
  have hg : 0 < ∏ r ∈ (range 251).filter Nat.Prime, r :=
    prod_pos (fun _ h => (mem_filter.mp h).2.pos)
  exact primorial.not_ge (hd.trans (Nat.le_of_dvd hg ht))

theorem mass_nonneg (hdiv : ∀ n, 0 ≤ divisorSum N a n)
    (hsq : ∀ q ∈ moduli N, a q ≠ 0 → Squarefree q) :
    0 ≤ mass N 1 a := by
  let s := (moduli N).biUnion Nat.primeFactors
  have hs : ∀ r ∈ s, r.Prime := by
    intro r hr
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hr
    exact (Nat.mem_primeFactors.mp hq).1
  rw [mix_mass hs (fun q hq _ h => mem_biUnion.mpr ⟨q,hq,h⟩) hsq]
  exact mix_nonneg hdiv s hs 0


/-- If a nonzero exception is visible to squarefree weights, a prime at
least 251 can be removed. The new weights are obtained by deletion alone. -/
theorem erase_visible (hn : threshold ≤ N) (ha : Upper N z a)
    (hdiv : ∀ n, 0 ≤ divisorSum N a n)
    (hsq : ∀ q ∈ moduli N, a q ≠ 0 → Squarefree q)
    (hne : exc N a ≠ 0) :
    ∃ r : ℕ, r.Prime ∧ 251 ≤ r ∧ (r:ℝ) ≤ U N ∧
      Upper N (max z r) (avoid r a) ∧ exc N (avoid r a) = 0 ∧
      249 * mass N 1 (avoid r a) ≤ 250 * mass N 1 a := by
  have hbad : (bad N).Nonempty := by
    by_contra h
    exact hne (by rw [exc,not_nonempty_iff_eq_empty.mp h,sum_empty])
  obtain ⟨p,hp⟩ := hbad
  obtain ⟨ρ,hc⟩ := candidate_of_bad hp
  have hsf : Squarefree p.1 := by
    by_contra h
    apply hne
    rw [single hn hc]
    have hz : mass N p.1 a = 0 := by
      refine sum_eq_zero fun q hq => ?_
      have h0 : a q = 0 := by
        by_contra h'
        exact h ((hsq _ (mem_filter.mp hq).1 h').squarefree_of_dvd (mem_filter.mp hq).2)
      rw [h0,zero_div]
    rw [hz,mul_zero]
  obtain ⟨r,hr,hl,hd⟩ := large_factor_of_sq (Page81.large hn hc) hsf
  have hp0 : 0 < p.1 := lt_of_lt_of_le (by norm_num) (Page81.large hn hc)
  have hrU : (r:ℝ) ≤ U N := (Nat.cast_le.mpr (Nat.le_of_dvd hp0 hd)).trans
    (mem_filter.mp (low_of_bad hp)).2
  refine ⟨r,hr,hl,hrU,erase_upper hr ha hdiv,?_,?_⟩
  · have h := erase_cost hn hc hd a
    rw [decompose] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  · have hnn : 0 ≤ mass N 1 (avoid r a) := by
      refine mass_nonneg (fun n => ?_) (fun q hq h =>
        hsq q hq (fun eq => h (by simp [avoid,eq])))
      obtain ⟨m,_,_,hm⟩ := erase_trace hr N n
      rw [hm]
      exact hdiv m
    have h1 : (251:ℝ) ≤ r := by exact_mod_cast hl
    have hh := one_div_le_one_div_of_le (show (0:ℝ) < 250 by norm_num)
      (show (250:ℝ) ≤ (r:ℝ)-1 by linarith only [h1])
    rw [one_div] at hh
    linarith only [erase_mass hr hdiv hsq,mul_le_mul_of_nonneg_right hh hnn]

/-- The nonprincipal regular terms are evaluated at the actual new weights.
The principal coefficient increases by at most the factor 250/249. -/
theorem cleaned (hn : threshold ≤ N) (he : Even N) (ha : Upper N z a)
    (hdiv : ∀ n, 0 ≤ divisorSum N a n)
    (hsq : ∀ q ∈ moduli N, a q ≠ 0 → Squarefree q) :
    ∃ b : ℕ → ℝ, Upper N (max z ⌊U N⌋₊) b ∧ (∀ q, b q = 0 ∨ b q = a q) ∧
      exc N b = 0 ∧ 249 * mass N 1 b ≤ 250 * mass N 1 a ∧
      Close83.rowBill N ≤ A85N05.other N + 18 *
        min (A85N05.limit N) (regularPrice N (max z ⌊U N⌋₊) b) := by
  have go (b : ℕ → ℝ) (hb : Upper N (max z ⌊U N⌋₊) b) (hx : exc N b = 0) :
      Close83.rowBill N ≤ A85N05.other N + 18 *
        min (A85N05.limit N) (regularPrice N (max z ⌊U N⌋₊) b) := by
    have h := Close85.product hn he hb
    rw [price,decompose,hx,add_zero] at h
    exact h
  have up {b : ℕ → ℝ} {y : ℕ} (hb : Upper N y b) (hy : y ≤ max z ⌊U N⌋₊) :
      Upper N (max z ⌊U N⌋₊) b :=
    ⟨hb.unit,hb.nn,fun x hx h => hb.prime x hx (hy.trans_lt h)⟩
  by_cases h : exc N a = 0
  · have hb := up ha (le_max_left _ _)
    exact ⟨a,hb,fun _ => .inr rfl,h,by linarith only [mass_nonneg hdiv hsq],go a hb h⟩
  obtain ⟨r,_,_,hr,hu,hx,hm⟩ := erase_visible hn ha hdiv hsq h
  have hb := up hu (max_le_max le_rfl (Nat.le_floor hr))
  exact ⟨avoid r a,hb,fun q => by unfold avoid; split <;> simp,hx,hm,go _ hb hx⟩


theorem cutoff_cost (hn : threshold ≤ N) :
    U N ≤ ((N:ℝ) / (10^25 * log N ^ 4)) / 10^25 := by
  have hL := Grid80.tall hn
  have hl : 0 < log N := by linarith only [hL]
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have h := log_le_sub_one_of_pos (div_pos hl (show (0:ℝ) < 100 by norm_num))
  rw [log_div hl.ne' (by norm_num)] at h
  rw [U,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity),←log_le_log_iff (by positivity) hn0]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  simp only [log_pow,Nat.cast_ofNat]
  linarith only [hL,h,log_le_sub_one_of_pos (show (0:ℝ)<100 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]

theorem cleaned_bill (hn : threshold ≤ N) (he : Even N) (ha : Upper N z a)
    (hdiv : ∀ n, 0 ≤ divisorSum N a n)
    (hsq : ∀ q ∈ moduli N, a q ≠ 0 → Squarefree q) :
    ∃ b : ℕ → ℝ, (∀ q, b q = 0 ∨ b q = a q) ∧ exc N b = 0 ∧
      Close83.rowBill N ≤ A85N05.other N + 18 * min (A85N05.limit N)
        ((z:ℝ) + 1 + (250/249 * (region N).card * mass N 1 a +
          (∑ p ∈ low N N \ bad N, proj N p * mass N p.1 b) +
          (1+2/10^25) * ((N:ℝ)/(10^25 * log N ^ 4))) / 2) := by
  obtain ⟨b,_,hb,hx,hm,h⟩ := cleaned hn he ha hdiv hsq
  refine ⟨b,hb,hx,h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by norm_num)))⟩
  have hu : 0 ≤ U N := (show (0:ℝ) ≤ 1 by norm_num).trans (sizeU hn)
  have hz : (↑(max z ⌊U N⌋₊):ℝ) ≤ (z:ℝ) + U N := by
    rw [Nat.cast_max]
    exact max_le (le_add_of_nonneg_right hu) ((Nat.floor_le hu).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  unfold regularPrice regular
  linarith only [hz,cutoff_cost hn,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (region N).card)]

#print axioms decompose
#print axioms region_bound
#print axioms exc_scaled
#print axioms all_weights
#print axioms exceptional_cases
#print axioms erase_sieve
#print axioms erase_mass
#print axioms erase_visible
#print axioms cleaned
#print axioms cleaned_bill
end Article169.A86N16
