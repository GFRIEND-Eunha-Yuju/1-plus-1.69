import Route56.E13

/-! A finite off-diagonal estimate with the upper endpoint charged separately.
A first moment of the prime measure pays for the omitted lower endpoint of
each row. The marked correction remains available on the entire active set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.BG13
open Finset Real OffDiagonal BE13
variable {N r : ℕ}

private def band (X : ℝ) := (⌊X⌋₊).primesLE \ (⌊X / 10^7⌋₊).primesLE

private theorem scale {X : ℝ} (hX : 10^60 ≤ X) :
    0.9383099 * X ≤ Chebyshev.theta X ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ X → Chebyshev.theta u ≤ 1.077*u + X/10^9 := by
  have h1 : 1 ≤ X := by linarith only [hX]
  have h0 := zero_lt_one.trans_le h1
  have hs : 10^30 ≤ √X := le_sqrt_of_sq_le (by linarith only [hX])
  have hsq := sq_sqrt h0.le
  have hr : 10^30 * √X ≤ X := by
    simpa only [mul_self_sqrt h0.le] using mul_le_mul_of_nonneg_right hs (sqrt_nonneg X)
  have hl : log X < √X / 10^8 := by
    apply (log_lt_iff_lt_exp h0).mpr
    have h := pow_div_factorial_le_exp (√X / 10^8) (by positivity) 3
    norm_num [Nat.factorial] at h
    linarith only [h,hsq,mul_le_mul_of_nonneg_right hs (sq_nonneg (√X)),h0]
  constructor
  · linarith only [Z12.psi_lower h0.le, Chebyshev.psi_sub_theta_le h1, hr, hsq,
      mul_le_mul_of_nonneg_left hl.le (sqrt_nonneg X),h0]
  intro u hu hu'
  linarith only [Chebyshev.theta_le_psi u,Z12.psi_upper hu,sqrt_le_sqrt hu',hr,h0]

/-- Upper bound for the integral of the prime counting weight up to T. -/
private theorem layer {X T : ℝ} (hX : 10^60 ≤ X) (ht : 0 < T) (htx : T ≤ X) :
    (∑ p ∈ (⌊T⌋₊).primesLE, log p * (T - p)) ≤ 1.077*T^2/2 + X/10^9*T := by
  have h := M60.layer_integrable (⌊T⌋₊).primesLE (fun p => log p) (fun p => (p:ℝ)) T 1
  have e := M60.layer_integral (⌊T⌋₊).primesLE (fun p => log p) (fun p => (p:ℝ))
    ht (le_refl 1) (fun p hp => ⟨Nat.cast_nonneg p,
      (Nat.le_floor_iff ht.le).mp (Nat.le_of_mem_primesLE hp)⟩)
  norm_num only [Nat.cast_one,Nat.sub_self,pow_zero,one_mul,pow_one] at h e
  rw [← e]
  have hc : Continuous (fun t : ℝ => 1.077*t + X/10^9) := by fun_prop
  refine (intervalIntegral.integral_mono_on ht.le h (hc.intervalIntegrable _ _) ?_).trans_eq ?_
  · intro u hu
    have he : (⌊T⌋₊).primesLE.filter (fun p : ℕ => (p:ℝ) ≤ u) = (⌊u⌋₊).primesLE := by
      ext p
      rw [mem_filter, ← Nat.le_floor_iff hu.1, Nat.mem_primesLE,Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (Nat.floor_mono hu.2),h.2⟩,h.1⟩⟩
    rw [← sum_filter, he, ← Chebyshev.theta_eq_sum_primesLE]
    exact (scale hX).2 u hu.1 (hu.2.trans htx)
  · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring

/-- Truncating the linear weight at 0.871 X improves the moment lower bound. -/
theorem prime_moment {X : ℝ} (hX : 10^60 ≤ X) :
    0.408738*X^2 ≤ ∑ p ∈ band X, log p * p := by
  have h0 : 0 < X := by linarith only [hX]
  let T := 0.871*X
  have ht : 0 < T := by unfold T; positivity
  have htx : T ≤ X := by unfold T; linarith only [h0]
  have hm : 0.938309 * X ≤ ∑ p ∈ band X, log p := by
    have hu : X / 10^7 ≤ X := by linarith only [h0]
    rw [band,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hu)),
      ← Chebyshev.theta_eq_sum_primesLE, ← Chebyshev.theta_eq_sum_primesLE]
    linarith only [(scale hX).1,(scale hX).2 _ (by positivity) hu,h0]
  have hl := layer hX ht htx
  let f (p : ℕ) := log p * (T - p)
  let s := (band X).filter (fun p : ℕ => (p:ℝ) ≤ T)
  have sub : s ⊆ (⌊T⌋₊).primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (mem_filter.mp hp).2,Nat.prime_of_mem_primesLE
      (mem_sdiff.mp (mem_filter.mp hp).1).1⟩
  have ha : (∑ p ∈ band X, f p) ≤ ∑ p ∈ s, f p := by
    unfold s
    rw [sum_filter]
    refine sum_le_sum fun p _ => ?_
    split
    · exact le_rfl
    · rename_i h
      exact mul_nonpos_of_nonneg_of_nonpos (log_natCast_nonneg _) (sub_nonpos.mpr (lt_of_not_ge h).le)
  have hb := ha.trans ((sum_le_sum_of_subset_of_nonneg sub
    (fun p hp _ => mul_nonneg (log_natCast_nonneg p)
      (sub_nonneg.mpr ((Nat.le_floor_iff ht.le).mp (Nat.le_of_mem_primesLE hp))))).trans hl)
  simp only [f,mul_sub,sum_sub_distrib,← sum_mul] at hb
  have hk := mul_le_mul_of_nonneg_right hm ht.le
  unfold T at hb hk
  linarith only [hb,hk,sq_nonneg X]

private theorem logs (hr : r ∈ U15.rows N) :
    0.41175 * log N < log r ∧ log r < log N / 2 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have h := log_lt_log (by positivity) (show (r : ℝ)^2 < N by
    exact_mod_cast (mem_filter.mp hr).2)
  rw [log_pow, Nat.cast_ofNat] at h
  exact ⟨(mem_filter.mp (mem_filter.mp hr).1).2, by linarith only [h]⟩

private theorem large (hn : threshold ≤ N) : 1 ≤ log N := by
  linarith only [Sector.at_tower hn]

private def cut (N : ℕ) (a : ℝ) := (⌊exp (a * log N)⌋₊).primesLE
private def strip (N : ℕ) := cut N 0.5 \ cut N 0.411764013840016
private def x (N p : ℕ) := log p / log N - 0.411764013840016
private def w (N p : ℕ) := log p / (p:ℝ) / log N

private theorem cut_mem {p : ℕ} {a : ℝ} (hp : p.Prime) :
    p ∈ cut N a ↔ log p ≤ a * log N := by
  rw [cut,Nat.mem_primesLE, and_iff_left hp, Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (show (0:ℝ) < p by exact_mod_cast hp.pos)]

private theorem strip_mem (hn : threshold ≤ N) (hr : r ∈ strip N) :
    0 ≤ x N r ∧ x N r ≤ 0.088235986159984 := by
  have hl := zero_lt_one.trans_le (large hn)
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hr
  have hp := Nat.prime_of_mem_primesLE h1
  have ha := (le_div_iff₀ hl).mpr (lt_of_not_ge (mt (cut_mem hp).mpr h2)).le
  have hb := (div_le_iff₀ hl).mpr ((cut_mem hp).mp h1)
  unfold x
  constructor <;> linarith only [ha,hb]

private theorem dist (hn : threshold ≤ N) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 0.088235986159984) :
    u - 1/10^32 ≤ (∑ p ∈ strip N, if x N p ≤ u then w N p else 0) ∧
    (∑ p ∈ strip N, if x N p ≤ u then w N p else 0) ≤ u + 1/10^32 := by
  have hl := zero_lt_one.trans_le (large hn)
  let a := (0.411764013840016:ℝ)
  have mono : Monotone (cut N) := fun _ _ h => Nat.primesLE_mono
    (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hl.le)))
  have hu' : a ≤ u+a := le_add_of_nonneg_left hu.1
  have hv : u+a ≤ 0.5 := by unfold a; linarith only [hu.2]
  have hset : (strip N).filter (fun p => x N p ≤ u) = cut N (u+a) \ cut N a := by
    ext p
    rw [strip,mem_filter,mem_sdiff,mem_sdiff]
    constructor
    · rintro ⟨⟨h,k⟩,hx⟩
      exact ⟨(cut_mem (Nat.prime_of_mem_primesLE h)).mpr
        ((div_le_iff₀ hl).mp (sub_le_iff_le_add.mp hx)),k⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨mono hv h,k⟩,sub_le_iff_le_add.mpr ((div_le_iff₀ hl).mpr
        ((cut_mem (Nat.prime_of_mem_primesLE h)).mp h))⟩
  rw [← sum_filter,hset,sum_sdiff_eq_sub (mono hu')]
  simp only [w,← sum_div,← sub_div]
  change u - 1/10^32 ≤ (M50.F ((u+a)*log N) - M50.F (a*log N))/log N ∧
    (M50.F ((u+a)*log N) - M50.F (a*log N))/log N ≤ u + 1/10^32
  have hpos : 0 ≤ a*log N := by unfold a; positivity
  have hpos' := hpos.trans (mul_le_mul_of_nonneg_right hu' hl.le)
  obtain ⟨lo,hi⟩ := M59.F_bounds_five hpos
  obtain ⟨lo',hi'⟩ := M59.F_bounds_five hpos'
  rw [le_div_iff₀ hl, div_le_iff₀ hl]
  have hl' : 10 ≤ 1 / 10^32 * log N := by linarith only [K15.huge hn]
  constructor
  · refine le_trans ?_ (sub_le_sub lo' hi)
    linarith only [hl']
  · refine le_trans (sub_le_sub hi' lo) ?_
    linarith only [hl']

private def moment (N j : ℕ) := ∑ p ∈ strip N, w N p * (x N p)^j

private theorem interval_moment (s : Finset ℕ) {b : ℝ} (hbpos : 0 < b) (hb1 : b ≤ 1)
    (hs : ∀ p ∈ s, 0 ≤ x N p ∧ x N p ≤ b)
    (hd : ∀ u ∈ Set.Icc (0:ℝ) b,
      u - 1/10^32 ≤ (∑ p ∈ s, if x N p ≤ u then w N p else 0) ∧
      (∑ p ∈ s, if x N p ≤ u then w N p else 0) ≤ u + 1/10^32) (j : ℕ) :
    |(∑ p ∈ s, w N p * (x N p)^j) - b^(j+1)/((j:ℝ)+1)| ≤ 2/10^32 := by
  have hb0 := hbpos.le
  have hh := hd b ⟨hb0,le_rfl⟩
  have he : (∑ p ∈ s, if x N p ≤ b then w N p else 0) =
      ∑ p ∈ s, w N p := sum_congr rfl fun _ hp => ite_eq_left (hs _ hp).2
  rw [he] at hh
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero,mul_one,zero_add,pow_one,Nat.cast_zero,div_one,abs_le]
    constructor <;> linarith only [hh.1,hh.2]
  have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have h := M61.weighted_integral_error (T := b) hb0 hj' hd
    (M60.layer_integrable s (w N) (x N) b j)
  rw [M60.layer_integral _ _ _ hbpos hj' (fun _ hp => hs _ hp)] at h
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h
  have e : (j:ℝ)/((j:ℝ)+1)*b^(j+1) = b*b^j - b^(j+1)/((j:ℝ)+1) := by
    rw [pow_succ]
    field_simp
    ring
  rw [e,abs_le] at h
  have hb := pow_nonneg hb0 j
  have hu := pow_le_one₀ hb0 hb1 (n := j)
  change |(∑ p ∈ s, w N p * (x N p)^j) - b^(j+1)/((j:ℝ)+1)| ≤ 2/10^32
  rw [abs_le]
  constructor <;> linarith! only [h.1,h.2,mul_le_mul_of_nonneg_right hh.1 hb,
    mul_le_mul_of_nonneg_right hh.2 hb,hu]

private theorem moment_error (hn : threshold ≤ N) (j : ℕ) :
    |moment N j - 0.088235986159984^(j+1)/((j:ℝ)+1)| ≤ 2/10^32 := by
  exact interval_moment (strip N) (by norm_num) (by norm_num)
    (fun _ h => strip_mem hn h) (dist hn) j

private def poly (u : ℝ) : ℝ :=
  (74311965575729332722138652580503768129415776899570244284482835523048278464693263656207309113225787618632314189851999996387290316626910176559988514433455856747458230847750335947216353259510919402631779297215644079227914905086947158150579569647098301/10587911840678754238354031258495524525642395019531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^0 +
  (1155010655942480673594383796249453266063143039014525388458216295109800547838258710123731146207140571446439119915579963585848957113866010572819200558268399550017697669420306377706182799038101984412983563065980227466173428316221559466117/169406589450860067813664500135928392410278320312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^1 +
  (15007002032396137605840565797588730472186196535860187469047146838416961235442413051822494689981575899022519609609135162092508632282802967494867429347972341315469136444412715053711362354763418782840401315122781526443261117/338813178901720135627329000271856784820556640625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^2 +
  (32916215566119751315373428069680460175623538551456592851042790387063842642386169937169378580259159038956059278181561853029755728484921814464391533193632282189601838132380476549773319611487531387473652056117/1084202172485504434007452800869941711425781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^3 +
  (7610796962535045832952828479809642525684574761050485988021642604453331298113672250776581680757740414277025299502925891182365517554583017568134266643224551601224587913170162467782785567300957819/34694469519536141888238489627838134765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^4 +
  (180884670970786160618307566244897143602879950281828322012525583024907089658684460302554823740963096581713412769259055418939185792519698436932971411900691498941478737363349062796647/2775557561562891351059079170227050781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^5 +
  (22817221348240962312373027775082298528026234130141339697920087361569953851402846774858843512934143342240600107385162379995131245960988452538024216227223475649788141647/22204460492503130808472633361816406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^6 +
  (-68049621646907736402335263395571171580404472431667509819263890645419912236495923816711578020230567325899892423127630980819615084844752750063439575235269/355271367880050092935562133789062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^7 +
  (22141989499994242861266837666945752525557414192173708102866397738259835481736680605397178761043355907471905190461039936517339658148657449731/4547473508864641189575195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^8 +
  (-251080063473541190841974623703399893059787766422178108209153301210910017883419056529499871373905319349480681680978660634865269/72759576141834259033203125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^9 +
  (33743867654528291393011176026287805894418146411339734438785513384007130005081809546080577913142940010257547819731/1455191522836685180664062500000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^10 +
  (-451510538162878474331366658135602053052294838330312914756514915283799402982420190733601072960133353/23283064365386962890625000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * u^11 +
  (28947428629838034481141631279182050108512512188740167571481517418423356294312215211647/745058059692382812500000000000000000000000000000000000000000000000000000000000000:ℝ) * u^12 +
  (779615073935116180416506256612243074641349144489217371490768415305042819/2384185791015625000000000000000000000000000000000000000000000000000:ℝ) * u^13 +
  (-32425784626398508341761142049821868896251959821463601198883/19073486328125000000000000000000000000000000000000000:ℝ) * u^14 +
  (9248947502625670112868372905485804441507596117/1525878906250000000000000000000000000000:ℝ) * u^15 +
  (-2211908037534850479248636058608883/195312500000000000000000000:ℝ) * u^16 +
  (35390112245805893301/3125000000000:ℝ) * u^17

/-- The squared factor places four contact points inside the prime interval. -/
private theorem majorant {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 0.088235986159984) :
    1 ≤ (u + 0.411764013840016) * (1 - (u+0.411764013840016))^2 * poly u := by
  let v := 0.176471972319968 - 2*u
  have hv : v^2 ≤ 0.032 := by
    refine (pow_le_pow_left₀ (show 0 ≤ v by unfold v; linarith only [hu.2])
      (show v ≤ 0.176471972319968 by unfold v; linarith only [hu.1]) 2).trans (by norm_num)
  let f := ((801*v^2-1)/800 * ((101*v^2-1)/100) * ((51*v^2-1)/50) * ((33*v^2-1)/32))
  have h : 0 ≤ 84 - 2193*v^2 + 1909*v^4 := by linarith only [hv,sq_nonneg (v^2)]
  have e : (u + 0.411764013840016) * (1 - (u+0.411764013840016))^2 * poly u =
      1 + f^2 * ((84 - 2193*v^2 + 1909*v^4)/200) := by
    unfold poly f v
    ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (div_nonneg h (by norm_num)))

private theorem poly_nonneg {u : ℝ} (h : 0 ≤ u ∧ u ≤ 0.088235986159984) : 0 ≤ poly u :=
  (pos_of_mul_pos_right (zero_lt_one.trans_le (majorant h))
    (mul_nonneg (by linarith only [h.1]) (sq_nonneg _))).le

private theorem integrated (hn : threshold ≤ N) :
    (∑ p ∈ strip N, w N p * poly (x N p)) ≤ 0.65667980108567316 := by
  have e : (∑ p ∈ strip N, w N p * poly (x N p)) =
      (74311965575729332722138652580503768129415776899570244284482835523048278464693263656207309113225787618632314189851999996387290316626910176559988514433455856747458230847750335947216353259510919402631779297215644079227914905086947158150579569647098301/10587911840678754238354031258495524525642395019531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 0 +
      (1155010655942480673594383796249453266063143039014525388458216295109800547838258710123731146207140571446439119915579963585848957113866010572819200558268399550017697669420306377706182799038101984412983563065980227466173428316221559466117/169406589450860067813664500135928392410278320312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 1 +
      (15007002032396137605840565797588730472186196535860187469047146838416961235442413051822494689981575899022519609609135162092508632282802967494867429347972341315469136444412715053711362354763418782840401315122781526443261117/338813178901720135627329000271856784820556640625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 2 +
      (32916215566119751315373428069680460175623538551456592851042790387063842642386169937169378580259159038956059278181561853029755728484921814464391533193632282189601838132380476549773319611487531387473652056117/1084202172485504434007452800869941711425781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 3 +
      (7610796962535045832952828479809642525684574761050485988021642604453331298113672250776581680757740414277025299502925891182365517554583017568134266643224551601224587913170162467782785567300957819/34694469519536141888238489627838134765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 4 +
      (180884670970786160618307566244897143602879950281828322012525583024907089658684460302554823740963096581713412769259055418939185792519698436932971411900691498941478737363349062796647/2775557561562891351059079170227050781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 5 +
      (22817221348240962312373027775082298528026234130141339697920087361569953851402846774858843512934143342240600107385162379995131245960988452538024216227223475649788141647/22204460492503130808472633361816406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 6 +
      (-68049621646907736402335263395571171580404472431667509819263890645419912236495923816711578020230567325899892423127630980819615084844752750063439575235269/355271367880050092935562133789062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 7 +
      (22141989499994242861266837666945752525557414192173708102866397738259835481736680605397178761043355907471905190461039936517339658148657449731/4547473508864641189575195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 8 +
      (-251080063473541190841974623703399893059787766422178108209153301210910017883419056529499871373905319349480681680978660634865269/72759576141834259033203125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 9 +
      (33743867654528291393011176026287805894418146411339734438785513384007130005081809546080577913142940010257547819731/1455191522836685180664062500000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 10 +
      (-451510538162878474331366658135602053052294838330312914756514915283799402982420190733601072960133353/23283064365386962890625000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 11 +
      (28947428629838034481141631279182050108512512188740167571481517418423356294312215211647/745058059692382812500000000000000000000000000000000000000000000000000000000000000:ℝ) * moment N 12 +
      (779615073935116180416506256612243074641349144489217371490768415305042819/2384185791015625000000000000000000000000000000000000000000000000000:ℝ) * moment N 13 +
      (-32425784626398508341761142049821868896251959821463601198883/19073486328125000000000000000000000000000000000000000:ℝ) * moment N 14 +
      (9248947502625670112868372905485804441507596117/1525878906250000000000000000000000000000:ℝ) * moment N 15 +
      (-2211908037534850479248636058608883/195312500000000000000000000:ℝ) * moment N 16 +
      (35390112245805893301/3125000000000:ℝ) * moment N 17 := by
    simp only [moment,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold poly
    ring
  rw [e]
  have h0 := (abs_le.mp (moment_error hn 0)).2
  have h1 := (abs_le.mp (moment_error hn 1)).2
  have h2 := (abs_le.mp (moment_error hn 2)).2
  have h3 := (abs_le.mp (moment_error hn 3)).2
  have h4 := (abs_le.mp (moment_error hn 4)).2
  have h5 := (abs_le.mp (moment_error hn 5)).2
  have h6 := (abs_le.mp (moment_error hn 6)).2
  have h7 := (abs_le.mp (moment_error hn 7)).1
  have h8 := (abs_le.mp (moment_error hn 8)).2
  have h9 := (abs_le.mp (moment_error hn 9)).1
  have h10 := (abs_le.mp (moment_error hn 10)).2
  have h11 := (abs_le.mp (moment_error hn 11)).1
  have h12 := (abs_le.mp (moment_error hn 12)).2
  have h13 := (abs_le.mp (moment_error hn 13)).2
  have h14 := (abs_le.mp (moment_error hn 14)).1
  have h15 := (abs_le.mp (moment_error hn 15)).2
  have h16 := (abs_le.mp (moment_error hn 16)).1
  have h17 := (abs_le.mp (moment_error hn 17)).2
  norm_num only [Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

private def price (N r : ℕ) := ((N / r - r : ℕ):ℝ) / Selberg.G N r (L17.D N r 1)

private theorem row_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hk : r ∈ strip N) :
    ((N:ℝ)/r) / Selberg.G N r (L17.D N r 1) ≤ 16.0000000000000001 * H N * (w N r * poly (x N r)) := by
  have hl := zero_lt_one.trans_le (large hn)
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hg := Selberg.G_pos he (L17.pos hn hr le_rfl (large hn)) r
  have hx := strip_mem hn hk
  have h := majorant hx
  rw [show x N r + 0.411764013840016 = log r / log N from sub_add_cancel _ _] at h
  field_simp at h
  unfold H w
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_left (BE13.mass_lower hn he hr)
    (mul_nonneg (log_natCast_nonneg r) (poly_nonneg hx))]

open S15

/-- Charge the two-form endpoint to the reciprocal mass of this row. -/
private theorem row_corrected (hn : threshold ≤ N) (he : Even N)
    (hr : r ∈ U15.rows N) (z : ℕ) :
    ((Q16.Q N r).card:ℝ) + rebate N r z ≤
      price N r + L17.budget N 1 * (1 / (r:ℝ)) + 1 := by
  have hd := L17.pos hn hr le_rfl (large hn)
  let v := Selberg.plan he hd r
  have h := J18a.row_bound (mem_filter.mp hr).1 (s := U13.sievingPrimes r z)
    (filter_subset _ _) v
  rw [J18a.removed_eq] at h
  have hf := X05.form_le (mem_filter.mp hr).1 v
  unfold v at hf
  rw [Selberg.exact_main] at hf
  refine h.trans (add_le_add (hf.trans (add_le_add le_rfl ?_)) (by split <;> norm_num))
  have herr := Y09.endpoint_le (D := L17.D N r 1) v (by norm_num : (0:ℝ) ≤ 1)
    (fun _ hs => Selberg.weight_le he hs) (fun _ hs => (Y15.mem_family.mp hs).2)
  have hl := zero_lt_one.trans_le (large hn)
  have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd1 : (1:ℝ) ≤ L17.D N r 1 := by exact_mod_cast hd
  have hu : 1 + log (L17.D N r 1) ≤ log N := by
    have hlog := (L17.log_D hn hr le_rfl (large hn)).2
    rw [log_one] at hlog
    linarith only [hlog,log_nonneg (large hn),log_natCast_nonneg r,Sector.at_tower hn]
  have hb : (L17.D N r 1:ℝ) ≤ L17.radius N r 1 := Nat.floor_le (sqrt_nonneg _)
  rw [one_mul] at herr
  refine herr.trans ((pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (log_nonneg hd1))) (mul_le_mul hb hu
      (add_nonneg zero_le_one (log_nonneg hd1)) (sqrt_nonneg _)) 2).trans_eq ?_)
  rw [mul_pow,L17.radius,sq_sqrt (by positivity),L17.budget]
  field_simp

private theorem subset_corrected (hn : threshold ≤ N) (he : Even N)
    {s : Finset ℕ} (hs : s ⊆ U15.rows N) (z : ℕ) :
    (∑ r ∈ s, ((Q16.Q N r).card:ℝ)) + (∑ r ∈ s, rebate N r z) ≤
      (∑ r ∈ s, price N r) + 2/10^100 * H N := by
  have hl := zero_lt_one.trans_le (large hn)
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hb : 0 ≤ L17.budget N 1 := by unfold L17.budget; positivity
  have heps : L17.budget N 1 ≤ H N / 10^100 := by
    rw [L17.budget,H]
    field_simp
    linarith only [mul_le_mul (Sector.cn N).le (K15.huge hn) (by positivity)
      (show 0 ≤ CN N by linarith only [Sector.cn N])]
  have h := sum_le_sum (s := s) fun r hr => row_corrected hn he (hs hr) z
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,mul_one] at h
  have hc : (s.card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (Quadratic.rows_card hn)
  have hm : (∑ r ∈ s, 1 / (r:ℝ)) ≤ 0.19421 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (J18a.row_mass hn)
  linarith only [h,hc,heps,hb,mul_le_mul_of_nonneg_left hm hb]

private def top (N : ℕ) := exp (0.5 * log N)

private theorem top_sq (hn : threshold ≤ N) : top N ^ 2 = N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  rw [top,sq,← exp_add,show 0.5*log N + 0.5*log N = log N by ring,exp_log hN]

private theorem near_top (hn : threshold ≤ N) (hr : r ∈ band (top N)) :
    r ∈ strip N ∧ 7.9999 ≤ poly (x N r) := by
  obtain ⟨hu,hd⟩ := mem_sdiff.mp hr
  have hp := Nat.prime_of_mem_primesLE hu
  have hl := zero_lt_one.trans_le (large hn)
  have h0 : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have ht : top N / 10^7 < r := lt_of_not_ge fun h =>
    hd (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hp⟩)
  have hb := log_lt_log (by unfold top; positivity) ht
  rw [top,log_div (exp_pos _).ne' (by positivity),log_exp] at hb
  have hb' : 0.499999*log N ≤ log r := by
    rw [log_pow, Nat.cast_ofNat] at hb
    linarith only [hb,K15.huge hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hk : r ∈ strip N := mem_sdiff.mpr ⟨hu, fun h =>
    (show 0.411764013840016 * log N < log r by linarith only [hb',hl]).not_ge
      ((cut_mem hp).mp h)⟩
  refine ⟨hk,?_⟩
  have hx := strip_mem hn hk
  have h := majorant hx
  rw [show x N r + 0.411764013840016 = log r / log N from sub_add_cancel _ _] at h
  have h1 : log r / log N ≤ 0.5 := (div_le_iff₀ hl).mpr ((cut_mem (a:=0.5) hp).mp hu)
  have h2 := (le_div_iff₀ hl).mpr hb'
  have h3 := mul_le_mul h1 (pow_le_pow_left₀ (by linarith only [h1] : 0 ≤ 1 - log r/log N)
    (by linarith only [h2] : 1 - log r/log N ≤ 0.500001) 2) (sq_nonneg _) (by norm_num)
  linarith only [h,mul_le_mul_of_nonneg_right h3 (poly_nonneg hx),poly_nonneg hx]

private def full (N r : ℕ) := 16.0000000000000001 * H N * (w N r * poly (x N r))
private def loss (N r : ℕ) := full N r * ((r:ℝ)^2 / N)

private theorem endpoints (hn : threshold ≤ N) (hr : r ∈ strip N) :
    0 ≤ loss N r ∧ loss N r ≤ full N r := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have h : 0 ≤ full N r := mul_nonneg (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)
    (mul_nonneg (div_nonneg (div_nonneg (log_natCast_nonneg r) (Nat.cast_nonneg _))
      (log_natCast_nonneg _)) (poly_nonneg (strip_mem hn hr)))
  have hle : (r:ℝ) ≤ top N := (Nat.le_floor_iff (exp_pos _).le).mp
    (Nat.le_of_mem_primesLE (mem_sdiff.mp hr).1)
  exact ⟨mul_nonneg h (by positivity),mul_le_of_le_one_right h
    ((div_le_one hN).mpr ((pow_le_pow_left₀ (Nat.cast_nonneg r) hle 2).trans_eq (top_sq hn)))⟩

theorem endpoint_saving (hn : threshold ≤ N) :
    52.317 * (H N / log N) ≤ ∑ r ∈ strip N, loss N r := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hl := zero_lt_one.trans_le (large hn)
  have hh := P13.hpos (above hn)
  have hx : 10^60 ≤ top N := by
    unfold top
    linarith only [add_one_le_exp (0.5*log N),K15.huge hn]
  have hm := prime_moment hx
  rw [top_sq hn] at hm
  have hs : band (top N) ⊆ strip N := fun _ h => (near_top hn h).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun r h _ => (endpoints hn h).1))
  refine le_trans (b := (16 * 7.9999 * (H N / log N) / N) *
    ∑ p ∈ band (top N), log p * p) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
    field_simp
    norm_num
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp : 0 < (r:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hr).1).pos
  unfold loss full w
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (near_top hn hr).2 (log_natCast_nonneg r),
    log_natCast_nonneg r]

private theorem row_net (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hk : r ∈ strip N) : price N r ≤ full N r - loss N r := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hp := (U15.row_prime hr).pos
  have hp' : 0 < (r:ℝ) := by exact_mod_cast hp
  have hg := Selberg.G_pos he (L17.pos hn hr le_rfl (large hn)) r
  have hj : r*r ≤ N := by simpa only [sq] using (mem_filter.mp hr).2.le
  have hq : (r:ℝ)^2 ≤ N := by exact_mod_cast (mem_filter.mp hr).2.le
  have hlen : ((N/r-r : ℕ):ℝ) ≤ (N:ℝ)/r - r := by
    rw [Nat.cast_sub ((Nat.le_div_iff_mul_le hp).mpr hj)]
    exact sub_le_sub Nat.cast_div_le le_rfl
  have hc := mul_le_mul_of_nonneg_right (row_price hn he hr hk)
    (sub_nonneg.mpr ((div_le_one hN).mpr hq))
  refine (div_le_div_of_nonneg_right hlen hg.le).trans ?_
  rw [loss,← mul_one_sub]
  refine le_trans (le_of_eq ?_) hc
  field_simp

private theorem net_price (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ active N, price N r) + 52.317 * (H N / log N) ≤
      10.506876817370775 * H N := by
  have hl := zero_lt_one.trans_le (large hn)
  have hs : active N ⊆ strip N := by
    intro r hr
    obtain ⟨hr,h⟩ := mem_filter.mp hr
    have hp := U15.row_prime hr
    exact mem_sdiff.mpr ⟨(cut_mem hp).mpr (by linarith only [(logs hr).2]),
      fun hm => h ((div_le_iff₀ hl).mpr ((cut_mem hp).mp hm))⟩
  have ha : (∑ r ∈ active N, price N r) ≤ ∑ r ∈ strip N, (full N r - loss N r) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun r h _ => sub_nonneg.mpr (endpoints hn h).2))
    exact sum_le_sum fun r hr => row_net hn he (mem_filter.mp hr).1 (hs hr)
  rw [sum_sub_distrib] at ha
  have hh := P13.hpos (above hn)
  have hfull : (∑ r ∈ strip N, full N r) ≤ 10.506876817370775 * H N := by
    unfold full
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (integrated hn) hh.le, hh]
  linarith only [ha,hfull,endpoint_saving hn]

/-- The lost length and the contributions of struck points are disjoint charges. -/
theorem split_corrected (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    (OffDiagonal.count N : ℝ) + (∑ r ∈ active N, S15.rebate N r z) +
      52.317 * (H N / log N) ≤ 10.50687681737078 * H N := by
  have hk := sum_filter_add_sum_filter_not (U15.rows N)
    (fun r : ℕ => log r / log N ≤ 0.411764013840016) (fun r => ((Q16.Q N r).card : ℝ))
  change (∑ r ∈ smallRows N, ((Q16.Q N r).card : ℝ)) +
    (∑ r ∈ active N, ((Q16.Q N r).card : ℝ)) = _ at hk
  have hs : active N ⊆ U15.rows N := filter_subset _ _
  rw [U15.count_eq,Nat.cast_sum]
  linarith only [hk,short_pairs hn,subset_corrected hn he hs z,net_price hn he,
    P13.hpos (above hn)]

theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N : ℝ) + 52.317 * (H N / log N) ≤ 10.50687681737078 * H N := by
  refine le_trans (add_le_add (le_add_of_nonneg_right ?_) le_rfl) (split_corrected hn he 7)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

end Article169.BG13
