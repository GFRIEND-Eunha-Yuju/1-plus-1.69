import Direct7
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E18

open Paper39 WitnessMove
open Z216.Fold.Print.T17 (lineAt)

def di (q n : ℕ) (T e : ℝ) : ℝ := T^2 + ((n:ℝ)/2)^(1+e)/q

def bm (q n : ℕ) (T e : ℝ) : ℝ :=
  ((q:ℝ)*T*n)^e * T^2 * (n:ℝ)^(2*(7/64):ℝ)

def bh (n : ℕ) (T e : ℝ) : ℝ := (n:ℝ)^e * T^2

/-- Only the portions of the two inequalities not paid for by either classical
bound. The auxiliary loss, comparison factor and starting height are uniform. -/
def Residual (s : P39.Selected39) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (e K M H : ℝ) (a : ℕ), 0 < e ∧ 2 ≤ K ∧
    ∀ (q : ℕ) [NeZero q] (k : ℕ), max 1 a < 2^k → ∀ n : ℕ, 0 < n →
    let T := (↑(2^k : ℕ) : ℝ)
    let X := B3.majorant q n T d
    K * X < di q n T e →
    (K * X < bm q n T e →
      B4.moment (B4.refBook s q).ev (B4.refBook s q).form
        (mc17 (B4.refAt s q).basis.discrete T) n ≤ M * X) ∧
    (K * X < bh n T e →
      B5.qMoment (B5.basis s q (NeZero.pos q)) (2^k) n ≤ H * X)

private theorem combine {x D B X K A U C : ℝ}
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (p : x ≤ A * D) (r : x ≤ U * B)
    (z : K * X < D → K * X < B → x ≤ C * X) :
    x ≤ max C (max (|A| * K) (|U| * K)) * X := by
  rcases lt_or_ge (K * X) D with hd | hd
  · rcases lt_or_ge (K * X) B with hb | hb
    · exact (z hd hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
    · refine r.trans ((mul_le_mul (le_abs_self U) hb hB (abs_nonneg _)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hX
  · refine p.trans ((mul_le_mul (le_abs_self A) hd hD (abs_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hX

/-- Restore both lines on the original closed windows via the R5 dyadic theorem. -/
theorem restore (s : P39.Selected39) (m : Sources.Maass) (h : Sources.Hol)
    (r : Residual s) : Transfer38.Printed27 := by
  apply B3.printed27_of_dyadic
  intro d hd
  obtain ⟨e,K,M,H,a,he,_,w⟩ := r d hd
  obtain ⟨A,_,f⟩ := B4.spike_bound s he
  obtain ⟨B,_,g⟩ := B5.singleton_bound s e he
  obtain ⟨U,u⟩ := B4.finite_of_printed s (Sources.to_maass m) e he
  obtain ⟨V,_,v⟩ := B5.uniform215 s ((B5.tail_iff s).mpr (Sources.to_hol h)) e he
  refine ⟨max M (max (|A| * K) (|U| * K)), max H (max (|B| * K) (|V| * K)) / (4*Real.pi),
    max 1 a, ?_⟩
  intro q hq k hk n hn
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let D := Article4.pick s q
  let N : ℕ := 2^k
  have hN : 2 ≤ N := lt_of_le_of_lt (le_max_left _ _) hk
  have ht : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have col : ∀ i ∈ mc17 D.base.discrete N, ∀ z : ℍ,
      Z216.Fold.Print.T17.mode (lineAt (D.F.form i) z) n =
        D.F.rhoW i 1 n * (2 * (Real.sqrt n : ℂ)) *
          Z216.Fold.Print.T17.radial (spec (D.F.ev i)) n z := by
    intro i _ z
    have p := (D.ei.read (i:=i) (D.base.pos i) D.K).project z (n:ℤ)
    simpa only [table,one_smul,Int.natAbs_natCast] using p
  refine ⟨D.F,D.K,mc17 D.base.discrete N,D.base,D.hol,
    fun i hi ↦ (mc17_iff D.base.discrete (D.base.pos i) ht).mpr hi.le,
    fun i hi ↦ col i ((mc17_iff D.base.discrete (D.base.pos i) ht).mpr hi.le),?_,?_⟩
  · rw [← B13.identify (B4.refAt s q) ht hn D.base
      (fun i ↦ mc17_iff D.base.discrete (D.base.pos i) ht) col]
    have b := u q N ht n hn
    rw [mul_assoc U, mul_assoc U] at b
    exact combine (by unfold B3.majorant; positivity) (by unfold di; positivity)
      (by unfold bm; positivity) (show _ ≤ A * di q n N e from f q N ht n hn)
      (show _ ≤ U * bm q n N e from b) (fun i ↦ (w q k hk n hn i).1)
  · have b := v q hq N hN n hn
    rw [mul_assoc V] at b
    have p : B5.qMoment (B5.basis s q hq) N n ≤ B * di q n N e := by
      simpa only [di,one_div,inv_mul_eq_div] using g q hq N hN n hn
    have z := combine (X:=B3.majorant q n N d) (K:=K) (C:=H)
      (by unfold B3.majorant; positivity) (by unfold di; positivity)
      (by unfold bh; positivity) p (show _ ≤ V * bh n N e from b)
      (fun i ↦ (w q k hk n hn i).2)
    change B5.qMoment D.K N n ≤ _ at z
    rw [← B5.sum_eq hq D.hol N hn, bhmPoint72 D.F D.K, Audit236.point] at z
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (4 * Real.pi)]
    refine le_trans (le_of_eq ?_) z
    apply congrArg ((4 * Real.pi) * ·)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : slashH 1 i.1.val (D.K.form i.1.val i.2) = D.K.form i.1.val i.2 := by
      funext z
      simp [slashH,ent]
    simp only [rh17,wh17,table,psiQ,Int.toNat_natCast,hs]

theorem selection (s : Published.Sieve) : P39.Selected39 :=
  R7.selected (classical_large (Published.unpack s))

theorem point_iff (s : Published.Sieve) (m : Sources.Maass) (h : Sources.Hol) :
    Sources.Point ↔ Residual (selection s) := by
  constructor
  · intro pt d hd
    have r := Sources.to_point pt
    obtain ⟨M,_,f⟩ := B13.raw r hd
    obtain ⟨H,_,g⟩ := HolShort.qmoment_fixed (selection s) r d hd
    refine ⟨d/2,2,M,H,0,by positivity,le_rfl,?_⟩
    intro q hq k hk n hn T X _
    have hN : 1 ≤ (2^k:ℕ) := one_le_pow₀ (by decide)
    have ht : 1 ≤ T := by dsimp only [T]; exact_mod_cast hN
    refine ⟨fun _ ↦ ?_, fun _ ↦ g q (NeZero.pos q) _ hN n hn⟩
    unfold X B3.majorant
    rw [mul_right_comm (q:ℝ) (n:ℝ) T, mul_assoc _ (Real.sqrt _) (Real.sqrt _),
      mul_div_assoc]
    exact f q (NeZero.pos q) T ht n hn _ (B4.refAt (selection s) q)
  · intro r
    have b := Article5.point_of_paper (restore (selection s) m h r)
    intro d hd
    obtain ⟨M,H,F⟩ := b d hd
    refine ⟨M,H,?_⟩
    intro q hq N hN n hn
    let A := R7.fixed (classical_large (Published.unpack s)) q
    refine ⟨A.S,A.H,A.area,?_⟩
    simp only [A.branch,Function.comp_apply]
    exact F q A.toPair N hN n hn

theorem reduced_strict (u : Topa24) (v : Page.One) (s : Published.Sieve)
    (r : Residual (selection s)) (m : Sources.Maass) (h : Sources.Hol)
    (g : R7.GRH) (k : Published.P26) : StrictPair.pairs :=
  Published.target_strict u v s ((point_iff s m h).mpr r) m h g k


/-- A diagonal quadratic form, tested against every admissible vector, even
one chosen after the location and size of the nonzero entry are known.
The comparison also covers transport charged at least the level ratio.
No assertion about existence of an automorphic realization is made. -/
def AllTests (q n : ℕ) (X : ℝ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ w σ, P39.Chart r w σ →
    ∀ I : ℝ, (r:ℝ) / q ≤ I → ∀ m L : ℕ, 1 ≤ m → 1 ≤ L →
    ∀ ε : ℝ, 0 < ε → ∀ u, B2.UnitTest ((L:ℝ)/2) u →
    X * ‖u n‖^2 ≤ I * (((m:ℝ)^2 + P39.mu r w * ((L:ℝ)/2)^(1+ε)) *
      P39.bandNorm ((L:ℝ)/2) u ^ 2)

theorem all_tests {q n : ℕ} (hq : 0 < q) (hn : 2 ≤ n) {X : ℝ}
    (hx : X ≤ ((n:ℝ)/2)/q) : AllTests q n X := by
  intro r hr w σ c I hi m L _ hL ε he u hu
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lr : (1:ℝ)/2 ≤ (L:ℝ)/2 := by
    gcongr
    exact_mod_cast hL
  have ni : 0 ≤ I := le_trans (by positivity) hi
  rw [P39.bandNorm,hu.2,Real.sqrt_one,one_pow,mul_one,(P39.chart_data hr c).2,
    one_div,inv_mul_eq_div]
  by_cases hz : u n = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have p := hu.1 n hz
  have mem := (dyadic_ends n lr).mpr p
  have h1 : ‖u n‖^2 ≤ 1 :=
    (Finset.single_le_sum (f:=fun i ↦ ‖u i‖^2) (fun _ _ ↦ sq_nonneg _) mem).trans_eq hu.2
  have nl : (n:ℝ)/2 ≤ (L:ℝ)/2 := by linarith [p.2]
  have pw : (n:ℝ)/2 ≤ ((L:ℝ)/2)^(1+ε) := by
    have e := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (L:ℝ)/2 by linarith)
      (show (1:ℝ) ≤ 1+ε by linarith)
    rw [Real.rpow_one] at e
    exact nl.trans e
  calc
    _ ≤ ((n:ℝ)/2)/q * 1 := mul_le_mul hx h1 (sq_nonneg _) (by positivity)
    _ = (r:ℝ)/q * (((n:ℝ)/2)/r) := by field_simp
    _ ≤ _ := mul_le_mul hi
      ((div_le_div_of_nonneg_right pw (Nat.cast_nonneg r)).trans
        (le_add_of_nonneg_left (sq_nonneg _))) (by positivity) ni

/-- Coprime test family. Height can be any fixed positive window. -/
theorem small_point {t : ℕ} (ht : 4 ≤ (t:ℝ)) {T : ℝ} (hT : 1 ≤ T)
    (h : 2*T ≤ t) : Nat.Coprime (t^3) (t^4+1) ∧
    B3.majorant (t^3) (t^4+1) T (1/8) ≤ T^2 + 2 := by
  have cop : Nat.Coprime (t^3) (t^4+1) := by
    rw [pow_succ t 3]
    exact ((Nat.coprime_mul_left_add_left 1 (t^3) t).mpr (Nat.coprime_one_left (t^3))).symm
  have ht1 : 1 ≤ (t:ℝ) := by linarith
  have ht0 : 0 < (t:ℝ) := by linarith
  have hT0 : 0 < T := by linarith
  have h4 : (t:ℝ)^4 + 1 ≤ 2*(t:ℝ)^4 := by linarith [one_le_pow₀ ht1 (n:=4)]
  have h8 : (t:ℝ)^3 * ((t:ℝ)^4 + 1) * T ≤ (t:ℝ)^8 := by
    calc
      _ ≤ (t:ℝ)^3 * (2*(t:ℝ)^4) * ((t:ℝ)/2) := by gcongr; linarith
      _ = _ := by ring
  have p := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← Real.rpow_natCast_mul ht0.le, show ((8:ℕ):ℝ)*(1/8) = 1 by norm_num,
    Real.rpow_one] at p
  have y : Real.sqrt ((t:ℝ)^4 + 1) ≤ 2*(t:ℝ)^2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((t:ℝ)^2)]
  refine ⟨cop,?_⟩
  unfold B3.majorant
  rw [cop.gcd_eq_one,Nat.cast_one,Real.sqrt_one,mul_one]
  push_cast
  refine add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr ?_)
  exact (mul_le_mul p y (by positivity) ht0.le).trans_eq (by ring)

theorem test_family {t : ℕ} (ht : 4 ≤ (t:ℝ)) :
    let q := t^3
    let n := t^4+1
    let x := Real.sqrt t
    let y := Real.log t / 2
    0 < q ∧ 2 ≤ n ∧ 0 ≤ y ∧ y ≤ x ∧
    AllTests q n x ∧ AllTests q n y ∧
    ∀ U : ℝ, 1 ≤ U → ∀ e : ℝ, 0 < e →
      x ≤ di q n U e ∧ x ≤ bm q n U e ∧ y ≤ (1/e) * bh n U e := by
  intro q n x y
  have t0 : 0 < (t:ℝ) := by linarith
  have t1 : 1 ≤ (t:ℝ) := by linarith
  have tN := Nat.cast_pos.mp t0
  have hq : 0 < q := pow_pos tN _
  have hn : 2 ≤ n := Nat.succ_le_succ (pow_pos tN _)
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (t:ℝ)^4 ≤ n := by simp [n]
  have tn : (t:ℝ) ≤ n := (le_self_pow₀ t1 (by decide : (4:ℕ) ≠ 0)).trans h4
  have yn : 0 ≤ y := div_nonneg (Real.log_nonneg t1) (by norm_num)
  have yx : y ≤ x := by
    have p := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos t0 (1/2))
    rw [Real.log_rpow t0] at p
    rw [show x = (t:ℝ)^(1/2:ℝ) from Real.sqrt_eq_rpow _]
    unfold y
    linarith
  have xc : x ≤ ((n:ℝ)/2)/q := by
    have p : Real.sqrt t ≤ (t:ℝ)/2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    refine p.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    unfold q
    rw [Nat.cast_pow]
    linarith
  refine ⟨hq,hn,yn,yx,all_tests hq hn xc,all_tests hq hn (yx.trans xc),?_⟩
  intro U hu e he
  have u2 : 1 ≤ U^2 := one_le_pow₀ hu
  have non : 1 ≤ (q:ℝ)*U*n :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ q from hq)) hu)
      (by linarith)
  constructor
  · have p := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ)/2 by linarith)
      (show (1:ℝ) ≤ 1+e by linarith)
    rw [Real.rpow_one] at p
    exact xc.trans ((div_le_div_of_nonneg_right p (Nat.cast_nonneg q)).trans
      (le_add_of_nonneg_left (sq_nonneg _)))
  constructor
  · have p := Real.rpow_le_rpow (by positivity) h4
      (show (0:ℝ) ≤ 2*(7/64) by norm_num)
    rw [← Real.rpow_natCast_mul t0.le] at p
    have b : x ≤ (n:ℝ)^(2*(7/64):ℝ) := by
      unfold x
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le t1 (by norm_num)).trans p
    exact b.trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow non he.le) u2))
  · have p := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos t0 e)
    rw [Real.log_rpow t0] at p
    have b : y ≤ (n:ℝ)^e/e := by
      rw [le_div_iff₀ he]
      unfold y
      nlinarith [Real.rpow_le_rpow t0.le tn he.le,Real.rpow_pos_of_pos t0 e]
    unfold bh
    rw [one_div,inv_mul_eq_div]
    exact b.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) u2) he.le)

/-- No uniform constant works, even with all unit tests and both BHM costs.
The only model here is numerical. U and e need not be fixed before the test.
T can in particular be any of the dyadic heights in Residual. -/
theorem obstruction (C : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    ∃ (q n : ℕ) (x y : ℝ), 0 < q ∧ 2 ≤ n ∧ Nat.Coprime q n ∧
      C * B3.majorant q n T (1/8) < y ∧ 0 ≤ y ∧ y ≤ x ∧
      AllTests q n x ∧ AllTests q n y ∧
      ∀ U : ℝ, 1 ≤ U → ∀ e : ℝ, 0 < e →
        x ≤ di q n U e ∧ x ≤ bm q n U e ∧ y ≤ (1/e) * bh n U e := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max (max 4 (2*T)) (Real.exp (2 * |C| * (T^2+2))))
  obtain ⟨ht4,h2⟩ := max_lt_iff.mp (max_lt_iff.mp ht).1
  obtain ⟨cop,p⟩ := small_point ht4.le hT h2.le
  obtain ⟨hq,hn,a,b,c,d,f⟩ := test_family ht4.le
  refine ⟨t^3,t^4+1,Real.sqrt t,Real.log t / 2,hq,hn,cop,?_,a,b,c,d,f⟩
  have l := (Real.lt_log_iff_exp_lt (show 0 < (t:ℝ) by linarith)).mpr (max_lt_iff.mp ht).2
  have pos : 0 < T := by linarith
  refine (mul_le_mul (le_abs_self C) p (by unfold B3.majorant; positivity)
    (abs_nonneg C)).trans_lt ?_
  linarith

/-- In particular the two remaining conditions occur simultaneously, even at
a coprime frequency satisfying the numerical restrictions of Tail27. -/
theorem joint_gap {T e K : ℝ} (hT : 1 ≤ T) (he : 0 < e) (hK : 2 ≤ K) :
    ∃ q n : ℕ, 0 < q ∧ 2 ≤ n ∧ Nat.Coprime q n ∧ 16*q.gcd n < n ∧
      Need27 q n (1/8) T ∧
      K * B3.majorant q n T (1/8) < min (di q n T e) (min (bm q n T e) (bh n T e)) := by
  obtain ⟨q,n,x,y,hq,hn,cop,g,_,b,_,_,f⟩ := obstruction (max K (K/e)) hT
  have ht : 0 < T := by linarith
  have nn : 0 ≤ B3.majorant q n T (1/8) := by unfold B3.majorant; positivity
  have gx := ((mul_le_mul_of_nonneg_right (le_max_left K (K/e)) nn).trans_lt g).trans_le b
  have gy := ((mul_le_mul_of_nonneg_right (le_max_right K (K/e)) nn).trans_lt g).trans_le
    (f T hT e he).2.2
  rw [div_mul_eq_mul_div,one_div e,inv_mul_eq_div,div_lt_div_iff_of_pos_right he] at gy
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have need : Need27 q n (1/8) T := by
    have w := ((mul_le_mul_of_nonneg_right hK nn).trans_lt gx).trans_le
      (f T hT (1/8) (by norm_num)).1
    unfold B3.majorant di at w
    unfold Need27
    have p := mul_lt_mul_of_pos_right w q0
    rw [mul_assoc,add_mul,add_mul,div_mul_cancel₀ _ q0.ne',div_mul_cancel₀ _ q0.ne'] at p
    linarith only [p]
  exact ⟨q,n,hq,hn,cop,need.large hq (by norm_num) hT (by omega),need,
    lt_min (gx.trans_le (f T hT e he).1) (lt_min (gx.trans_le (f T hT e he).2.1) gy)⟩

theorem endpoints (u : Topa24) (v : Page.One) (s : Published.Sieve)
    (r : Residual (selection s)) (m : Sources.Maass) (h : Sources.Hol)
    (g : R7.GRH) (k : Published.P26) :
    (∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N) ∧
    (∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ)-1) N) := by
  have p := (point_iff s m h).mpr r
  exact ⟨Published.target u v s p m h g k, Published.target_1697 u v s p m h g k⟩


/-- At the later, flattened cost of Lines.make the holomorphic contribution
already follows from Hol. This does not supply the unflattened Lines.first. -/
theorem hol_flat (h : Sources.Hol) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ), 0 < q → ∀ H : HolData,
      Petersson (areaAt q) q H → ∀ (T M : ℝ) (A : ℤ) (b : ℕ),
      1 ≤ T → 0 < A.natAbs*b → b ≤ ⌊2*M⌋₊ →
      bhmSum72 (fun k ↦ H.dim k.val) (fun k ↦ H.form k.val) T (A.natAbs*b) ≤
        Audit216x212.Sieve.T17.cap₁ C d T M A q * T^2 := by
  obtain ⟨C,w⟩ := h d hd
  refine ⟨|C|, by positivity, ?_⟩
  intro q hq H p T M A b ht hn hb
  have tn := Nat.floor_le (zero_le_one.trans ht)
  have ht' : 0 < T := by linarith
  have eq : bhmSum72 (fun k ↦ H.dim k.val) (fun k ↦ H.form k.val) T (A.natAbs*b) =
      B5.qMoment H ⌊T⌋₊ (A.natAbs*b) := by
    rw [← B5.sum_eq hq p _ hn]
    simp only [bhmSum72,Nat.floor_natCast]
  rw [eq]
  rcases lt_or_ge ⌊T⌋₊ 2 with lo | hi
  · have z : B5.qMoment H ⌊T⌋₊ (A.natAbs*b) = 0 := by
      unfold B5.qMoment
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hk',_⟩ := Finset.mem_filter.mp hk
      exact False.elim (lo.not_ge ((Finset.mem_Icc.mp hk').1.trans (Finset.mem_Icc.mp hk').2))
    rw [z]
    unfold Audit216x212.Sieve.T17.cap₁
    positivity
  obtain ⟨L,pL,v⟩ := w q hq _ hi _ hn
  rw [B5.invariant hq p (B2.hol_of_area pL) _ hn]
  have bd : (q:ℝ)*⌊T⌋₊*(A.natAbs*b:ℕ) ≤ (q:ℝ)*(A.natAbs*⌊2*M⌋₊:ℕ)*T := by
    rw [mul_right_comm (q:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hb)) (by positivity)) tn (by positivity)
      (by positivity)
  unfold Audit216x212.Sieve.T17.cap₁
  refine v.trans ((mul_le_mul (mul_le_mul (le_abs_self C)
    ((Real.rpow_le_rpow (by positivity) bd hd.le).trans (le_max_right 1 _))
    (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) tn 2)
    (by positivity) (by positivity)).trans ?_)
  exact le_rfl

#print axioms hol_flat
#print axioms endpoints
#print axioms restore
#print axioms point_iff
#print axioms reduced_strict
#print axioms all_tests
#print axioms small_point
#print axioms test_family
#print axioms obstruction
#print axioms joint_gap
end E18
end R8
end GoldbachBelowTwo.Hydra051.Independent
