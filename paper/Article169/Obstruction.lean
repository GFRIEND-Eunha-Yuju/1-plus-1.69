import Article169.Centered
import Article169.Layer
import Article169.M55
import Article169.M56
import Article169.M57
import Article169.M58

/-! A fourth moment obstruction for all Selberg families through N^0.249.
The bound is on the quadratic main term, not the excluded count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.Obstruction
open Finset Real M50 Y05 Y15 Selberg
variable {N D : ℕ}

theorem truncated (hn : threshold ≤ N) (he : Even N)
    (hd : 1 ≤ D) (hu : D ≤ Level.cap N) (r : ℕ) :
    G N r D ≤ 0.46 * M50.A N (S N) := by
  obtain ⟨hm,hv,hc,hk⟩ := Layer.local_bounds hn he
  have hs := M57.S_spec N
  obtain ⟨e1,e2,e3,e4⟩ := Centered.moments he hs
  have hv0 : 0 ≤ V N (S N) := by
    refine sum_nonneg fun p hp => ?_
    have ha := M57.a_bounds he p hp
    exact mul_nonneg (mul_nonneg (sq_nonneg _) ha.1.le) (sub_nonneg.mpr ha.2.le)
  exact (M55.G_le hn hd hu hm he r).trans
    (M54.sum_Q_le hv hc hk (M53.A_pos hs he).le hv0 (M53.M_zero hs he) e1 e2 e3 e4)

theorem mass (hn : threshold ≤ N) (he : Even N)
    (hd : 1 ≤ D) (hu : D ≤ Level.cap N) (r : ℕ) :
    CN N * G N r D ≤ 0.059 * (log N)^2 := by
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have h := M57.A_bound hn he (M56.factor_bound hn)
  linarith only [mul_le_mul_of_nonneg_left (truncated hn he hd hu r) hcn,h,sq_nonneg (log N)]

theorem price_floor (hn : threshold ≤ N) (he : Even N)
    (hd : 1 ≤ D) (hu : D ≤ Level.cap N) :
    2.385 * H N ≤ price N D :=
  M58.price_lower he hn hd (mass hn he hd hu)

theorem plan_floor (hn : threshold ≤ N) (he : Even N)
    (w : ∀ r, Quadratic.Plan r)
    (hw : ∀ r ∈ U15.rows N, (w r).family ⊆ family r (Level.cap N)) :
    2.385 * H N ≤ ∑ r ∈ U15.rows N, X05.main N (w r) :=
  (price_floor hn he (Level.pos hn) le_rfl).trans (Level.optimum he w hw)

theorem gap (hn : threshold ≤ N) (he : Even N)
    (w : ∀ r, Quadratic.Plan r)
    (hw : ∀ r ∈ U15.rows N, (w r).family ⊆ family r (Level.cap N))
    {e : ℝ} (he' : e ≤ 1/25000) :
    (Pricing.adjusted * log (500000/349999) + e + 0.015) * H N <
      ∑ r ∈ U15.rows N, X05.main N (w r) := by
  have h := mul_lt_mul_of_pos_right (Width.benchmark he') (P13.hpos (above hn))
  linarith only [h,plan_floor hn he w hw]

/-- Any plan paying for the excluded pairs through its main term must
obtain a saving from the two other estimates. -/
theorem compensation (hn : threshold ≤ N) (he : Even N)
    (w : ∀ r, Quadratic.Plan r)
    (hw : ∀ r ∈ U15.rows N, (w r).family ⊆ family r (Level.cap N))
    {er ea eb : ℝ}
    (hpay : (∑ r ∈ U15.rows N, X05.main N (w r)) ≤
      (Pricing.adjusted * log (500000/349999) + eb) * H N)
    (hbudget : er + ea + eb ≤ 1/25000) : er + ea < -0.015 := by
  have h := gap hn he w hw (e:=1/25000) le_rfl
  have hi := lt_of_mul_lt_mul_right (h.trans_le hpay) (P13.hpos (above hn)).le
  linarith only [hi,hbudget]

theorem necessary (hn : threshold ≤ N) (he : Even N)
    (h : 0 < (Net.score N - Five.total N)/18 -
      price N (Level.cap N) - 13*H N/10^100) :
    42.93 * H N < Net.score N - Five.total N := by
  linarith only [h,price_floor hn he (Level.pos hn) le_rfl,P13.hpos (above hn)]

end Article169.Obstruction
