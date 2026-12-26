import R61.Base61

/-! Q19 finite-row LP certificate.
    All coefficients below live in Rat. The three theorems are exact
    projections of the listed affine rows. They do not add a sieve
    hypothesis relating the projection variables to Base61 counts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BQ19

def eps : Rat := 1 / (10 : Rat) ^ 139
def tiny : Rat := 1 / (10 : Rat) ^ 150

def K : Rat := 0.5775
def Y : Rat := 0.2945
def delta : Rat := 0.105 - 100 / 1149

def jCap : Rat := 2.433071199945 + 3 * eps
def aFloor : Rat := 0.21307395496 - 3 * eps
def tCap : Rat := 0.020769748806 + 3 * eps
def eFloor : Rat := 0.05741334201315 - 1.575 * eps - 2.8 * tiny
def gFloor : Rat := 0.0178539966
def cFloor : Rat := 0.02329201656118
def pFloor : Rat := 0.20140974417 - 0.037260742201 - 0.566 * tiny
def wCap : Rat := 0.45839597092 + 19.916928 * eps
def b1Floor : Rat := 0.28458225819 - 3 * eps
def b12Floor : Rat := 0.53457668470 - 3 * eps

def coupledCap : Rat :=
  K * (jCap - 2 * aFloor + 3 * tCap) - gFloor - eFloor - cFloor - Y * jCap

def pureCap : Rat :=
  (0.283 : Rat) * (jCap - 2 * aFloor + 3 * tCap) -
    gFloor - eFloor - pFloor

def paidCap : Rat :=
  wCap - 0.379 * aFloor - 0.16 * b12Floor - 0.015 * b1Floor

/-- The exact finite multiplier row for the correlated threshold. -/
def correlatedWeights : List Rat :=
  [231 / 200, 1, 693 / 400, 231 / 400, 283 / 1000, 1, 1, 1, 1]

/-- The exact finite multiplier row for the pure ceiling. -/
def pureWeights : List Rat :=
  [283 / 500, 1, 849 / 1000, 283 / 1000, 1, 1, 1, 1, 1, 1, 1]

/-- The exact finite multiplier row for the paid ceiling. -/
def paidWeights : List Rat :=
  [379 / 1000, 4 / 25, 3 / 200, 1, 1]

theorem correlatedWeights_nonneg :
    forall q, List.Mem q correlatedWeights -> 0 <= q := by
  decide +kernel

theorem pureWeights_nonneg :
    forall q, List.Mem q pureWeights -> 0 <= q := by
  decide +kernel

theorem paidWeights_nonneg :
    forall q, List.Mem q paidWeights -> 0 <= q := by
  decide +kernel

theorem correlatedResidual_pos :
    0 < coupledCap - (0.37984409690903 : Rat) := by
  norm_num [coupledCap, K, Y, delta, jCap, aFloor, tCap, eFloor, gFloor,
    cFloor, eps, tiny]

theorem pureResidual_pos :
    0 < pureCap - (0.346176467231219 : Rat) := by
  norm_num [pureCap, jCap, aFloor, tCap, eFloor, pFloor, gFloor, eps, tiny]

theorem paidResidual_pos :
    0 < paidCap - (0.28783993856531 : Rat) := by
  norm_num [paidCap, wCap, b1Floor, b12Floor, aFloor, eps]

/-- The first of the three exact row estimates. -/
theorem finite_lp_correlated
    {J A T U E G C D M L : Rat}
    (hJ : J <= jCap)
    (hA : aFloor <= A)
    (hT : T <= tCap)
    (hIso : U <= J - 2 * A + 3 * T)
    (hE : eFloor <= E)
    (hG : gFloor < G)
    (hSplit : E + M <= D)
    (hQ09 : 0 <= K * U - G - D - C + delta * L)
    (hQ15 : 0 < C - cFloor - Y * J) :
    M < coupledCap + delta * L := by
  norm_num [coupledCap, K, Y, delta, jCap, aFloor, tCap, eFloor, gFloor,
    cFloor, eps, tiny] at *
  linarith

/-- The second exact row estimate, using the pure-balance rows. -/
theorem finite_lp_pure
    {J A T U E G D M P bonus multi : Rat}
    (hJ : J <= jCap)
    (hA : aFloor <= A)
    (hT : T <= tCap)
    (hIso : U <= J - 2 * A + 3 * T)
    (hE : eFloor <= E)
    (hG : gFloor < G)
    (hSplit : E + M <= D)
    (hPure : (0.283 : Rat) * U - G - D - P = 0)
    (hBonus : (0.20140974417 : Rat) < bonus)
    (hMulti : multi <= (0.037260742201 : Rat))
    (hClean : 0 <= P + multi + 0.566 * tiny - bonus) :
    M < pureCap := by
  norm_num [pureCap, pFloor, jCap, aFloor, tCap, eFloor, gFloor,
    eps, tiny] at *
  linarith

/-- The third exact row estimate, using the disjoint paid rows. -/
theorem finite_lp_paid
    {A B1 B12 M W : Rat}
    (hA : aFloor <= A)
    (hB1 : b1Floor <= B1)
    (hB12 : b12Floor <= B12)
    (hW : W <= wCap)
    (hPaid : 0 <= W - 0.379 * A - 0.16 * B12 - 0.015 * B1 - M) :
    M <= paidCap := by
  norm_num [paidCap, wCap, b1Floor, b12Floor, aFloor, eps] at *
  linarith

theorem finite_lp_three :
    correlatedWeights.length = 9 /\
      pureWeights.length = 11 /\
      paidWeights.length = 5 /\
      0 < coupledCap - (0.37984409690903 : Rat) /\
      0 < pureCap - (0.346176467231219 : Rat) /\
      0 < paidCap - (0.28783993856531 : Rat) := by
  norm_num [correlatedWeights, pureWeights, paidWeights]
  refine And.intro (by linarith [correlatedResidual_pos]) ?_
  refine And.intro (by linarith [pureResidual_pos]) ?_
  linarith [paidResidual_pos]

end Article169.BQ19
