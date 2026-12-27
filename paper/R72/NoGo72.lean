import Strong66
import Route60.Window60
import R71A20

set_option autoImplicit false

namespace Article169.NoGo72

noncomputable section

/-- The coefficient required by `Joint.Pooled N (349999/500000)`. -/
def targetPooledCoeff : ℝ :=
  66042479488916429880849833 / 700000000000000000000000 -
    18 * (349999 / 500000 : ℝ)

/-- The currently published direct pooled estimate leaves a genuine scalar model
in which the 1.699998 pooled target fails.  This is a non-implication witness
for the scalar ledger, not a claim about an actual integer N. -/
theorem pooled_scalar_counterexample :
    ∃ h u refund s : ℝ,
      0 < h ∧ 0 < u ∧ 0 ≤ refund ∧
      63.549675117915 * h + 232.190749692 * u + 5.3207547 * refund < s ∧
      ¬ targetPooledCoeff * h ≤ s := by
  refine ⟨1, 1 / 10000, 0, 63.6, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num
  · norm_num [targetPooledCoeff]

/-- The current short-window scalar inequalities also admit a model with no
short survivors, hence with no lower bound for D.  The variables are
`h = H N`, `e = totalErr N`, `short`, `long`, `shiftedNet`, and `d = D b170 N`.
The strict target is deliberately false in the witness. -/
theorem short_window_scalar_counterexample :
    ∃ h e short long shiftedNet d : ℝ,
      0 < h ∧ 0 ≤ e ∧ 0 ≤ short ∧ 0 ≤ long ∧ 0 ≤ d ∧
      1.92328131229 * h < short + long ∧
      short + long < 2.0692325365 * h ∧
      shiftedNet ≤ 0.5775 * long ∧
      0.729741328058 * h < 0.5775 * short + shiftedNet ∧
      0.5775 * short + shiftedNet < 1.19498178983 * h ∧
      0.73315919865 * h < 0.5775 * short + shiftedNet ∧
      shiftedNet + 0.5595322 * short < 1.11971445122 * h ∧
      short ≤ d ∧
      0.6075022 * h - 34 * e - 792 * (h / 10^150) < short + long ∧
      ¬ (3439258 : ℝ) / 10^12 * h < d := by
  refine ⟨1, 0, 0, 2, 0.8, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact producer type sufficient to close the pooled 1.699998 target at the
existing `Joint.Pooled` interface. -/
def Pooled1699998Goal (N : ℕ) : Prop :=
  Article169.Joint.Pooled N (349999 / 500000 : ℝ)

/-- Exact producer type sufficient for the existing `Window60.count` route. -/
def ShiftedNetTarget (N : ℕ) : Prop :=
  Article169.Shift59.shiftedNet N 0.2945 ≤ 0.73315721247 * Article169.H N

/-- Once the missing shifted-net estimate is supplied, the existing count
bridge closes the numerical D-bound without any new arithmetic. -/
theorem target_of_shiftedNetTarget {N : ℕ}
    (hn : Article169.threshold ≤ N) (he : Even N)
    (hb : Article169.Prefix54.Uniform N)
    (hshift : ShiftedNetTarget N) :
    (3439258 : ℝ) / 10^12 * Article169.H N <
      (Article169.D Article169.b170 N : ℝ) := by
  exact Article169.Window60.count hn he hb hshift (by
    norm_num [Article169.Band59.index, Article169.b170])

end
end Article169.NoGo72
