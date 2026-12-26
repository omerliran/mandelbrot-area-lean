module

public import MandelbrotArea.EndStripBasic

/-!
# The exponential coordinate on an analytic collar
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U : Set ℂ} {z : ℂ} {R ε : ℝ} {C : ℂ → ℂ}

public theorem wind_reg (z : ℂ) : AnalyticAt ℂ wind z :=
  (analyticAt_const.mul analyticAt_id).cexp

public theorem wind_norm (z : ℂ) : ‖wind z‖ = Real.exp (2 * π * z.im) := by
  simp [wind, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

public theorem wind_unit (e : z.im = 0) : ‖wind z‖ = 1 := by
  rw [wind_norm, e, mul_zero, Real.exp_zero]

public theorem wind_inside (i : z ∈ band ε) :
    1 < ‖wind z‖ ∧ ‖wind z‖ < Real.exp (2 * π * ε) := by
  rw [wind_norm, Real.one_lt_exp_iff, Real.exp_lt_exp]
  have p := mul_pos zero_lt_two Real.pi_pos
  exact ⟨mul_pos p i.1, mul_lt_mul_of_pos_left i.2 p⟩

public theorem Port.wind_mem (k : Port U C R ε) (i : z ∈ band ε) : wind z ∈ ball 0 R :=
  mem_ball_zero_iff.mpr ((wind_inside i).2.trans_le k.room)

public theorem Port.wind_into (k : Port U C R ε) : MapsTo (C ∘ wind) (band ε) U :=
  fun _ i => k.shell _ (wind_inside i).1 (wind_inside i).2

public theorem Port.wind_reg (k : Port U C R ε) : AnalyticOnNhd ℂ (C ∘ wind) (band ε) :=
  fun z i => (k.analytic _ (k.wind_mem i)).comp (Surface.wind_reg z)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
