module

public import MandelbrotArea.MetricFieldBasic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# The density correction in a centered disk chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {v : ℂ → ℂ} {z : ℂ}

/-- At the chart center the form vanishes, so only its derivative contributes. -/
public theorem correction_zero (a : AnalyticAt ℂ v z) (e : v z = 0) :
    Faber.bar (correction v) z = 4 * (‖deriv v z‖ ^ 2 : ℝ) := by
  let g : ℂ → ℂ := fun w ↦ 1 - (‖v w‖ ^ 2 : ℝ)
  have g₀ : g z = 1 := by simp [g,e]
  have dg : DifferentiableAt ℝ g z :=
    (differentiableAt_const (1:ℂ)).sub (Complex.ofRealCLM.differentiableAt.comp z
      (a.differentiableAt.restrictScalars ℝ).hasFDerivAt.norm_sq.differentiableAt)
  let b : ℂ → ℂ := fun w ↦ 2 * (g w)⁻¹
  have b₀ : b z = 2 := by simp [b,g₀]
  have db : DifferentiableAt ℝ b z :=
    (differentiableAt_const (2:ℂ)).mul (dg.inv (by rw [g₀]; exact one_ne_zero))
  have eq : correction v = fun w ↦ b w * Faber.form v v w := by
    funext w
    rw [correction, div_eq_mul_inv, mul_right_comm]
  have f₀ : Faber.form v v z = 0 := by simp [Faber.form,e]
  have df := (Faber.form_cont a a).differentiableAt one_ne_zero
  have d := (db.hasFDerivAt.fun_mul df.hasFDerivAt).fderiv
  rw [eq,Faber.bar,d,b₀,f₀,zero_smul,add_zero]
  rw [show (4:ℂ) * (‖deriv v z‖ ^ 2 : ℝ) = 2 * Faber.bar (Faber.form v v) z by
    rw [Faber.form_sq a]; ring]
  simp only [Faber.bar,smul_apply,smul_eq_mul]
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
