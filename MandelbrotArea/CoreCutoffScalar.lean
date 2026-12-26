module

public import MandelbrotArea.CoreCutoffAssembly
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# The antiholomorphic derivative of a field with a real weight
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {χ : ℂ → ℝ} {G : ℂ → ℂ} {z : ℂ}

public theorem bar_smul (d : DifferentiableAt ℝ χ z) (a : DifferentiableAt ℝ G z) :
    Faber.bar (fun w => χ w • G w) z =
      χ z • Faber.bar G z + conj (slope χ z) * G z := by
  unfold Faber.bar
  rw [fderiv_fun_smul d a]
  simp only [slope,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,Complex.real_smul,
    map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
