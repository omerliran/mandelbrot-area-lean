module

public import MandelbrotArea.PhysicalReturnMain
public import MandelbrotArea.PrimaryMotionGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform finite room at all periods from three on
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows

/-- The strip cut and both constants are fixed before the weak sizes
are specified. Only the required relative accuracy depends on those
sizes. All periods from three on have the same estimates. -/
public theorem finite_room :
    ∃ (α C : ℝ) (ε : Sizes → ℝ), 0 < α ∧ 0 < C ∧ (∀ b, 0 < ε b) ∧
      ∀ m : ℕ, 2 ≤ m → FiniteRoom α C ε m := by
  obtain ⟨W,p,t⟩ := initial_ceiling
  obtain ⟨s,N,L,a⟩ := roomScale_exists p
  have u : 0 < clearance N/4 := div_pos (clearance_pos _) (by norm_num)
  have v : clearance N/4 < 1/4 := by linarith only [clearance_half N]
  choose θ ε _ pos small fit bound using t _ u v
  refine ⟨clearance L,2*Real.exp (2*π)/clearance L,ε,clearance_pos _,?_,pos,?_⟩
  · exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (clearance_pos L)
  intro m h b n x ψ φ r G k P e _ push cycle life
  have d : MarkedBlock (ε b) b m n x ψ φ r G k P :=
    ⟨e,by omega,push,cycle,life⟩
  exact a.has_room (small b) (fit b) (bound b) d h

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
