module

public import MandelbrotArea.RadialSumCandidate
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A nonsingular expression for a conjectured value of the full sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Swarm

/- The declarations below are copied from the closed-form grammar in
`swarm/goals.json`, under a namespace local to this verification. -/

@[expose] public section
inductive ClosedForm where
  | rational (q : ℚ)
  | algebraic (z : ℂ) (h : IsAlgebraic ℚ z)
  | pi
  | add (x y : ClosedForm)
  | sub (x y : ClosedForm)
  | mul (x y : ClosedForm)
  | div (x y : ClosedForm)
  | pow (x y : ClosedForm)
  | exp (x : ClosedForm)
  | log (x : ClosedForm)
  | sin (x : ClosedForm)
  | cos (x : ClosedForm)
  | gamma (x : ClosedForm)
  | zeta (x : ClosedForm)

noncomputable def ClosedForm.value : ClosedForm → ℂ
  | .rational q => q
  | .algebraic z _ => z
  | .pi => Real.pi
  | .add x y => x.value + y.value
  | .sub x y => x.value - y.value
  | .mul x y => x.value * y.value
  | .div x y => x.value / y.value
  | .pow x y => x.value ^ y.value
  | .exp x => Complex.exp x.value
  | .log x => Complex.log x.value
  | .sin x => Complex.sin x.value
  | .cos x => Complex.cos x.value
  | .gamma x => Complex.Gamma x.value
  | .zeta x => riemannZeta x.value

/-- Powers and logarithms use the principal branch. Exclude singular inputs. -/
def ClosedForm.valid : ClosedForm → Prop
  | .rational _ | .algebraic _ _ | .pi => True
  | .add x y | .sub x y | .mul x y => x.valid ∧ y.valid
  | .div x y => x.valid ∧ y.valid ∧ y.value ≠ 0
  | .pow x y => x.valid ∧ y.valid ∧ x.value ≠ 0
  | .exp x | .sin x | .cos x => x.valid
  | .log x => x.valid ∧ x.value ≠ 0
  | .gamma x => x.valid ∧ ∀ n : ℕ, x.value ≠ -(n : ℂ)
  | .zeta x => x.valid ∧ x.value ≠ 1



def z3 : ClosedForm := .zeta (.rational 3)
def z4 : ClosedForm :=
  .div (.mul (.mul .pi .pi) (.mul .pi .pi)) (.rational 90)
def den : ClosedForm :=
  .mul (.rational 2) (.sub (.mul (.rational 2) z4) z3)
def form : ClosedForm :=
  .mul (.rational (-2))
    (.sub (.add (.mul (.rational (3/8)) .pi)
      (.div (.mul .pi (.sub z3 (.rational 1))) den)) (.rational (2/1625)))

theorem den_value : den.value = (2:ℂ)*(2*((Real.pi:ℂ)^4/90)-riemannZeta 3) := by
  norm_num [den,z3,z4,ClosedForm.value]
  ring

theorem valid : form.valid := by
  have hv : den.valid := by norm_num [den,z3,z4,ClosedForm.valid,ClosedForm.value]
  have h : den.value ≠ 0 := den_value ▸ denominator
  norm_num [form,z3,ClosedForm.valid,hv,h,ClosedForm.value]

theorem form_value : form.value = radial := by
  norm_num [form,z3,ClosedForm.value,den_value,radial]
  ring

theorem form_criterion :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = form.value ↔
      HasSum Affine.correction target := by rw [form_value,criterion]

end

end Candidate.Swarm

end
end MandelbrotArea.Periods.RadialSum
