module

public import MandelbrotArea.RadialSumAverages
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
/-!
# The one-step operator on parameter, noise and phase
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Stationary

public abbrev Space := ℂ × ℝ × ℂ

/-- The noise has radius given by the second coordinate. -/
@[expose] public def move (P : Space → ℝ) (x : Space) : ℝ :=
  mean (quad x.1 x.2.2) x.2.1 (fun z ↦ P (x.1,x.2.1,z))

/-- An observable minus its expected value after one noisy quadratic step. -/
@[expose] public def defect (P : Space → ℝ) : Space → ℝ := P - move P

/-- Restriction to functions of the phase variable alone. -/
@[expose] public def movePhase (c : ℂ) (t : ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  mean (quad c z) t φ

variable {φ ψ : ℂ → ℝ} {t d : ℝ} {X : Set ℂ} {P Q : Space → ℝ}

public lemma freeze (c : ℂ) (t : ℝ) (h : Continuous P) :
    Continuous (fun z ↦ P (c,t,z)) :=
  h.comp (show Continuous (fun z : ℂ ↦ (c,t,z)) by fun_prop)

public lemma continuous_move (h : Continuous P) : Continuous (move P) := by
  apply continuous_mean (x:=fun x : Space ↦ quad x.1 x.2.2) (y:=fun x ↦ x.2.1)
    (F:=fun x z ↦ P (x.1,x.2.1,z))
  · unfold quad; fun_prop
  · fun_prop
  · exact h.comp (show Continuous (fun x : Space × ℂ ↦ (x.1.1,x.1.2.1,x.2)) by fun_prop)

public lemma continuous_defect (h : Continuous P) : Continuous (defect P) :=
  h.sub (continuous_move h)

public lemma continuous_movePhase (h : Continuous φ) (c : ℂ) (t : ℝ) :
    Continuous (movePhase c t φ) :=
  (mean_cont h _).comp (show Continuous (quad c) by unfold quad; fun_prop)

public lemma move_add (h : Continuous P) (v : Continuous Q) :
    move (P+Q) = move P + move Q :=
  funext fun _ ↦ mean_add (freeze _ _ h) (freeze _ _ v)

public lemma move_sub (h : Continuous P) (v : Continuous Q) :
    move (P-Q) = move P - move Q :=
  funext fun _ ↦ mean_sub (freeze _ _ h) (freeze _ _ v)

public lemma defect_add (h : Continuous P) (v : Continuous Q) :
    defect (P+Q) = defect P + defect Q := by
  rw [defect,move_add h v,defect,defect]
  abel

public lemma defect_sub (h : Continuous P) (v : Continuous Q) :
    defect (P-Q) = defect P - defect Q := by
  rw [defect,move_sub h v,defect,defect]
  abel

public lemma defect_scale (d : ℂ → ℝ) (P : Space → ℝ) :
    defect (fun x ↦ d x.1 * P x) = fun x ↦ d x.1 * defect P x := by
  ext x
  simp only [defect,Pi.sub_apply,move,mean_scale,mul_sub]

public lemma defect_smul (r : ℝ) (P : Space → ℝ) : defect (r • P) = r • defect P :=
  defect_scale (fun _ ↦ r) P

end Stationary

end
end MandelbrotArea.Periods.RadialSum
