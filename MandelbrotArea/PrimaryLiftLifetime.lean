module

public import MandelbrotArea.PrimaryLiftEnclosed
public import MandelbrotArea.PrimaryLiftPeripheral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Finite lifetime of horizontal primary lifts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}


/-- Each horizontal class has finite primary lifetime. The threshold
may depend on the class. All sufficiently long chains end at a class
which can be represented arbitrarily close to its initial puncture. -/
public theorem Tower.lifetime (h : Tower b m c ψ φ s G) (p : 0 < m)
    (v : Horizontal (labels m c) γ) :
    ∀ᶠ n in atTop, ∀ {P : ℂ ≃ₜ ℂ} {η : C(I,ℂ)},
      Push m c (interior (piece m c ψ φ s G 0 0)) P →
      Pulls m c P γ n η → Peripheral (labels m c) η := by
  filter_upwards [h.enclosed p v] with n e
  intro P η a w
  obtain ⟨ξ,z,i,l,d⟩ := e a w
  exact h.peripheral l (w.horizontal v) z d

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
