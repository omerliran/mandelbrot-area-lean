module

public import MandelbrotArea.RadialSumQuadraticMoments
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Transporting the first two coefficients by the tangent multiplier map
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

public abbrev Pair := ℂ × ℂ

@[expose] public def energy (u : Pair) := ‖u.1‖^2+‖u.2‖^2/2
@[expose] public def mixed (u : Pair) := (u.2*conj u.1).re
@[expose] public def ratio (w : Turn) := discount 2 w
@[expose] public def shift (w : Turn) (u : Pair) : Pair :=
  let t := ratio w
  (-(t:ℂ)*w.val*(u.1+↑(1+t)*(w.val*u.2)),
     (t:ℂ)*w.val*((t:ℂ)*(w.val*u.2)))

public lemma ratio_positive (w : Turn) : 0 < ratio w := by
  have e : 0 < orderOf w.val := zero_lt_one.trans w.property
  unfold ratio discount
  positivity

public lemma ratio_power (w : Turn) (k : ℕ) : ratio w ^ k = discount (2*k) w := by
  simp only [ratio,discount,div_pow,one_pow,pow_mul]

/-- On a derivative a+bz this is exactly the chain rule for the
affine map tangent to the change of multiplier at the contact. -/
public theorem shift_formula (u : Pair) (w : Turn) (z : ℂ) :
    (shift w u).1+(shift w u).2*z =
    (-(ratio w:ℂ)*w.val)*(u.1+u.2*(w.val*(1+(ratio w:ℂ)*(1-z)))) := by
  simp only [shift,Complex.ofReal_add,Complex.ofReal_one]
  ring

public lemma relative (w : Turn) (u : Pair) (x : ℝ) :
    ‖u.1+(x:ℂ)*(w.val*u.2)‖^2 =
     ‖u.1‖^2+2*x*(w.val*(u.2*conj u.1)).re+x^2*‖u.2‖^2 := by
  rw [add_comm u.1,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,
    norm_mul,unit_norm,one_mul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc (x:ℂ),mul_assoc w.val,Complex.re_ofReal_mul]
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
