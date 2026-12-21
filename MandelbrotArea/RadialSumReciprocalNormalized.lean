module

public import MandelbrotArea.RadialSumReciprocalComplete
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
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

/-!
# A transition with no pole at the opposite angle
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}

/-- Replace the Cayley denominator by the parent multiplier itself.
The function still vanishes at contact and has derivative -1 there. -/
@[expose] public def normalized (e : Edge) (z : ℂ) : ℂ :=
  ((ratio e.2:ℂ)⁻¹)*(1-e.2.val*value e z)

public theorem regular (e : Edge) : AnalyticOnNhd ℂ (normalized e) (ball 0 1) :=
  fun z h ↦ analyticAt_const.mul (analyticAt_const.sub
    (analyticAt_const.mul (value_analytic e z h)))

public theorem coefficient (e : Edge) (l : 0 < j) :
    coeff (normalized e) j = -(ratio e.2:ℂ)⁻¹*e.2.val*coeff (value e) j := by
  have a := value_analytic e 0 (mem_ball_self one_pos)
  have b : AnalyticAt ℂ (fun z ↦ 1-e.2.val*value e z) 0 :=
    analyticAt_const.sub (analyticAt_const.mul a)
  have u : coeff (fun _ : ℂ ↦ 1) j = 0 := by
    rw [coeff,iteratedDeriv_const,ite_eq_right l.ne',zero_div]
  have c : AnalyticAt ℂ (fun z ↦ e.2.val*value e z) 0 := analyticAt_const.mul a
  unfold normalized
  rw [coefficient_scale b,coefficient_sub analyticAt_const c,
    coefficient_scale a,u]
  ring

public theorem mode_eq (e : Edge) (j : ℕ) :
    ratio e.2 ^ 2 * mode (normalized e) j = mode (value e) j := by
  by_cases l : j = 0
  · simp [l,mode]
  have t := ratio_positive e.2
  rw [mode,mode,coefficient e (Nat.pos_of_ne_zero l),norm_mul,norm_mul,norm_neg,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg t.le,unit_norm,mul_one]
  field_simp

public theorem all_normalized (p : ℕ) :
    Summable (fun x : Layer p × ℕ ↦ ratio x.1.val.2 ^ 2 * mode (normalized x.1.val) x.2) ∧
    (∑' x : Layer p × ℕ, ratio x.1.val.2 ^ 2 * mode (normalized x.1.val) x.2)
      ≤ (Arithmetic.count p:ℝ) := by
  simp only [mode_eq]
  exact whole p

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
