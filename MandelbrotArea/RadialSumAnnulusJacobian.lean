module

public import MandelbrotArea.RadialSumAnnulusCylinder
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!
# The logarithmic Jacobian in the common annulus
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
variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}

@[expose] public def density (B : ℝ) (w : ℂ) :=
  ENNReal.ofReal (cylindrical B ‖w‖)

public lemma density_measurable (B : ℝ) : Measurable (density B) := by
  have h : Measurable (cylindrical B) :=
    (measurable_id.inv.pow_const 2).indicator measurableSet_Ioc
  exact (h.comp measurable_norm).ennreal_ofReal

public theorem density_total (p : ℕ) :
    (∫⁻ w, density (4^p) w) = ENNReal.ofReal (2*π*p*Real.log 4) := by
  have n (z : ℂ) : 0 ≤ cylindrical (4^p) ‖z‖ :=
    Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal (cylindrical_integrable (4^p))
    (Eventually.of_forall n),cylindrical_integral (one_le_pow₀ (by norm_num)),
    Real.log_pow,← mul_assoc]

public lemma log_jacobian (a : AnalyticAt ℂ g z)
    (e : f =ᶠ[𝓝 z] fun w ↦ Complex.exp (g w)) (m : ‖f z‖ ∈ Ioc 1 B) :
    ENNReal.ofReal (‖deriv g z‖^2) = ENNReal.ofReal (‖deriv f z‖^2) * density B (f z) := by
  have u : 0 < ‖f z‖ := one_pos.trans m.1
  rw [density,cylindrical,indicator_of_mem m,
    ← ENNReal.ofReal_mul (sq_nonneg _), e.deriv_eq, a.differentiableAt.hasDerivAt.cexp.deriv,
    ← e.eq_of_nhds,norm_mul]
  congr 1
  field_simp

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
