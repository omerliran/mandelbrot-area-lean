module

public import MandelbrotArea.RadialSumAnnulusMoments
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
import all Ray.Koebe.DiskArea

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.HasPrimitives
/-!
# Taylor rows of the weighted derivatives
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

namespace Moments
variable {l : ℕ} {w₀ : ℝ}

/-- Bergman coefficient identity, including infinite integrals. -/
public theorem bergman (a : AnalyticOnNhd ℂ f (ball 0 1)) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (‖f z‖^2)) =
    ∑' j : ℕ, ENNReal.ofReal (π*‖coeff f j‖^2 / (j+1)) := by
  obtain ⟨g,u⟩ := a.differentiableOn.isExactOn_ball
  have b : DifferentiableOn ℂ g (ball 0 1) :=
    fun z h ↦ (u z h).differentiableAt.differentiableWithinAt
  have e : deriv g =ᶠ[𝓝 (0:ℂ)] f :=
    (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono fun _ h ↦ (u _ h).deriv
  have E : (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (‖f z‖^2)) = energy g := by
    apply setLIntegral_congr_fun measurableSet_ball
    intro z h
    simp only [(u _ h).deriv]
  rw [E,energy_series (b.analyticOnNhd isOpen_ball),tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero,mul_zero,zero_mul,ENNReal.ofReal_zero,zero_add]
  apply tsum_congr
  intro j
  have d : coeff (deriv g) j = ((j+1:ℕ):ℂ) * coeff g (j+1) :=
    DiskArea.coeff_deriv (f:=g) j
  rw [← coeff_congr e j,d,norm_mul,Complex.norm_natCast]
  push_cast
  congr 1
  field_simp

@[expose] public def field (i : Other) (k : ℕ) (z : ℂ) :=
  deriv (extended i.val) z * ((scale (extended i.val z))⁻¹)^k

public lemma field_analytic (i : Other) (k : ℕ) :
    AnalyticOnNhd ℂ (field i k) (ball 0 1) := by
  intro z h
  have c := parts i (inside i.val h)
  have n := norm_pos_iff.mp (one_pos.trans_le (annular c).1)
  have a := dirichlet i.val z h
  exact a.deriv.mul (((analyticAt_const.mul (a.add analyticAt_const)).inv n).pow k)

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
