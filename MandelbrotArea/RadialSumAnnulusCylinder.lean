module

public import MandelbrotArea.RadialSumAnnulusMeasure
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
# The exact logarithmic area of an annulus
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

/-- Squared length density for the logarithm on an annulus. -/
@[expose] public def cylindrical (B : ℝ) : ℝ → ℝ :=
  (Ioc 1 B).indicator (fun x ↦ (x⁻¹)^2)

public lemma cylindrical_identity (B : ℝ) :
    (fun x : ℝ ↦ x*cylindrical B x) = (Ioc 1 B).indicator (fun x ↦ x⁻¹) := by
  ext x
  by_cases m : x ∈ Ioc 1 B
  · have p : 0 < x := one_pos.trans m.1
    rw [cylindrical,indicator_of_mem m,indicator_of_mem m]
    field_simp
  rw [cylindrical,indicator_of_notMem m,indicator_of_notMem m,mul_zero]

public lemma cylindrical_integrable (B : ℝ) :
    Integrable (fun z : ℂ ↦ cylindrical B ‖z‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f:=cylindrical B)]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul,cylindrical_identity]
  have c : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc 1 B) :=
    continuousOn_id.inv₀ (fun _ h ↦ (one_pos.trans_le h.1).ne')
  have i : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 1 B) :=
    c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr i).integrableOn

public lemma cylindrical_integral (l : 1 ≤ B) :
    (∫ z : ℂ, cylindrical B ‖z‖) = 2*π*Real.log B := by
  have a : volume.real (ball (0:ℂ) 1) = π := by
    rw [Measure.real,Complex.volume_ball,ENNReal.ofReal_one,one_pow,one_mul,
      ENNReal.coe_toReal,NNReal.coe_real_pi]
  have s : Ioi (0:ℝ) ∩ Ioc 1 B = Ioc 1 B :=
    inter_eq_right.mpr (fun _ h ↦ one_pos.trans h.1)
  rw [integral_fun_norm_addHaar _ (cylindrical B)]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul,cylindrical_identity]
  rw [a,setIntegral_indicator measurableSet_Ioc,s,← intervalIntegral.integral_of_le l,
    integral_inv_of_pos one_pos (one_pos.trans_le l),div_one,nsmul_eq_mul]
  push_cast
  ring

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
