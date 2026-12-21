module

public import MandelbrotArea.RadialSumAnnulusAnnular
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
import Mathlib.Analysis.Complex.HasPrimitives
/-!
# Closed upper bounds for all positive inverse moments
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

public lemma ring_integrable (k : ℕ) :
    Integrable (fun z : ℂ ↦ ringWeight k ‖z‖) := by
  have a : ContinuousOn (fun x : ℝ ↦ x * (x⁻¹^2)^k) (Icc 1 12) :=
    continuousOn_id.mul (((continuousOn_id.inv₀ (fun _ h ↦
      (one_pos.trans_le h.1).ne')).pow 2).pow k)
  have b : IntegrableOn (fun x : ℝ ↦ x * (x⁻¹^2)^k) (Ioc 1 12) :=
    a.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f:=ringWeight k)]
  have e : (fun y : ℝ ↦ y * ringWeight k y) =
      (Ioc 1 12).indicator (fun x : ℝ ↦ x * (x⁻¹^2)^k) := by
    funext x
    simp [ringWeight,Set.indicator,mul_ite]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul,e]
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr b).integrableOn

public lemma radial_power (k : ℕ) :
    (fun y : ℝ ↦ y * ringWeight (k+2) y) =
      (Ioc 1 12).indicator (fun x : ℝ ↦ x^(-((2*k+3:ℕ):ℤ))) := by
  ext x
  by_cases m : x ∈ Ioc (1:ℝ) 12
  · have a := one_pos.trans m.1
    rw [ringWeight,indicator_of_mem m,indicator_of_mem m,← pow_mul,inv_pow,zpow_neg,
      zpow_natCast,show 2*(k+2) = (2*k+3)+1 by omega,pow_succ]
    field_simp
  rw [ringWeight,indicator_of_notMem m,indicator_of_notMem m,mul_zero]

public theorem annulus_total (k : ℕ) :
    (∫ w : ℂ, ringWeight (k+2) ‖w‖) =
      π*(1-((12:ℝ)^((2*k+2):ℕ))⁻¹)/(k+1) := by
  have a : volume.real (ball (0:ℂ) 1) = π := by
    rw [Measure.real,Complex.volume_ball,ENNReal.ofReal_one,one_pow,one_mul,
      ENNReal.coe_toReal,NNReal.coe_real_pi]
  have l : (1:ℝ) ≤ 12 := by norm_num
  have s : Ioi (0:ℝ) ∩ Ioc 1 12 = Ioc 1 12 :=
    inter_eq_right.mpr (fun _ h ↦ one_pos.trans h.1)
  rw [integral_fun_norm_addHaar _ (ringWeight (k+2))]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul,radial_power]
  have u : -((2*k+3:ℕ):ℤ) ≠ -1 := by omega
  have v : (0:ℝ) ∉ Set.uIcc 1 12 := by rw [uIcc_of_le l]; norm_num
  rw [a,setIntegral_indicator measurableSet_Ioc,s,← intervalIntegral.integral_of_le l,
    integral_zpow (Or.inr ⟨u,v⟩),nsmul_eq_mul,
    show -((2*k+3:ℕ):ℤ)+1 = -((2*k+2:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,one_zpow]
  push_cast
  have p : -((2:ℝ)*k+3)+1 ≠ 0 := by linarith [(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  field_simp
  ring

public theorem higher_bound (k : ℕ) :
    moment (k+2) ≤ π*(1-((12:ℝ)^(2*k+2))⁻¹)/(16*(k+1)) := by
  have h := setIntegral_le_integral (s:=scale '' rest) (ring_integrable (k+2))
    (Eventually.of_forall (fun _ ↦ ring_nonneg _ _))
  rw [dilate,annulus_total] at h
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h
  linarith only [h]

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
