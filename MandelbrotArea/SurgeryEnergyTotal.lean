module

public import MandelbrotArea.SurgeryEnergyDamped
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Ray.Misc.Complex

import Mathlib.Analysis.Calculus.Deriv.Prod

import Mathlib.MeasureTheory.Integral.Prod

/-!
# All time coefficients share the same finite budget
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace TimeEnergy
open Real (circleAverage)
open Perturbation Hybrid
open AtlasMotion
open scoped ENNReal
open MandelbrotArea.Faber
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
public theorem total (A : Atlas T) :
    ∑' n, cost A n ≤ ENNReal.ofReal (16*π) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun J ↦ ?_
  have d (n : ℕ) : Tendsto (fun R : ℝ ↦ ENNReal.ofReal ((R^2)^n) * cost A n)
      (𝓝[<] 1) (𝓝 (cost A n)) := by
    have v := ENNReal.tendsto_ofReal (((show Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) from tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).pow n)
    simp only [one_pow,ENNReal.ofReal_one] at v
    simpa only [one_mul] using ENNReal.Tendsto.mul_const (b:=cost A n) v (Or.inl one_ne_zero)
  refine le_of_tendsto (tendsto_finsetSum J (fun n _ ↦ d n)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with R q p
  exact damped A (le_of_lt (mem_Ioi.mp p)) q J

public theorem all_coefficients (A : Atlas T) :
    (∫⁻ z in attracting, ∑' n, weight A n z) ≤ ENNReal.ofReal (16*π) := by
  rw [lintegral_tsum (measured A)]
  exact total A
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
