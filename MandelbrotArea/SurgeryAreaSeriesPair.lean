module

public import MandelbrotArea.SurgeryAreaSeriesKernel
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
# Reflection gives a bound independent of the degree
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaSeries
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
public lemma reflection (A : Atlas T) (m : c ∈ attracting) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), ‖row A i c‖ * ‖row A (n-i) c‖ ≤ full A c := by
  have j := (row_summable A m).sum_le_tsum (Finset.range (n+1)) (fun _ _ ↦ sq_nonneg _)
  have y := Finset.sum_range_reflect (fun i ↦ ‖row A i c‖^2) (n+1)
  simp only [Nat.add_sub_cancel] at y
  let v := fun i ↦ (‖row A i c‖^2 + ‖row A (n-i) c‖^2) / 2
  have b : ∑ i ∈ Finset.range (n+1), ‖row A i c‖ * ‖row A (n-i) c‖ ≤
      ∑ i ∈ Finset.range (n+1), v i := by
    apply Finset.sum_le_sum
    intro i _
    unfold v
    nlinarith [sq_nonneg (‖row A i c‖ - ‖row A (n-i) c‖)]
  simp only [v,← Finset.sum_div,Finset.sum_add_distrib,y,add_self_div_two] at b
  exact b.trans j

public theorem part_le (A : Atlas T) (e : ℂ) (n : ℕ) (m : c ∈ attracting) :
    ‖part A e n c‖ ≤ full A c * ‖e‖^n := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reflection A m n) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i h ↦ le_of_eq ?_
  have v := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  simp only [step,norm_mul,Complex.norm_conj,norm_pow]
  rw [show ‖e‖^n = ‖e‖^i * ‖e‖^(n-i) from
    (congrArg (fun j ↦ ‖e‖^j) (Nat.add_sub_of_le v)).symm.trans (pow_add ..)]
  ring
end AreaSeries

end
end MandelbrotArea.Periods.Surgery
