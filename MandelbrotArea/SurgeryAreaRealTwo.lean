module

public import MandelbrotArea.SurgeryAreaRealSolve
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

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The quartic response on the period-two disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaReal
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy AreaSeries
open Susceptibility.Phase.Blocks
open scoped ComplexConjugate
open Susceptibility.Phase.Blocks.KernelModulus
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
public lemma two_cycle (h : c ∈ Interior.bulb) (a : Attracts c x 2) :
    ExactMark c x 2 ∧ c = -1-x-x^2 := by
  have t : point c x 2 = x := a.fix
  have u : point c x 1 ≠ x := by
    intro y
    obtain ⟨w,d,b⟩ := a.derivative
    have e : mulAt c x 2 = w := (state c x 2).2.unique d
    rw [show 2 = 1+1 by rfl,mulAt_step,mulAt_step,y,
      show mulAt c x 0 = 1 from rfl,show point c x 0 = x from rfl,mul_one] at e
    have v : ‖2*x‖ < 1 := by
      rw [← e,norm_mul] at b
      nlinarith
    apply Set.disjoint_left.mp Interior.disjoint_parts _ h
    refine ⟨2*x,mem_ball_zero_iff.mpr v,?_⟩
    change x^2+c = x at y
    unfold Interior.parameter
    linear_combination -y
  refine ⟨⟨t,fun j l r ↦ by rwa [show j = 1 by omega]⟩,?_⟩
  change x^2+c ≠ x at u
  change (x^2+c)^2+c = x at t
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x^2+c-x)*(c-(-1-x-x^2)) = 0 by
    linear_combination t)).resolve_left (sub_ne_zero.mpr u)

public theorem bulb_value (h : c ∈ Interior.bulb) :
    quarticVelocity c = 1+3*c+3*c^2 := by
  obtain ⟨x,a⟩ := Interior.bulb_attracts h
  obtain ⟨b,v⟩ := two_cycle h a
  apply determine (n:=1) (v:=(2*c+1)*x) a b
  simp only [driven,b.1,mulAt_step,probe_deriv,show mulAt c x 0 = 1 from rfl,
    show point c x 0 = x from rfl,show point c x 1 = x^2+c from rfl]
  rw [v]
  unfold probe
  apply Prod.ext <;> dsimp only <;> ring
end AreaReal

end
end MandelbrotArea.Periods.Surgery
