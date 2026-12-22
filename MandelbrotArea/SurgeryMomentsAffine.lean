module

public import MandelbrotArea.SurgeryMomentsDisk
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
# An affine chart for any positive-radius disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaMoments
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy AreaSeries AreaReal
open Complex (I)
open MandelbrotArea.Interior
open Susceptibility.Phase.Blocks
open scoped ComplexConjugate
open Susceptibility.Phase.Blocks.KernelModulus
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
@[expose] public def affine (c : ℂ) (R : ℝ) (z : ℂ) := c + (R:ℂ) * z

public lemma affine_image (c : ℂ) (p : 0 < R) :
    affine c R '' ball 0 1 = ball c R := by
  ext w
  constructor
  · rintro ⟨z,h,rfl⟩
    rw [mem_ball,dist_eq_norm,affine,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg p.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp h) p).trans_eq (mul_one _)
  intro h
  have v : (R:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  refine ⟨(w-c)/(R:ℂ),?_,?_⟩
  · rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
      div_lt_one p,← dist_eq_norm]
    exact h
  rw [affine,mul_div_cancel₀ _ v,add_sub_cancel]

public lemma affine_inj (c : ℂ) (p : 0 < R) : Injective (affine c R) :=
  fun _ _ b ↦ mul_left_cancel₀ (by exact_mod_cast p.ne' : (R:ℂ) ≠ 0) (add_left_cancel b)

public lemma affine_deriv (c : ℂ) (R : ℝ) (z : ℂ) :
    HasDerivAt (affine c R) (R:ℂ) z := by
  exact (((hasDerivAt_id' z).const_mul (R:ℂ)).const_add c).congr_deriv (mul_one _)
end AreaMoments

end
end MandelbrotArea.Periods.Surgery
