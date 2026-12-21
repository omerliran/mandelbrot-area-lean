module

public import MandelbrotArea.TraceLiftFiber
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Smooth cutoffs restricting the vertical test to the Mandelbrot set
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Lift
open Compare
open Faber.Harmonic (angles)
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {φ ψ : P → ℝ} {p : P} {χ : ℂ → ℝ}

public lemma weighted (g : ContDiff ℝ 2 φ) (d : ContDiff ℝ 2 χ) (p : P) :
    pair fiber (fun x ↦ χ x.1 * φ x) p = χ p.1 * pair fiber φ p := by
  obtain ⟨c,z⟩ := p
  have A : ContDiff ℝ 2 (fun x : P ↦ χ x.1 * φ x) :=
    (d.comp contDiff_fst).mul g
  rw [slice A,slice g]
  simp only
  have E : (fun x ↦ χ c * φ (c,x)) = fun x ↦ (0:ℝ) + χ c * φ (c,x) := by simp
  rw [E,Slice.lap_sum (φ:=fun _ ↦ 0) (ψ:=fun x ↦ φ (c,x))
    contDiffAt_const (smooth g c).contDiffAt,Slice.lap_const,zero_add]

public theorem mask :
    ∃ χ : ℂ → ℝ, ContDiff ℝ 2 χ ∧ (∀ c, χ c ∈ Icc 0 1) ∧
      ∀ c, Tendsto (fun n : ℕ ↦ χ c ^ n) atTop (𝓝 (M.indicator (fun _ ↦ (1:ℝ)) c)) := by
  have W : IsClosed M := by rw [M_eq_multibrot]; exact isCompact_multibrot.isClosed
  obtain ⟨f,u,g,b⟩ := W.isOpen_compl.exists_contDiff_support_eq (n:=2)
  refine ⟨fun c ↦ 1-f c,contDiff_const.sub g,?_,?_⟩
  · intro c
    have l := b (mem_range_self c)
    exact ⟨sub_nonneg.mpr l.2,sub_le_self _ l.1⟩
  intro c
  have D : f c ≠ 0 ↔ c ∉ M := by rw [← mem_support,u,mem_compl_iff]
  by_cases h : c ∈ M
  · simp [indicator_of_mem h,show f c = 0 from not_ne_iff.mp (mt D.mp (not_not.mpr h))]
  have l := b (mem_range_self c)
  rw [indicator_of_notMem h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr l.2)
    (sub_lt_self _ (lt_of_le_of_ne l.1 (D.mpr h).symm))
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
