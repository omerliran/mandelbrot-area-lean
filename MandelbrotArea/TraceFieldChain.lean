module

public import MandelbrotArea.TraceFieldMoving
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

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Pulling back a direction under the quadratic skew product
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Field
open Form
open Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p a₁ a₂ a₃ a₄ : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

variable {φ ψ : P → ℝ} {G G' : ℕ → P → ℝ} {A₀ A₁ : P → ℝ} {d₀ : P → P}

@[expose] public def next (p : P) : P := (p.1,quad p.1 p.2)
@[expose] public def pull (e : P) (p : P) : P := (2*p.2*e.1,e.2-e.1)

public lemma regular_next : ContDiff ℝ 2 next :=
  contDiff_fst.prodMk ((contDiff_snd.pow 2).add contDiff_fst)

public lemma regular_pull (e : P) : ContDiff ℝ 2 (pull e) :=
  ((contDiff_const.mul contDiff_snd).mul contDiff_const).prodMk contDiff_const

public lemma back : next ⁻¹' window ⊆ window := by
  intro p hp
  refine ⟨⟨hp.1.1,?_⟩,hp.2⟩
  have U : ‖p.1‖ ≤ 4 := mem_closedBall_zero_iff.mp hp.1.1
  have W : ‖p.2^2 + p.1‖ ≤ 4 := mem_closedBall_zero_iff.mp hp.1.2
  have D := norm_sub_le (p.2^2+p.1) p.1
  rw [add_sub_cancel_right,norm_pow] at D
  apply mem_closedBall_zero_iff.mpr
  nlinarith

public lemma power (n : ℕ) (p e : P) :
    fderiv ℂ (Green.poly (n+1)) p (pull e p) =
      2*p.2 * fderiv ℂ (Green.poly n) (next p) e := by
  have X := Tube.split p.1 p.2 1 n
  have h : mulAt p.1 p.2 1 = 2*p.2 := by
    rw [mulAt_step]
    simp [mulAt,orbit,point]
  have k : response p.1 p.2 1 = 1 := by rw [response_step,response_zero,mul_zero,zero_add]
  rw [Directional.expand (pull e p),Directional.expand e,Green.left,Green.left,
    Green.right,Green.right,Nat.add_comm n 1,X.1,X.2,h,k]
  simp only [next,pull,iterate_one]
  ring

public theorem chain (n : ℕ) (p e : P) :
    portion (pull e p) (n+1) p =
      ‖2*p.2‖^2 * (portion e n (next p) / 2) := by
  have A : Green.poly (n+1) p = Green.poly n (next p) := iterate_succ_apply ..
  rw [portion_eq,portion_eq,power,A,norm_mul,mul_pow,pow_succ,mul_inv_rev]
  ring
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
