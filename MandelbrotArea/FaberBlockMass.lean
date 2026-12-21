module

public import MandelbrotArea.FaberBlockFirst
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The first block of the Dirichlet mass of a high row
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
namespace Block
@[expose] public def width (n : ℕ) := shift n - 1
@[expose] public def degree (n : ℕ) := ((2^n:ℕ):ℝ)

public lemma width_add (n : ℕ) : width n + 1 = shift n :=
  Nat.sub_add_cancel (shift_pos n)

public lemma width_eq (n : ℕ) : width n + 2 = 2*2^n := by
  rw [show width n + 2 = width n + 1 + 1 from rfl,width_add,shift_eq]

public lemma width_large (p : 1 ≤ n) : 2^n ≤ width n := by
  have h : 2 ≤ 2^n := Nat.pow_le_pow_right (n:=2) (by decide) p
  have k := width_eq n
  omega

public lemma width_step (n : ℕ) : width n ≤ width (n+1) := by
  unfold width
  rw [shift_next]
  omega

public lemma width_top : Tendsto width atTop atTop := by
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun n e ↦ width_large e) ?_
  exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))

public lemma degree_double (n : ℕ) : degree (n+1) = 2 * degree n := by
  simp only [degree,pow_succ',Nat.cast_mul,Nat.cast_ofNat]

@[expose] public def blockMass (n : ℕ) :=
  ∑ j ∈ range (shift n), 4*π*((2^n-1+j:ℕ):ℝ)*‖coeff (rest n) (2^n-1+j)‖^2

@[expose] public def amount (j : ℕ) := π * ‖bcoeff 2 j‖^2
@[expose] public def cost (j : ℕ) := (j:ℝ)*amount j
@[expose] public def prefixMass (n : ℕ) := ∑ j ∈ range (width n), cost j
@[expose] public def scaleSum (n : ℕ) := ∑ j ∈ range (width n), amount j
end Block
end
end MandelbrotArea.Faber
