module

public import MandelbrotArea.FaberDynamicalScale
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

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

/-!
# The odd-power form of the dynamical area formula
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
open Block Layers
open Profile
namespace Dynamical

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

@[expose] public def insideSet (c a : ℂ) := (curve c a '' norm_Ioi 1)ᶜ
@[expose] public def area (c a : ℂ) := volume.real (insideSet c a)/π
@[expose] public def weight (c a : ℂ) (m : ℕ) :=
  (2*(m:ℝ)+1)*‖(a^2)^(m+1)*polynomial (m+1) c‖^2

public lemma weight_nonneg (c a : ℂ) (m : ℕ) : 0 ≤ weight c a m := by
  unfold weight
  positivity

public lemma full_sum (v : a ≠ 0) (h : ‖a‖ ≤ height c) :
    HasSum (fun j : ℕ ↦ (j:ℝ) * ‖coeff (scale c a) (j+1)‖^2) (1-area c a) := by
  have H := gronwall_volume_sum (scale_analytic v h) (by rw [scale,mul_zero,zero])
    (curve_injective v h)
  have t := H.div_const π
  rw [sub_div,div_self Real.pi_pos.ne'] at t
  refine t.congr_fun fun j ↦ ?_
  rw [mul_assoc,mul_div_cancel_left₀ _ Real.pi_pos.ne']
  rfl

public theorem series (v : a ≠ 0) (h : ‖a‖ ≤ height c) :
    HasSum (weight c a) (1-area c a) := by
  let g (m : ℕ) := 2*m+1
  have G : Injective g := fun _ _ p ↦ by unfold g at p;omega
  have Z (j : ℕ) (e : j ∉ Set.range g) :
      (j:ℝ)*‖coeff (scale c a) (j+1)‖^2 = 0 := by
    have y : ¬2 ∣ j+1 := fun l ↦ e ⟨j/2,by unfold g;omega⟩
    rw [scale_coeff h,stretch,ite_eq_right y,mul_zero,norm_zero,zero_pow (by decide),mul_zero]
  refine ((G.hasSum_iff Z).mpr (full_sum v h)).congr_fun fun m ↦ ?_
  rw [Function.comp_apply,scale_coeff h,stretch,ite_eq_left (by unfold g;omega),
    show g m+1=2*(m+1) by unfold g;omega,show 2*(m+1)/2=m+1 by omega,pow_mul]
  simp only [g,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,weight,model]

public theorem finite (v : a ≠ 0) (h : ‖a‖ ≤ height c) (J : Finset ℕ) :
    ∑ m ∈ J, weight c a m ≤ 1 :=
  (sum_le_hasSum J (fun _ _ ↦ weight_nonneg _ _ _) (series v h)).trans
    (sub_le_self _ (div_nonneg measureReal_nonneg Real.pi_pos.le))
end Dynamical
end
end MandelbrotArea.Faber
