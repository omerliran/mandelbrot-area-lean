module

public import MandelbrotArea.SurgeryIsolatedSums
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

/-!
# Necessity of the coefficient inequalities on smaller disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Isolated
open MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public theorem low_of_sphere (p : 0 < R)
    (h : ∀ z ∈ sphere x (4*R), ‖dyn z n‖ ≤ 64) : Low x n R := by
  intro j _
  let f := fun z ↦ (LocalSize.dynP x n).eval z
  have d : Differentiable ℂ f := by unfold f; fun_prop
  have b (z : ℂ) (u : z ∈ sphere (0:ℂ) (4*R)) : ‖f z‖ ≤ 64 := by
    unfold f
    rw [LocalSize.eval_dynP]
    apply h
    rw [mem_sphere,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact mem_sphere_zero_iff_norm.mp u
  have v := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by positivity : 0 < 4*R) d.differentiableOn.diffContOnCl b
  rw [← LocalSize.poly_coeff,coeff,norm_div,Complex.norm_natCast]
  rw [le_div_iff₀ (by positivity)] at v
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (64:ℝ)]
  exact v
end Isolated

end
end MandelbrotArea.Periods.Surgery
