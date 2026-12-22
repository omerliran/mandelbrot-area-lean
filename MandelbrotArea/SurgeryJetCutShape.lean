module

public import MandelbrotArea.SurgeryJetCutBound
public import MandelbrotArea.SurgeryJetCutLoss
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
# Uniform remainder after removing the logarithmic Taylor polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace JetCut
open Real (circleAverage)
open CircuitJet
open RadialSum.LogMean.Variance (monomial)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- A test for unusually large logarithmic coefficients. -/
@[expose] public def spike (f : ℂ → ℂ) (L : ℝ) (i : ℕ) :=
  ((i:ℝ)+1)*((i:ℝ)+3)*L < ‖logarithmic f i‖

public theorem residual_size (p : 0 < s) (q : s < 1) (v : 0 ≤ L)
    (u : ∀ i < n, ¬ spike f L i) (m : z ∈ sphere (0:ℂ) s)
    (b : ‖f z‖ ≤ ‖f 0‖ * Real.exp (L/(1-s)^2/2)) :
    ‖corrected f n z - f 0‖ ≤ ‖f 0‖ * (Real.exp (7*L/(2*(1-s)^2)) + 1) := by
  have y := primitive_bound (f:=f) (n:=n) p.le q v (mem_sphere_zero_iff_norm.mp m).le
    (fun i a ↦ le_of_not_gt (u i a))
  have t := (Complex.re_le_norm (-primitive f n z)).trans ((norm_neg _).le.trans y)
  apply (norm_sub_le ..).trans
  rw [corrected,norm_mul,Complex.norm_exp,mul_add,mul_one]
  apply add_le_add_left
  refine (mul_le_mul b (Real.exp_le_exp.mpr t) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  have w := sub_pos.mpr q
  have k : L/(1-s)^2/2+3/(1-s)^2*L=7*L/(2*(1-s)^2) := by
    field_simp
    ring
  rw [k]
end JetCut

end
end MandelbrotArea.Periods.Surgery
