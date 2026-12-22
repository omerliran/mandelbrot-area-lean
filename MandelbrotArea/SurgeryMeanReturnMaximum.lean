module

public import MandelbrotArea.SurgeryMeanReturnEdge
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
# Simultaneous lower bounds for value and slope on each sphere
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public theorem peak (d : ∀ z, AnalyticAt ℂ g z) (p : 0 < R) (a : ℂ) :
    ∃ x, dist x a = R ∧ ∀ z ∈ closedBall a R, ‖g z‖ ≤ ‖g x‖ := by
  have v : Differentiable ℂ g := fun z ↦ (d z).differentiableAt
  obtain ⟨x,u,m⟩ := (isCompact_sphere a R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr p.le) v.continuous.norm.continuousOn
  refine ⟨x,mem_sphere.mp u,fun z h ↦ ?_⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (v.differentiableOn (s:=closure (ball a R))).diffContOnCl
  · rw [frontier_ball a p.ne']
    exact fun _ l ↦ m l
  rwa [closure_ball _ p.ne']

/-- The two estimates hold simultaneously at some point of every sphere.
No branch choice or distortion estimate is needed. -/
public theorem steep (H : ↑components) (p : 0 < R) :
    ∃ x, dist x (central H).val = R ∧ R * jac H ≤ ‖dyn x (period H)‖ ∧
      ‖dyn x (period H)‖ ≤ R * ‖deriv (fun z ↦ dyn z (period H)) x‖ := by
  obtain ⟨g,d,h,e⟩ := full_cycles H 1
  simp only [Nat.mul_one,pow_one] at h e
  obtain ⟨x,u,b⟩ := peak d p (central H).val
  have s := b _ (mem_closedBall_self p.le)
  have v := edge (dyn_analytic x (period H)).differentiableAt h p u b
  rw [e] at s
  refine ⟨x,u,?_⟩
  rw [h x,norm_mul,← dist_eq_norm,u]
  exact ⟨mul_le_mul_of_nonneg_left s p.le,mul_le_mul_of_nonneg_left v p.le⟩
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
