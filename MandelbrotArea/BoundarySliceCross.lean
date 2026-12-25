module

public import MandelbrotArea.BoundarySliceSplit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

import Ray.Multibrot.Basic
import Ray.Multibrot.Isomorphism
import Ray.Misc.Cobounded
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# A totally disconnected level cannot cross a disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace LevelLine
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
/-- No totally disconnected level can separate the two ends of a
diameter by the sign of a continuous real-valued function. -/
public theorem crossing (d : ContinuousOn u (closedBall (0:ℂ) 1))
    (j : u (-1) < 0) (l : 0 < u 1) :
    ¬ IsTotallyDisconnected {z ∈ closedBall (0:ℂ) 1 | u z = 0} := by
  intro t
  let S := {z ∈ closedBall (0:ℂ) 1 | u z = 0}
  have k : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_closedBall.isClosed_eq d continuousOn_const) (fun _ i ↦ i.1)
  obtain ⟨h,a,m,v⟩ := sign k t (fun i ↦ j.ne i.2) (fun i ↦ l.ne' i.2)
  let f := fun z ↦ (u z : ℂ) + z.im * I
  let g := fun z ↦ (u z : ℂ) + h z * I
  have c : ContinuousOn f (closedBall (0:ℂ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn d).add
      ((Complex.continuous_ofReal.comp Complex.continuous_im).continuousOn.mul_const _)
  have b : ContinuousOn g (closedBall (0:ℂ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn d).add
      ((Complex.continuous_ofReal.comp a).continuousOn.mul_const _)
  have i : Power f 0 1 (sphere (0:ℂ) 1) := by
    apply rotate (power_linear _ _) (c.mono sphere_subset_closedBall)
    intro z r
    simp only [f,sub_zero,Complex.add_re,Complex.add_im,Complex.mul_I_re,
      Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
    by_cases e : z.im = 0
    · left
      rcases ends r e with y|y
      · rw [y,Complex.neg_re,Complex.one_re];linarith
      rw [y,Complex.one_re, mul_one];exact l
    exact Or.inr (mul_self_pos.mpr e)
  have y : Power g 0 1 (sphere (0:ℂ) 1) := by
    apply rotate i (b.mono sphere_subset_closedBall)
    intro z r
    simp only [g,f,Complex.add_re,Complex.add_im,Complex.mul_I_re,
      Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
    by_cases e : u z = 0
    · exact Or.inr (v z ⟨sphere_subset_closedBall r,e⟩ r)
    exact Or.inl (mul_self_pos.mpr e)
  obtain ⟨z,r,e⟩ := y.exists_root one_pos one_pos b
  have p : u z = 0 := by simpa [g] using congrArg Complex.re e
  apply m z ⟨ball_subset_closedBall r,p⟩
  simpa [g] using congrArg Complex.im e

end LevelLine
end
end MandelbrotArea.Periods.Parapuzzle
