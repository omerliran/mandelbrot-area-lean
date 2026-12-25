module

public import MandelbrotArea.TransverseSlice
public import MandelbrotArea.DiskIndexRemove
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
# A fixed coordinate sign preserves the disk index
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
/-- A positive product of corresponding coordinates rules out a
nonpositive real quotient. -/
public lemma slit (j : 0 < a.re * b.re ∨ 0 < a.im * b.im) :
    a / b ∈ Complex.slitPlane := by
  have m : b ≠ 0 := by intro d;simp [d] at j
  rw [Complex.mem_slitPlane_iff]
  by_contra! u
  have e := div_mul_cancel₀ a m
  rcases j with j|j
  · have i := congrArg Complex.re e
    rw [Complex.mul_re,u.2,zero_mul,sub_zero] at i
    rw [← i,mul_assoc] at j
    exact j.not_ge (mul_nonpos_of_nonpos_of_nonneg u.1 (mul_self_nonneg _))
  have i := congrArg Complex.im e
  rw [Complex.mul_im,u.2,zero_mul,add_zero] at i
  rw [← i,mul_assoc] at j
  exact j.not_ge (mul_nonpos_of_nonpos_of_nonneg u.1 (mul_self_nonneg _))

public lemma rotate (d : Power f 0 1 (sphere (0:ℂ) 1)) (c : ContinuousOn g (sphere 0 1))
    (p : ∀ z ∈ sphere (0:ℂ) 1,
      0 < (g z).re * (f z).re ∨ 0 < (g z).im * (f z).im) :
    Power g 0 1 (sphere (0:ℂ) 1) := by
  have i (z) (m : z ∈ sphere (0:ℂ) 1) := d.nonzero m (sphere_ne one_pos m)
  have v : Logged (fun z ↦ g z / f z) (sphere (0:ℂ) 1) := by
    refine ⟨fun z ↦ Complex.log (g z/f z),
      (c.div d.continuous i).clog (fun z m ↦ slit (p z m)),?_⟩
    exact fun z m ↦ Complex.exp_log (Complex.slitPlane_ne_zero (slit (p z m)))
  exact (d.mul_logged v).congr fun z m ↦ mul_div_cancel₀ (g z) (i z m)

end LevelLine
end
end MandelbrotArea.Periods.Parapuzzle
