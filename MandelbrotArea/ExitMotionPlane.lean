module

public import MandelbrotArea.ExitMotionEscape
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
# Homeomorphisms fixed at infinity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace LiftDisk
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Renorm Gluing Corridor Seam Normalize Trail AccessPlane
variable {Φ Ψ H : ℂ ≃ₜ ℂ} {F : ℂ → ℂ → ℂ} {A B L : ℂ → Set ℂ}
  {J : ℂ → ℂ ≃ₜ ℂ} {h₀ : ℂ → ℂ} {m : ℕ}
variable {N : ℂ → ℂ → ℂ}
/-- A continuous injection fixed near infinity is a homeomorphism.
Surjectivity uses the index on a sufficiently large circle. -/
public theorem onto (d : Continuous f) (i : Injective f)
    (h : ∀ z, R ≤ ‖z‖ → f z = z) : ∃ H : ℂ ≃ₜ ℂ, (H : ℂ → ℂ) = f := by
  have s : Surjective f := by
    intro y
    let s := max R (‖y‖ + 1)
    have l : ‖y‖ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have a : Power (fun z ↦ f z - y) 0 1 (sphere 0 s) := by
      apply (power_shift (mem_ball_zero_iff.mpr l)).congr
      intro z u
      change z - y = f z - y
      rw [h _ (show R ≤ ‖z‖ by rw [mem_sphere_zero_iff_norm.mp u]; exact le_max_left _ _)]
    obtain ⟨x,_,v⟩ := a.exists_root ((norm_nonneg _).trans_lt l) one_pos
      (d.sub continuous_const).continuousOn
    exact ⟨x,sub_eq_zero.mp v⟩
  have p : IsProperMap f := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨d,?_⟩
    exact tendsto_id.congr' ((tendsto_norm_cocompact_atTop.eventually
      (eventually_ge_atTop R)).mono fun z j ↦ (h z j).symm)
  exact ⟨(Equiv.ofBijective f ⟨i,s⟩).toHomeomorphOfContinuousClosed d p.isClosedMap,rfl⟩

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
