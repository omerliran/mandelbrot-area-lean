module

public import MandelbrotArea.ExitMotionHomeo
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
# Plane motion for every disk with empty filled interior at the base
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
/-- If the base filled set has empty interior, the whole family
can be followed by holomorphic motions conjugating the marked planes. -/
public theorem Family.conjugacy (d : Family F A B L J r R)
    (h : interior (filled (F 0) (A 0)) = ∅) :
    ∃ X : ℂ → ℂ ≃ₜ ℂ, Variation.Disk X r ∧
      ∀ t ∈ ball (0:ℂ) r, Fits (F 0) (F t) (L 0) (J 0) (J t) (X t) ∧
        ∀ z, R ≤ ‖z‖ → X t z = z := by
  obtain ⟨N,m,u⟩ := d.motion
  have l : Dense (filled (F 0) (A 0))ᶜ := by
    intro x
    rw [closure_compl,h,compl_empty]
    exact mem_univ _
  have e := d.cell 0 d.origin
  have s : Supported (filled (F 0) (A 0))ᶜ N r R := by
    refine ⟨l,m,?_⟩
    intro z j
    have w : z ∉ L 0 := fun v ↦ j.not_gt (d.bound _ d.origin _ v)
    refine ⟨fun v ↦ w (e.frame.contains v),fun t i ↦ ?_⟩
    rw [(u t i).1 _ w,d.fixed _ d.origin _ j]
    exact (J t).symm_apply_eq.mpr (d.fixed t i _ j).symm
  obtain ⟨X,a,b⟩ := s.extend
  refine ⟨X,a,?_⟩
  intro t i
  refine ⟨fit e (d.cell _ i) l ?_ ?_,fun z j ↦ (b t i (s.far z j).1).trans
    ((s.far z j).2 _ i)⟩
  · intro x k
    exact (b t i (show x ∉ filled (F 0) (A 0) from fun v ↦ k (e.frame.contains v))).trans
      ((u _ i).1 x k)
  intro x j k
  have w : F 0 x ∉ filled (F 0) (A 0) := by
    intro v
    apply k
    intro n
    cases n with
    | zero => exact e.frame.compact (subset_closure j)
    | succ m => exact v m
  rw [b _ i w,b _ i k,(u _ i).2 _ j k]

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
