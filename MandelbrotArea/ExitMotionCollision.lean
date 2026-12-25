module

public import MandelbrotArea.ExitMotionLift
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
# Sections through a common point coincide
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
/-- Two lifts of a common section meeting at one parameter are
identical everywhere on the disk. -/
public lemma Track.unique_lift (d : Family F A B L J r R) (p : Track F L J r f)
    (u : AnalyticOnNhd ℂ g (ball 0 r)) (v : AnalyticOnNhd ℂ h₀ (ball 0 r))
    (a₁ : ∀ t ∈ ball (0:ℂ) r, g t ∈ L t ∧ F t (g t) = f t)
    (b₁ : ∀ t ∈ ball (0:ℂ) r, h₀ t ∈ L t ∧ F t (h₀ t) = f t)
    (i : a ∈ ball (0:ℂ) r) (e : g a = h₀ a) : EqOn g h₀ (ball 0 r) := by
  have y := a₁ 0 d.origin
  obtain ⟨m,n,l,k,s⟩ := p.pair d (by rw [← y.2]; exact (d.cell _ d.origin).core y.1)
  have c (t) (j : t ∈ ball (0:ℂ) r) := (s _ j).exhaust (d.cell _ j).ql
    ((d.cell _ j).frame.compact (subset_closure (a₁ _ j).1)) (a₁ _ j).2
  have b (t) (j : t ∈ ball (0:ℂ) r) := (s _ j).exhaust (d.cell _ j).ql
    ((d.cell _ j).frame.compact (subset_closure (b₁ _ j).1)) (b₁ _ j).2
  by_cases o : g a = m a
  · have z : g a ≠ n a := by rw [o]; exact (s _ i).distinct
    exact (sheet (l.analytic d) (k.analytic d) u c i z).trans
      (sheet (l.analytic d) (k.analytic d) v b i (by rwa [← e])).symm
  exact (sheet (k.analytic d) (l.analytic d) u (fun t j ↦ (c t j).symm) i o).trans
    (sheet (k.analytic d) (l.analytic d) v (fun t j ↦ (b t j).symm) i (by rwa [← e])).symm

public lemma Track.same (d : Family F A B L J r R) (p : Track F L J r f)
    (q : Track F L J r g) (i : a ∈ ball (0:ℂ) r) (e : f a = g a) :
    EqOn f g (ball 0 r) := by
  induction p generalizing g with
  | ray x u =>
    cases q with
    | ray y v =>
      have z := (J a).symm.injective e
      exact fun _ _ ↦ congrArg _ z
    | back _ _ b => exact (unround (d.cell _ i).frame u ((congrArg (· ∈ L a) e).mpr (b _ i).1)).elim
  | back p u b ih =>
    cases q with
    | ray y v => exact (unround (d.cell _ i).frame v ((congrArg (· ∈ L a) e).mp (b _ i).1)).elim
    | back q v c =>
      have y := ih q ((b _ i).2.symm.trans ((congrArg (F a) e).trans (c _ i).2))
      exact p.unique_lift d u v b (fun t j ↦ ⟨(c _ j).1,(c _ j).2.trans (y j).symm⟩) i e

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
