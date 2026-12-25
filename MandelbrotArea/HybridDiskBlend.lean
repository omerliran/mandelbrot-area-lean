module

public import MandelbrotArea.HybridDiskOutside
public import MandelbrotArea.HybridDiskSlice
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
# The transported coefficient on a fixed filled set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace HybridDisk
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Renorm Gluing Corridor Seam Normalize Trail AccessPlane
variable {Φ Ψ H : ℂ ≃ₜ ℂ} {F : ℂ → ℂ → ℂ} {A B L : ℂ → Set ℂ}
  {J : ℂ → ℂ ≃ₜ ℂ} {h₀ : ℂ → ℂ} {m : ℕ}
variable {N : ℂ → ℂ → ℂ}
open LiftDisk Motion Variation Temperate
variable {P : ℂ × ℂ → ℂ → ℂ} {D : Set (ℂ × ℂ)} {W : Set ℂ}
  {γ : ℂ → ℂ × ℂ} {p : ℂ × ℂ} {H₁ H₂ G : ℂ ≃ₜ ℂ} {μ : ℂ → ℂ}
/-- Use the coefficient of the motion on the filled set and keep
the original coefficient unchanged on the complement. -/
@[expose] public def blend (K : Set ℂ) (μ : ℂ → ℂ) (H : ℂ ≃ₜ ℂ) :=
  K.piecewise (Variation.coeff H) μ

public theorem varies (d : Variation.Disk J r) (K : Set ℂ) (μ : ℂ → ℂ) :
    ∀ᵐ x ∂volume, AnalyticOnNhd ℂ (fun t ↦ blend K μ (J t) x) (ball 0 r) := by
  filter_upwards [d.holomorphic] with x i
  by_cases h : x ∈ K
  · simpa only [blend,piecewise,h,ite_true] using i.1
  simp only [blend,piecewise,h,ite_false]
  exact fun _ _ ↦ analyticAt_const

public theorem data (d : Variation.Disk J r) (s : MeasurableSet E)
    (v : E ⊆ closedBall (0:ℂ) R) (u : AEStronglyMeasurable μ volume)
    (b : ∀ᵐ z ∂volume, ‖μ z‖ ≤ t)
    (m : ∀ z ∉ closedBall (0:ℂ) R, μ z = 0) (i : a ∈ ball (0:ℂ) (r/2)) :
    AEStronglyMeasurable (blend E μ (J a)) volume ∧
    (∀ᵐ z ∂volume, ‖blend E μ (J a) z‖ ≤ max t (1/2)) ∧
    ∀ z ∉ closedBall (0:ℂ) R, blend E μ (J a) z = 0 := by
  have j := mem_ball_zero_iff.mp i
  have l : 0 < r := by linarith [norm_nonneg a]
  have w : a ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (by linarith)
  refine ⟨AEStronglyMeasurable.piecewise s.nullMeasurableSet (d.measurable w).restrict
    u.restrict,?_,?_⟩
  · filter_upwards [d.holomorphic,b] with z h p
    by_cases q : z ∈ E
    · rw [blend,piecewise,ite_eq_left q]
      apply (h.2 a w).trans
      apply le_trans _ (le_max_right _ _)
      rw [one_div,← div_eq_inv_mul,div_le_iff₀ l]
      linarith
    simpa only [blend,piecewise,q,ite_false] using p.trans (le_max_left t (1/2))
  intro z k
  rw [blend,piecewise,ite_eq_right (mt (@v z) k),m _ k]

end HybridDisk
end
end MandelbrotArea.Periods.Parapuzzle
