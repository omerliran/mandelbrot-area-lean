module

public import MandelbrotArea.HybridDiskCompare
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
# Conjugate normalized charts differ conformally outside the base filled set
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
/-- The moving chart composed with the motion is already normalized.
It realizes the new label at one fixed point. Relative to the initial
chart it is conformal everywhere off the original filled set. -/
public theorem matching (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (m : Model f U S Φ H₁ a) (l : Model g V T Ψ H₂ b)
    (k : Fits f g S Φ Ψ G) (v : (0:ℂ) ∈ filled f U)
    (h : ∀ z, R ≤ ‖z‖ → G z = z)
    (p : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ H₁ z)
    (q : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ H₂ z) :
    (G.trans H₂) (f 0) = b ∧
    Tendsto (fun z ↦ (G.trans H₂) z - z) (cocompact ℂ) (𝓝 0) ∧
    ∀ z ∉ filled f U, DifferentiableAt ℂ (H₁.symm.trans (G.trans H₂)) (H₁ z) := by
  have y := compare d e m l k
  have z₀ : H₁ (f 0) = a := by
    simpa [plane,d.critical,m.chart.zero,quad] using m.relation 0
  refine ⟨?_,?_,?_⟩
  · have u := pin_value y
    rw [← z₀,Homeomorph.trans_apply,H₁.symm_apply_apply] at u
    exact u
  · apply l.normalized.congr'
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with z i
    rw [Homeomorph.trans_apply,h z i]
  have m₀ : (0:ℂ) ∈ boundedSet a := by
    rw [← m.chart.image];exact ⟨0,v,m.chart.zero⟩
  have u (x) (i : x ∉ closedBall (0:ℂ) R) : DifferentiableAt ℂ (G.trans H₂) x := by
    apply (q x i).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem i] with z j
    have s : R < ‖z‖ := lt_of_not_ge fun a ↦ j (mem_closedBall_zero_iff.mpr a)
    rw [Homeomorph.trans_apply,h z s.le]
  obtain ⟨_,_,r₀⟩ := relative_outside p u
  intro z i
  apply propagate m₀ y r₀
  rwa [← m.chart.image,H₁.injective.mem_set_image]

end HybridDisk
end
end MandelbrotArea.Periods.Parapuzzle
