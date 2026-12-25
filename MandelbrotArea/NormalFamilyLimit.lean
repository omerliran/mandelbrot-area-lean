module

public import MandelbrotArea.NormalFamilyInject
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
/-!
# Uniformly controlled disks survive the limit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Temperate
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

open AccessPlane
open MandelbrotArea.Periods.Susceptibility.Phase.Blocks.TestResponse
variable {τ : ℂ} {L : ℂ → ℂ ≃ₜ ℂ} {D₁ : ℂ →L[ℝ] ℂ}

open RiemannSphere OneDimension Renorm.Julia
open scoped OnePoint RiemannSphere

open Variation
variable {α C₀ : ℝ} {β₀ : ℝ → ℝ}

variable {ι₀ : Type} {A₁ : ι₀ → ℂ → ℂ ≃ₜ ℂ} {u₀ : Ultrafilter ι₀} {ω : ℝ → ℝ}
/-- The whole disk persists under a simultaneous ultrafilter limit of
the normalized principal solutions. -/
public theorem Family.limit (h : Family A₁ r B ω) (u₀ : Ultrafilter ι₀) :
    ∃ L : ℂ → ℂ ≃ₜ ℂ, Disk L r ∧ ∀ t ∈ ball (0:ℂ) r, Control (L t) B ω ∧
      ∀ z, Tendsto (fun i ↦ A₁ i t z) (u₀ : Filter ι₀) (𝓝 (L t z)) := by
  choose! L p using fun t m ↦ h.homeo u₀ (a:=t) m
  have j (t) (m : t ∈ ball (0:ℂ) r) : Control (L t) B ω :=
    control_limit (F:=fun i ↦ A₁ i t) (fun i ↦ h.control i _ m) (p t m)
  refine ⟨L,⟨?_,?_⟩,fun t i ↦ ⟨j t i,p t i⟩⟩
  · intro z
    have o := mem_ball_self (x:=(0:ℂ)) (zero_lt_one.trans h.large)
    exact tendsto_nhds_unique (p 0 o z) (tendsto_const_nhds.congr
      fun i ↦ ((h.disk i).start z).symm)
  intro z
  have d (i) := ((h.disk i).point z).differentiableOn
  have l := local_limit (Z:=fun i t ↦ A₁ i t z) (f:=fun t ↦ L t z) isOpen_ball d
    (fun i t m ↦ (h.control i _ m).size z) (fun t m ↦ p t m z)
  exact (l.differentiableOn (Eventually.of_forall d) isOpen_ball).analyticOnNhd isOpen_ball

public lemma exterior {F : ι₀ → ℂ → ℂ} {l : Filter ι₀} [l.NeBot]
    (d : ∀ i, Control (F i) B ω)
    (a : ∀ i z, z ∉ closedBall (0:ℂ) R → DifferentiableAt ℂ (F i) z)
    (e : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ f z := by
  intro z m
  let U := (closedBall (0:ℂ) R)ᶜ ∩ ball (0:ℂ) (‖z‖+1)
  have o : IsOpen U := isClosed_closedBall.isOpen_compl.inter isOpen_ball
  have n : z ∈ U := ⟨m,mem_ball_zero_iff.mpr (by linarith)⟩
  have g (i) : DifferentiableOn ℂ (F i) U := fun w j ↦ (a i w j.1).differentiableWithinAt
  have s (i) (w) (j : w ∈ U) : ‖F i w‖ ≤ B + (‖z‖+1) :=
    ((d i).size w).trans (by gcongr;exact (mem_ball_zero_iff.mp j.2).le)
  have k := local_limit o g s (fun t _ ↦ e t)
  exact (k.differentiableOn (Eventually.of_forall g) o).differentiableAt (o.mem_nhds n)

end Temperate
end
end MandelbrotArea.Periods.Parapuzzle
