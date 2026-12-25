module

public import MandelbrotArea.PlaneCoefficientDerivative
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

/-!
# Orientation of the limiting direction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Variation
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

public lemma Disk.base (h : Disk L R) (x : ℂ) : Variation.angle (L 0) x = I := by
  rw [show (L 0 : ℂ → ℂ) = id from funext h.start,
    angle_eq (hasFDerivAt_id (𝕜:=ℝ) x) (by simp)]
  simp

/-- A single conull set works at all parameters, via a countable
dense set of differentiability tests and local uniform distortion. -/
public lemma Disk.off_real (h : Disk L R) :
    ∀ᵐ x ∂volume, ∀ t ∈ ball (0:ℂ) R, (Variation.angle (L t) x).im ≠ 0 := by
  obtain ⟨A,c,m⟩ := TopologicalSpace.exists_countable_dense ℂ
  have e : ∀ᵐ x ∂volume, ∀ t ∈ A, t ∈ ball (0:ℂ) R →
      DifferentiableAt ℝ (L t) x ∧ DifferentiableAt ℝ (L t).symm (L t x) := by
    apply (ae_ball_iff c).mpr
    intro t _
    by_cases a : t ∈ ball (0:ℂ) R
    · exact (h.join a).ae_both.mono fun _ j _ ↦ j
    exact Eventually.of_forall fun _ i ↦ (a i).elim
  filter_upwards [e] with x d t j v
  obtain ⟨r,p,u⟩ := exists_between (mem_ball.mp j)
  obtain ⟨C,_,b⟩ := h.bound u (dist_nonneg.trans p.le)
  let f := fun s ↦ (Variation.angle (L s) x).im
  have y : ContinuousAt f t :=
    Complex.continuous_im.continuousAt.comp_of_eq (h.angle x t j).continuousAt rfl
  have l : ∀ᶠ s in 𝓝 t, s ∈ ball (0:ℂ) r ∧ C * |f s| < 1 :=
    (isOpen_ball.eventually_mem (mem_ball.mpr p)).and
      ((y.abs.const_mul C).eventually (gt_mem_nhds (by simp [f,v])))
  obtain ⟨D,i,o,q⟩ := _root_.eventually_nhds_iff.mp l
  obtain ⟨s,k,z⟩ := m.exists_mem_open o ⟨t,q⟩
  obtain ⟨p₀,u₀⟩ := i s z
  obtain ⟨a₀,b₀⟩ := d s k (ball_subset_ball u.le p₀)
  exact u₀.not_ge (lower a₀.hasFDerivAt (one_point a₀ b₀)
    (b _ (ball_subset_closedBall p₀) x))

public theorem Disk.upper (h : Disk L R) :
    ∀ᵐ x ∂volume, ∀ t ∈ ball (0:ℂ) R, 0 < (Variation.angle (L t) x).im := by
  filter_upwards [h.off_real] with x d t i
  let f := fun s ↦ (Variation.angle (L s) x).im
  have a : ContinuousOn f (ball 0 R) :=
    Complex.continuous_im.comp_continuousOn (h.angle x).continuousOn
  have b := mem_ball_self (x:=(0:ℂ)) (pos_of_mem_ball i)
  by_contra! k
  obtain ⟨s,j,u⟩ := (convex_ball (0:ℂ) R).isPreconnected.intermediate_value i b a
    (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨k,by simp [f,h.base]⟩)
  exact d _ j u

end Variation
end
end MandelbrotArea.Periods.Parapuzzle
