module

public import MandelbrotArea.WeakSpatialScale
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
# Spatial derivative at Lebesgue points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Spatial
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

/-- A weak complex derivative coincides with the complex-linear part
of any real derivative at almost every point. No regularity of the
real derivative as a function of the base point is needed. -/
public theorem identify (a : Weak f g) (d : Continuous f) (u : LocallyIntegrable g volume) :
    ∀ᵐ x ∂volume, ∀ D, HasFDerivAt f D x → dz D = g x := by
  obtain ⟨C,j,h⟩ := tests
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub u] with x m D v
  by_contra l
  have n : 0 < ‖dz D - g x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr l)
  let ε := (‖dz D - g x‖ / 8) / C
  have p : 0 < ε := by unfold ε;positivity
  obtain ⟨δ,b,e⟩ := Metric.mem_nhds_iff.mp (v.isLittleO.def p)
  have t := m.comp (Besicovitch.tendsto_filterAt volume x)
  have r₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have r₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds b)
  obtain ⟨r,s,i,w⟩ := (r₁.and (r₂.and
    (t.eventually (gt_mem_nhds (show 0 < ‖dz D - g x‖ / 8 by positivity))))).exists
  have r₀ : 0 < r := s
  have q : r < δ := i
  have y : (⨍ z in closedBall x r, ‖g z - g x‖) < ‖dz D - g x‖ / 8 := w
  obtain ⟨φ,c⟩ := h x r r₀
  have g₀ : ∀ z ∈ closedBall x r, ‖f z - (f x + D (z-x))‖ ≤ ε*r := by
    intro z k
    have e₀ := e (mem_ball.mpr ((mem_closedBall.mp k).trans_lt q))
    rw [← sub_sub]
    exact e₀.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm];exact mem_closedBall.mp k) p.le)
  have t₀ := estimate a d u c r₀ g₀
  rw [show ε*C = ‖dz D - g x‖ / 8 from div_mul_cancel₀ _ j.ne'] at t₀
  linarith

end Spatial
end
end MandelbrotArea.Periods.Parapuzzle
