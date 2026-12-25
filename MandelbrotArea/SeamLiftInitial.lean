module

public import MandelbrotArea.SeamLiftFrame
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
/-!
# The gluing frame from nested disk coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Seam
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor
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

/-- The initial smooth annulus construction needs only its stated
values on two circles and its two disk images. -/
public theorem frame_of_disks (u : DiskMap φ U)
    (v : DiskMap ψ V) (z : φ 0 = 0) (d : ∀ x ∈ disk, f (φ x) = ψ (x^2))
    (l : 0 < r) (m : r < 1) (b : closure U ⊆ ψ '' ball 0 (r^2))
    (a : Φ '' (φ '' ball 0 r) = ball 0 2)
    (e : Φ '' (ψ '' ball 0 (r^2)) = ball 0 4)
    (i : ∀ w ∈ closedBall (0:ℂ) r, Φ (φ w) = ((2/r:ℝ):ℂ) * w)
    (j : ∀ w ∈ sphere (0:ℂ) (r^2), Φ (ψ w) = ((4/r^2:ℝ):ℂ) * w) :
    Frame f U (φ '' ball 0 r) Φ ∧ ∀ z ∈ closure U, ‖Φ z‖ < 4 := by
  have k := (Folding.buffer u m)
  have t : ∀ z ∈ closure U, ‖Φ z‖ < 4 := by
    intro y h
    apply mem_ball_zero_iff.mp
    rw [← e]
    exact ⟨_,b h,rfl⟩
  refine ⟨⟨k.1,k.2.2,⟨_,mem_ball_self l,z⟩,
    Folding.retained u v d l m (subset_closure.trans b),a,?_⟩,t⟩
  intro x g
  rw [k.1.frontier_eq] at g
  have c := Surgery.Perturb.closure_image
    (u.analytic.continuousOn.mono (closedBall_subset_ball m))
  obtain ⟨w,h,rfl⟩ := c g.1
  have n : ‖w‖ = r := (mem_closedBall_zero_iff.mp h).eq_or_lt.resolve_right
    (fun s ↦ g.2 ⟨_,mem_ball_zero_iff.mpr s,rfl⟩)
  have y : w^2 ∈ sphere (0:ℂ) (r^2) := by rw [mem_sphere_zero_iff_norm,norm_pow,n]
  rw [d w (closedBall_subset_ball m h),j _ y,i _ h,mul_pow,← Complex.ofReal_pow,div_pow]
  norm_num

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
