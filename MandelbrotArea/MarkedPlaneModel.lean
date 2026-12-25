module

public import MandelbrotArea.MarkedPlaneExtension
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
/-!
# Normalized principal models for an exterior marking
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Normalize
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
open MomentDbar
variable {A₀ : ℂ ≃ₜ ℂ}

/-- The principal map with its actual normalization and the conjugacy
in the escaping basin, in addition to the hybrid chart. -/
public structure Model (f : ℂ → ℂ) (U S : Set ℂ) (Φ H : ℂ ≃ₜ ℂ) (w : ℂ) : Prop where
  chart : Principal f U w H
  normalized : Tendsto (fun z ↦ H z - z) (cocompact ℂ) (𝓝 0)
  relation : ∀ z, H (plane f S Φ z) = quad w (H z)

public theorem model (q : QuadraticLike f U V) (d : Frame f U S Φ)
    (i : ∀ᶠ z in cocompact ℂ, Φ z = z) (h : PrincipalOn A₀ (filled f U))
    (e : Tendsto (fun z ↦ A₀ z - z) (cocompact ℂ) (𝓝 0))
    (a : DifferentiableOn ℂ A₀ (interior (filled f U)))
    (y : Differentiable ℂ (fun w ↦ A₀ (plane f S Φ (A₀.symm w)))) :
    Model f U S Φ A₀ (A₀ (f 0)) := by
  let g := fun w ↦ A₀ (plane f S Φ (A₀.symm w))
  have u (z) : g (A₀ z) = A₀ (plane f S Φ z) := by simp [g]
  have v (z) (m : z ∈ S) : A₀ (f z) = g (A₀ z) := by rw [u];simp [plane,m]
  obtain ⟨o,t⟩ := centered (c:=0) (g:=g) q y e
    ((exterior d i).mono fun _ m ↦ by rw [u,m])
    ((d.open_disk.eventually_mem d.critical).mono v)
  have l (z) : A₀ (plane f S Φ z) = quad (A₀ (f 0)) (A₀ z) := by rw [← u,t]
  have b := subset_closure.trans d.compact
  have r (z) (m : z ∈ S) : A₀ (f z) = quad (A₀ (f 0)) (A₀ z) := by rw [v _ m,t]
  refine ⟨⟨o,h,a,⟨S,d.open_disk,d.contains,b,r⟩,
    Gluing.image_eq q.compact d.contains b r Φ.continuous ?_⟩,e,l⟩
  intro z m
  obtain ⟨j,k⟩ := progress d m
  exact ⟨_,j,by simpa [plane,m] using l z,k⟩

end Normalize
end
end MandelbrotArea.Periods.Parapuzzle
