module

public import MandelbrotArea.PlaneCoefficientLevel
public import MandelbrotArea.PlaneCoefficientTransfer
public import MandelbrotArea.PlaneMotionCapture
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
# Critical marking and endpoint rigidity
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

open RiemannSphere OneDimension Renorm.Julia
open scoped OnePoint RiemannSphere
/-- The unique point whose image has a single preimage is 0. -/
public lemma pin_origin (e : ∀ z, Y₀ (quad a z) = quad b (Y₀ z)) :
    Y₀ 0 = 0 := by
  let z := Y₀.symm 0
  have i : Y₀ z = 0 := Y₀.apply_symm_apply _
  have n : Y₀ (-z) = 0 := by
    have g := e (-z)
    rw [show quad a (-z) = quad a z by simp [quad],e,i] at g
    exact eq_zero_of_pow_eq_zero (n:=2) (by simpa [quad] using g.symm)
  have v := Y₀.injective (n.trans i.symm)
  have m : z = 0 := by linear_combination -(1/2:ℂ)*v
  exact m ▸ i

public lemma pin_value (e : ∀ z, Y₀ (quad a z) = quad b (Y₀ z)) : Y₀ a = b := by
  simpa [quad,pin_origin e] using e 0

/-- Boundary and escaping parameters cannot move along a holomorphic
family of conjugacies with bounded displacement on each slice. -/
public theorem rigid_disk (h : Disk L R) (i : (1:ℂ) ∈ ball (0:ℂ) R)
    (e : ∀ t ∈ ball (0:ℂ) R, ∀ z, L t (quad a z) = quad (L t a) (L t z))
    (d : ∀ t ∈ ball (0:ℂ) R, ∃ C, ∀ z, ‖L t z - z‖ ≤ C)
    (u : a ∉ interior M ∨ L 1 a ∉ interior M) : L 1 a = a := by
  have g (t) (l : t ∈ ball (0:ℂ) R) : paramPotential (L t a) = paramPotential a := by
    obtain ⟨_,p⟩ := d t l
    exact (preserves (e t l) (pin_origin (e t l)) p).symm
  have v := mem_ball_self (x:=(0:ℂ)) (pos_of_mem_ball i)
  rcases u with w|w
  · exact (constant (h.point a) g v i (by simpa only [h.start] using w)).trans (h.start _)
  exact (constant (h.point a) g i v w).symm.trans (h.start _)

end Variation
end
end MandelbrotArea.Periods.Parapuzzle
