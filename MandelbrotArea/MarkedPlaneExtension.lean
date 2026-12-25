module

public import MandelbrotArea.MarkedPlanePin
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
# The marked exterior gives a global quadratic germ at infinity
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

/-- The exterior map in a fixed frame. -/
@[expose] public def outer (Φ : ℂ ≃ₜ ℂ) (z : ℂ) := Φ.symm ((Φ z)^2)

/-- The globally defined quadratic gluing. -/
@[expose] public def plane (f : ℂ → ℂ) (S : Set ℂ) (Φ : ℂ ≃ₜ ℂ) :=
  S.piecewise f (outer Φ)

public lemma seam (h : Frame f U S Φ) (e : x ∈ frontier S) : f x = outer Φ x := by
  apply Φ.injective
  rw [h.match_edge _ e,outer,Φ.apply_symm_apply]

public lemma plane_continuous (q : QuadraticLike f U V) (h : Frame f U S Φ) :
    Continuous (plane f S Φ) :=
  continuous_piecewise (fun _ i ↦ seam h i) (q.analytic.continuousOn.mono h.compact)
    (show Continuous (outer Φ) from Φ.symm.continuous.comp (Φ.continuous.pow 2)).continuousOn

public lemma outside (h : Frame f U S Φ) (i : x ∉ S) : 2 ≤ ‖Φ x‖ := by
  by_contra! v
  have a : Φ x ∈ ball (0:ℂ) 2 := mem_ball_zero_iff.mpr v
  rw [← h.round] at a
  exact i (Φ.injective.mem_set_image.mp a)

public lemma progress (h : Frame f U S Φ) (i : x ∉ S) :
    outer Φ x ∉ S ∧ ‖Φ x‖ + 1 ≤ ‖Φ (outer Φ x)‖ := by
  have a := outside h i
  have j : ‖Φ (outer Φ x)‖ = ‖Φ x‖^2 := by rw [outer,Φ.apply_symm_apply,norm_pow]
  constructor
  · intro l
    have u : Φ (outer Φ x) ∈ ball (0:ℂ) 2 := h.round ▸ mem_image_of_mem _ l
    nlinarith [mem_ball_zero_iff.mp u]
  nlinarith

public lemma exterior (h : Frame f U S Φ)
    (v : ∀ᶠ z in cocompact ℂ, Φ z = z) :
    ∀ᶠ z in cocompact ℂ, plane f S Φ z = quad 0 z := by
  filter_upwards [v,(escape 0).eventually v,
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 2)] with z a b l
  have y : z ∉ S := by
    intro u
    have g : Φ z ∈ ball (0:ℂ) 2 := h.round ▸ mem_image_of_mem _ u
    rw [a] at g
    exact l.not_gt (mem_ball_zero_iff.mp g)
  simp only [quad,add_zero] at b ⊢
  apply Φ.injective
  simp only [plane,piecewise,y,ite_false,outer,Homeomorph.apply_symm_apply,a,b]

end Normalize
end
end MandelbrotArea.Periods.Parapuzzle
