module

public import MandelbrotArea.RimReturnPlaneSurvivorColor
public import MandelbrotArea.RimReturnProjection
public import MandelbrotArea.SurgeryFlowMetric
public import MandelbrotArea.UniformOmissions
public import MandelbrotArea.RimReturnGapLocalScale
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The cost of deleting one more point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}

/-- A projection continues to lift disks after its target is reduced. -/
public lemma restrict (h : Univalent.Punctured.Projection c U F)
    (t : S ⊆ U) : Univalent.Punctured.Projection c S F :=
  ⟨h.ana,h.at_zero,fun f a m b ↦ h.lifts f a m (b.mono_right t)⟩

/-- Deleting a point reached through an analytic disk charges a definite
fraction of the remaining derivative. No condition is imposed on disks
which will be used later. -/
public lemma spend (h : Univalent.Punctured.Projection c U F)
    (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk U)
    (e : f v = c) (p : ‖v‖ < 1) {S : Set ℂ} (l : S ⊆ U) (u : f 0 ∉ S) :
    ∃ H : ℂ → ℂ, Univalent.Punctured.Projection c S H ∧
      ‖deriv H 0‖ ≤ ‖deriv F 0‖*(1-Univalent.Punctured.loss v/32) := by
  have b : MapsTo (mobius v) Renorm.disk Renorm.disk :=
    fun _ w ↦ mem_ball_zero_iff.mpr (norm_mobius_lt_one p (mem_ball_zero_iff.mp w))
  obtain ⟨G,g,A⟩ := h.lifts (f ∘ mobius v)
    (fun _ w ↦ (a _ (b w)).comp (Flow.mobius_analytic p _ w))
    (by simp [mobius_def,e]) (m.comp b)
  have W := mem_ball_zero_iff.mpr p
  obtain ⟨x,D⟩ := Ramified.root 0 (G v)
  rw [quad,add_zero] at D
  have R : 0 < (1+‖v‖)/2 := by positivity
  have Z : ‖x^2‖ < (1+‖v‖)/2 := by rw [D]; exact (g.shrink W).trans_lt (by linarith)
  obtain ⟨k,B⟩ := Univalent.Punctured.progress R (by linarith) Z
  have q : F (x^2) ∉ S := by
    rw [D,A v W,comp_apply,mobius_def,sub_self,zero_div]
    exact u
  obtain ⟨y,d⟩ := (restrict h l).descend k q
  refine ⟨_,y,?_⟩
  rw [d]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold Univalent.Punctured.loss
  exact B.trans_eq (by ring)

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
