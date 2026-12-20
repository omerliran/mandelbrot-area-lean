module

public import MandelbrotArea.RimReturnPlaneLagResonance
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
# Joint convergence on disks with moving base points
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
open Continuation Duo
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

/-- Bounded analytic families on a disk converge along an ultrafilter,
also at moving points and for derivatives. -/
public lemma converge_disk (L : Ultrafilter ι) (a : ∀ i, AnalyticOnNhd ℂ (Y i) univ)
    (b : ∀ i, ∀ z ∈ ball (0:ℂ) R, ‖Y i z‖ ≤ K) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (0:ℂ) R) ∧
    ∀ x ∈ ball (0:ℂ) R, ∀ P : ι → ℂ, Tendsto P (L:Filter ι) (𝓝 x) →
      Tendsto (fun i ↦ Y i (P i)) (L:Filter ι) (𝓝 (F x)) ∧
      Tendsto (fun i ↦ deriv (Y i) (P i)) (L:Filter ι) (𝓝 (deriv F x)) := by
  have U : Holomorphic (L:Filter ι) Y (ball 0 R) :=
    fun _ _ ↦ ⟨1,one_pos,Eventually.of_forall fun i ↦ (a i).mono (subset_univ _)⟩
  have B : ball (0:ℂ) R ⊆ regularSet (L:Filter ι) Y :=
    fun _ m ↦ ⟨_,isOpen_ball.mem_nhds m,K,Eventually.of_forall b⟩
  obtain ⟨F,A,V⟩ := regular_limit L U isOpen_ball B
  have E : ∀ᶠ i in (L:Filter ι), AnalyticOnNhd ℂ (Y i) (ball 0 R) :=
    Eventually.of_forall fun i ↦ (a i).mono (subset_univ _)
  have H := Plane.uniform E isOpen_ball B (f:=F) (fun z m ↦
    (V z m).comp tendsto_id tendsto_const_nhds)
  refine ⟨F,A,?_⟩
  intro x h P T
  have M : Tendsto P (L:Filter ι) (𝓝[ball 0 R] x) := by
    rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds h)]; exact T
  exact ⟨H.tendsto_comp (A x h).continuousAt.continuousWithinAt h M,
    (H.deriv (E.mono (fun _ u ↦ u.differentiableOn)) isOpen_ball).tendsto_comp
      (A x h).deriv.continuousAt.continuousWithinAt h M⟩

public lemma squeeze_pair (h : Tendsto a₁ l (𝓝 0)) (v : ∀ i, dist (P₀ i) a ≤ a₁ i) :
    Tendsto P₀ l (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  exact (h.eventually (gt_mem_nhds e)).mono fun i r ↦ (v i).trans_lt r

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
