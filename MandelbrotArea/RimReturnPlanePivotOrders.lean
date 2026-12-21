module

public import MandelbrotArea.RimReturnPlanePivotDirect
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# All Taylor orders on a common disk determined by one early prefix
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Pivot
open Revisit

/-- Cauchy's inequality applied to the displacement. -/
public lemma cauchy (p : 0 < R)
    (H : ∀ a ∈ closedBall c R, ‖critical i a-critical i c‖ ≤ ε*‖critical i c‖)
    (j : ℕ) (q : 0 < j) :
    R^j*‖iteratedDeriv j (critical i) c‖ ≤ (j.factorial:ℝ)*(ε*‖critical i c‖) := by
  let F := fun a ↦ critical i a-critical i c
  have D : Differentiable ℂ F := (critical_entire i).sub_const _
  have W := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j p
    D.differentiableOn.diffContOnCl (fun a u ↦ H a (sphere_subset_closedBall u))
  unfold F at W
  rw [iteratedDeriv_fun_sub ((critical_entire i).analyticAt c).contDiffAt contDiffAt_const,
    iteratedDeriv_const,ite_eq_right q.ne',sub_zero,le_div_iff₀ (pow_pos p j),mul_comm] at W
  exact W

/-- All positive Taylor orders are bounded on one common scale.
The index of the derivative and the visit may be chosen last. -/
public theorem orders (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (v : 1 ≤ L) (e : 0 < ε) (N : ℕ) :
    ∃ A δ d : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ < 1/2 ∧ 0 < d ∧ ∀ {k : ℕ},
      Shielded c k B → ‖critical k c‖ < d →
      ∃ m, N*(m+1) < k ∧ T*‖critical k c‖ < ‖critical m c‖ ∧
        ‖critical m c‖ ≤ A*‖critical k c‖ ∧
        (∀ i < m, A*‖critical k c‖ < ‖critical i c‖) ∧
        ∀ R, 0 < R → R ≤ δ*proximity c k → weights c m*R ≤ L*‖critical k c‖^2 →
          ∀ i ≤ k, ‖critical i c‖ ≤ T*‖critical k c‖ → ∀ j : ℕ, 0 < j →
            R^j*‖iteratedDeriv j (critical i) c‖ ≤ (j.factorial:ℝ)*(ε*‖critical i c‖) := by
  obtain ⟨A,δ,d,u,r,w,o,F⟩ := positions s f b t v e N
  refine ⟨A,δ,d,u,r,w,o,?_⟩
  intro k U Y
  obtain ⟨m,G,J,X,D,K⟩ := F U Y
  refine ⟨m,G,J,X,D,?_⟩
  intro R l Z W i I Q j q
  apply cauchy l _ j q
  intro a H
  have V := mem_closedBall.mp H
  exact K a (V.trans Z) ((mul_le_mul_of_nonneg_left V (weights_pos c m).le).trans W) i I Q
end Pivot
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
