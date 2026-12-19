module

public import MandelbrotArea.RimReturnPlaneDeliveryLift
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
# A return estimate uniform over intermediate times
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- Retarget an intermediate image toward a strong terminal position.
Only the terminal derivative has a lower bound. -/
public theorem route (Ω : Source c k r R A B δ) (a : i ≤ j) (b : j ≤ k)
    (p : 0 < ν) (v : 512*ν ≤ 1) (m : z ∈ ball c (ν*R))
    (t : 1 ≤ T) (u : ‖Moment.point c k j‖ ≤ T) (d : η ≤ ‖dyn c (j+1)‖)
    (e : dist y ((quad c)^[i] z/critical k c) ≤
      dist ((quad c)^[i] z/critical k c) (Moment.point c k i))
    (g : ‖(quad c)^[i] z/critical k c‖ ≤ M)
    (l : 0 < μ) (w : 16*μ ≤ 1) (h : 8*μ*(2*M) < dist y (Moment.point c k i)) :
    μ*η/(16*T*A) <
        dist ((quad c)^[j-i] (critical k c*y)/critical k c) (Moment.point c k j) ∧
      dist ((quad c)^[j-i] (critical k c*y)/critical k c) (Moment.point c k j) ≤
        8*(32*ν)*T := by
  have a₀ := a.trans b
  obtain ⟨y₀,u₀,H⟩ := Delivery.lift Ω a₀ p v m e
  have z₀ := (size Ω a₀ v m).trans (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2))
  have E : 16*(32*ν) ≤ 1 := by linarith only [v]
  rw [← H,← iterate_add_apply,Nat.sub_add_cancel a]
  refine ⟨lt_of_not_ge (fun J ↦ h.not_ge ?_),Reach.entry Ω b u (by positivity) E u₀⟩
  have Q := Reach.entry Ω a₀ z₀ l w (Reach.inverse t Ω.norm l w Ω b d u
    (Reach.shrink Ω E u₀) J)
  rwa [H,mul_div_cancel_left₀ _ (Ω.returns.no_center k)] at Q

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
