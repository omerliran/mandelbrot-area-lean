module

public import MandelbrotArea.RimReturnPlaneDuoShadow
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
# Lifting a short landing through the last strong visit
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- A nearby landing can be lifted through a strong shielded visit.
Both the distance and the derivative are measured in units of the
radius at the last visit. -/
public lemma terminal_lift (b : 1 ≤ B) (e : 0 < η) (p : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c x : ℂ} {k h : ℕ}, InfiniteReturns c → Shielded c k B →
      η ≤ ‖dyn c (k+1)‖ → (quad c)^[h] x = 0 →
      dist x (critical k c) ≤ d*‖critical k c‖ →
      ∃ y, (quad c)^[k+h] y = 0 ∧ dist y c < ε*‖critical k c‖^2 ∧
        ‖critical k c‖*‖mulAt c y (k+h)‖ ≤ ‖mulAt c x h‖*‖dyn c (k+1)‖ := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  let ν := min ε (1/128)
  have v : 0 < ν := by unfold ν; positivity
  have l : ν ≤ 1/128 := min_le_right ..
  have w : 16*ν ≤ 1 := by linarith only [l]
  refine ⟨ν*η/(16*1*A),by positivity,?_⟩
  intro c x k h s y f H G
  have Ω := F s y f
  have r := Ω.pos
  have t : ‖Moment.point c k k‖ ≤ 1 := by
    rw [Moment.point,norm_div,div_self r.ne']
  obtain ⟨z,Z,Y⟩ := lift_point le_rfl a v w Ω le_rfl f t ((div_le_iff₀ r).mpr G)
  refine ⟨z,?_,?_,?_⟩
  · rw [Nat.add_comm,iterate_add_apply,Y,H]
  · exact (mem_ball.mp Z).trans_le
      (mul_le_mul (min_le_left ..) Ω.width Ω.clear.pos.le p.le)
  have W := Ω.deriv le_rfl (ball_subset_ball (by
    linarith only [mul_le_mul_of_nonneg_right l Ω.clear.pos.le]) Z)
  rw [(state _ _ _).2.deriv] at W
  rw [Nat.add_comm,NeutralCycle.weight_add,Periods.point,Y,norm_mul,Rescaling.critical_step]
  calc
    _ = ‖mulAt c x h‖ * (‖critical k c‖ * ‖mulAt c z k‖) := by ring
    _ ≤ ‖mulAt c x h‖ * (‖critical k c‖ * (2*‖dyn c k‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left W.1 r.le) (norm_nonneg _)
    _ = _ := by ring

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
