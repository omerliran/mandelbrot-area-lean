module

public import MandelbrotArea.RimReturnPlaneSeparatorLagTrap
public import MandelbrotArea.RimReturnPlaneMotionReverse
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
# Reverse derivative bounds from a protected lag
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

namespace GuardedLag
open MandelbrotArea.Periods.Renorm.Visits.Rescaling.Span.Powers (model)
variable {σ₁ : ι → ℂ}

public theorem reverse (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) (n : ℕ) :
    ∀ᶠ v in l, ∀ a ∈ ball c (α*proximity c (κ₀ v)),
      ‖model (I₀ v) a / model (J₁ v) a‖ ^ n ≤ 2 := by
  obtain ⟨δ,y,z,W⟩ := small_power n
  filter_upwards [w.exterior s p q y z,w.flat s p q y,w.step,w.room _ p q 1]
    with v E G g C a u
  have D := g.1
  have t : I₀ v + 1 * (J₁ v-I₀ v) = J₁ v := by omega
  rw [t] at C
  rw [model_reverse D.le (C a u _ (by omega)) (model_clear C u D.le)]
  have X := G a (ball_subset_closedBall u)
  rw [dist_comm,dist_eq_norm] at X
  have V : 1-δ ≤ ‖relativeMap a (I₀ v) (J₁ v) 1‖ := by
    have U := norm_sub_norm_le (1:ℂ) (σ₁ v * relativeMap a (I₀ v) (J₁ v) 1)
    rw [norm_one,norm_mul,unit_sign g.2,one_mul] at U
    linarith only [U,X]
  have i := sub_pos.mpr z
  apply le_trans _ W
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (mul_pos i i)
    (mul_le_mul (E _ (ball_subset_closedBall u)).le V i.le (norm_nonneg _))

public theorem neutral_power (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (Z : Tendsto (fun v ↦ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
      l (𝓝 1)) (n : ℕ) :
    Tendsto (fun v ↦ ‖model (I₀ v) c / model (J₁ v) c‖ ^ n) l (𝓝 1) := by
  have H : Tendsto (fun v ↦ σ₁ v * relativeMap c (I₀ v) (J₁ v) 1) l (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε u
    filter_upwards [w.flat s (by norm_num : (0:ℝ)<1/2) (by norm_num) (half_pos u)] with v f
    exact lt_of_le_of_lt (f _ (mem_closedBall_self
      (mul_nonneg (by norm_num) (proximity_pos s.exceptional_mem.2 _).le))) (half_lt_self u)
  have U : Tendsto (fun v ↦ ‖relativeMap c (I₀ v) (J₁ v) 1‖) l (𝓝 1) := by
    have G := H.norm
    rw [norm_one] at G
    apply G.congr'
    filter_upwards [w.step] with v g
    rw [norm_mul,unit_sign g.2,one_mul]
  have J := ((Z.mul U).inv₀ (by norm_num)).pow n
  simp only [one_mul,inv_one,one_pow] at J
  apply J.congr'
  filter_upwards [w.step] with v g
  rw [model_reverse g.1.le (s.no_center _) (mul_ne_zero
    (no_short_of_out s.exceptional_mem.2 _).nonzero (s.no_center _))]

end GuardedLag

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
