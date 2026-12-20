module

public import MandelbrotArea.RimReturnPlaneSeparatorShadow
public import MandelbrotArea.RimReturnPlaneMotionUniversal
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
# Rigidity at all collisions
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

/-- No positive lower bound on either dynamical derivative is required. -/
public theorem all_flat (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T 0 ε) :
    TendstoLocallyUniformlyOn (fun v ↦ relativeVisit c (κ₀ v) (I₀ v) (J₁ v))
      (fun _ ↦ 1) (L:Filter ι) (ball 0 1) := by
  by_cases H : ∃ η : ℝ, 0 < η ∧ ∀ᶠ v in (L:Filter ι), η ≤ ‖dyn c (I₀ v+1)‖
  · obtain ⟨η,p,F⟩ := H
    apply revisit_flat L s f b t p
    intro ε q
    filter_upwards [w ε q,F] with v V G
    exact ⟨V.1,V.2.first,V.2.last,G,V.2.bounded,V.2.next,V.2.gap⟩
  have K := late_levels s b w
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε u x m
  obtain ⟨α,o,q⟩ := exists_between (mem_ball_zero_iff.mp m)
  have p := (norm_nonneg _).trans_lt o
  obtain ⟨d,θ,D,P,G⟩ := shadow s f b t p q u
  have Y : ∀ᶠ v in (L:Filter ι), ‖dyn c (I₀ v+1)‖ ≤ θ := by
    apply Ultrafilter.frequently_iff_eventually.mp
    exact fun F ↦ H ⟨θ,P,F.mono fun _ e ↦ (not_le.mp e).le⟩
  refine ⟨ball 0 α,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr o)),?_⟩
  filter_upwards [K.eventually G,Y,w d D] with v F E A
  intro z y
  have W := A.2.bounded
  have V := A.2.gap
  have Z := norm_pos_iff.mpr (s.no_center (κ₀ v))
  rw [Moment.point,norm_div,div_le_iff₀ Z] at W
  rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ Z] at V
  apply F A.1 (A.2.first.le.trans A.2.last) A.2.last W E V (atScale c (κ₀ v) z)
  rw [mem_closedBall,scale_distance s,mul_comm]
  exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp y).le
    (proximity_pos s.exceptional_mem.2 _).le

public theorem all_velocity (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T 0 ε) :
    Tendsto (fun v ↦ proximity c (κ₀ v) * ‖velocity c (J₁ v) - velocity c (I₀ v)‖)
      (L:Filter ι) (𝓝 0) :=
  flat_derivative s ((w 1 one_pos).mono fun _ h ↦ h.2.first.le.trans h.2.last)
    (all_flat L s f b t w)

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
