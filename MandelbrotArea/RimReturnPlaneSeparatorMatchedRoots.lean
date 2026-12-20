module

public import MandelbrotArea.RimReturnPlaneSeparatorMatching
public import MandelbrotArea.RimReturnGapNearRoot
public import MandelbrotArea.RimReturnPlaneSeparatorPull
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
# Preimages at bounded multiples of one matched period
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

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

namespace Matching
variable (hw : Matching l c κ₀ I₀ y₁ B T α κ₁ m)
include hw

/-- The depth in lags can depend on the accuracy, but the bound on
that depth does not depend on the index of the visit. -/
public theorem roots (p : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ v in l, ∃ h : ℕ, 0 < h ∧ h ≤ M ∧
      ∃ z, (quad c)^[h*(y₁ v).1] z = 0 ∧
        dist z (critical (I₀ v) c) ≤ ε*‖critical (I₀ v) c‖ := by
  have e : 0 < ε^2/2 := by positivity
  obtain ⟨M,_,H⟩ := Sweep.NearlyNeutral.root
    (show 1 ≤ (T/α)^2+1 by linarith only [sq_nonneg (T/α)]) e κ₁
  refine ⟨M,?_⟩
  filter_upwards [hw.base,hw.visits _ (by norm_num : (0:ℝ)<1/2) M,hw.visits _ e M]
    with v W G J
  obtain ⟨_,b,i,u,_⟩ := W
  obtain ⟨a,g⟩ := hw.location v b i u G.2
  obtain ⟨d,_,l₁,w,t,_⟩ := J.2
  obtain ⟨h,h₀,h₁,x,U,V⟩ := H b hw.infinite a g d (by omega) w.returns w.repels.le
  obtain ⟨z,Z,B₁⟩ := root_near c x (critical (I₀ v) c)
  have h₂ := Nat.mul_pos h₀ w.pos
  refine ⟨h,h₀,h₁,z,?_,?_⟩
  · rw [← Nat.sub_add_cancel h₂,← Nat.succ_eq_add_one,iterate_succ_apply,Z]
    exact V
  · apply le_of_sq_le_sq _ (by positivity)
    change dist z (critical (I₀ v) c)^2 ≤ dist x (critical (I₀ v+1) c) at B₁
    rw [mul_pow]
    linarith only [dist_triangle x (y₁ v).2 (critical (I₀ v+1) c),mem_ball.mp U,t,B₁,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.pos.le (b.earlier _ i) 2)
        (sq_nonneg ε)]

end Matching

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
