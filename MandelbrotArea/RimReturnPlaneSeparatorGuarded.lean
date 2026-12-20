module

public import MandelbrotArea.RimReturnPlaneSeparatorScaleSparse
public import MandelbrotArea.RimReturnPlaneMotionExterior
public import MandelbrotArea.RimReturnPlaneSeparatorShadow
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
# Lag conditions without a lower bound on the first derivative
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

/-- The indices i < j specify the lag q = j-i.  The parameter disk
is indexed separately by k.  The two visits may have opposite signs.
No derivative bound is imposed on either visit. -/
public structure GuardedLag (l : Filter ι) (c : ℂ) (κ₀ I₀ J₁ : ι → ℕ)
    (σ₁ : ι → ℂ) : Prop where
  step : ∀ᶠ v in l, I₀ v < J₁ v ∧ σ₁ v ^ 2 = 1
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l,
    dist (σ₁ v * critical (J₁ v) c) (critical (I₀ v) c) ≤ ε*‖critical (I₀ v) c‖
  room : ∀ α : ℝ, 0 < α → α < 1 → ∀ N : ℕ, ∀ᶠ v in l,
    Schottky.clear c (α*proximity c (κ₀ v)) (I₀ v + N*(J₁ v-I₀ v) + 1)
  separate : ∀ N : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ v in l,
    ∀ d ≤ N*(J₁ v-I₀ v), ∀ z, (quad c)^[d] z = 0 →
      ‖critical (I₀ v) c‖ ≤ K*dist (critical (I₀ v) c) z
  roots : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ᶠ v in l,
    ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ z, (quad c)^[m*(J₁ v-I₀ v)] z = 0 ∧
      dist z (critical (I₀ v) c) ≤ ε*‖critical (I₀ v) c‖

namespace GuardedLag

public lemma unit_sign (h : o ^ 2 = 1) : ‖o‖ = 1 := by
  have X := congrArg norm h
  rw [norm_pow,norm_one] at X
  nlinarith only [X,norm_nonneg o]

public lemma signed_iter (h : o ^ 2 = 1) (d : 0 < m) (c z : ℂ) :
    (quad c)^[m] (o*z) = (quad c)^[m] z := by
  cases m with
  | zero => omega
  | succ i =>
    rw [iterate_succ_apply,iterate_succ_apply,show quad c (o*z) = quad c z by
      change (o*z)^2+c = z^2+c
      rw [mul_pow,h,one_mul]]

public lemma signed_motion (h : o ^ 2 = 1) (d : 0 < m) (W : Schottky.Pull c R m Z) :
    Schottky.Pull c R m (fun a ↦ o*Z a) := by
  refine ⟨fun a x ↦ analyticAt_const.mul (W.ana a x),?_⟩
  intro a x
  rw [signed_iter h d]
  exact W.ends a x

public lemma follow_root (u : 0 < ε) (H : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {R r D : ℝ} {m i n : ℕ} {Z : ℂ → ℂ},
      Punctures.Core c R r D H → 0 ≤ r → 0 < m → Schottky.Pull c R m Z →
      Schottky.clear c R (n+1) → i+m ≤ n →
      dist (Z c) (critical i c) ≤ d*‖critical i c‖ →
      ∀ a ∈ closedBall c r, dist (Z a / critical i a) 1 ≤ ε := by
  obtain ⟨d,p,F⟩ := keep_close_core H u
  refine ⟨d,p,?_⟩
  intro c R r D m i n Z C r₀ m₀ W A h
  apply F C r₀ m₀ W (fun a x ↦ A a x _ (by omega))
  intro a x y
  apply A a x (i+m) (by omega)
  rw [← critical_split,y,W.ends a x]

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
