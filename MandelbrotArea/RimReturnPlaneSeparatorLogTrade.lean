module

public import MandelbrotArea.RimReturnPlaneSeparatorQuietCoverage
public import MandelbrotArea.SurgeryHarnack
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
# Balancing two Harnack estimates on the same parameter disk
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

namespace Compensation
open MandelbrotArea.Periods.Renorm.Visits.Rescaling.Span.Powers (model model_analytic)
open Real (log)

/-- The reverse Harnack inequality expressed as an upper bound on
the logarithm, retaining the full radius dependence. -/
public lemma log_upper (p : 0 < R) (u : s < 1)
    (h : AnalyticOnNhd ℂ g (ball c R)) (k : 0 < K)
    (H : ∀ x ∈ ball c R, 1 < K*‖g x‖) (j : a ∈ closedBall c (s*R)) :
    (1-s)*log (K*‖g a‖) ≤ (1+s)*log (K*‖g c‖) := by
  have D := sub_pos.mpr u
  have C := H _ (mem_ball_self p)
  have U := mem_closedBall.mp j
  have V := closedBall_subset_ball (mul_lt_of_lt_one_left p u) j
  have A := H _ V
  have E := Punctures.Contacts.harnack (T:=s/(1-s)) p k C h
    (fun x t ↦ (H x t).le) le_rfl V (by
      rw [dist_comm,div_mul_eq_mul_div,le_div_iff₀ D]
      linarith only [U])
  have X := pos_of_mul_pos_right (one_pos.trans C) k.le
  have Y := pos_of_mul_pos_right (one_pos.trans A) k.le
  have J := Real.log_le_log Y E
  rw [Real.log_mul (Real.exp_pos _).ne' X.ne',Real.log_exp] at J
  have L := mul_le_mul_of_nonneg_right J D.le
  rw [add_mul,mul_assoc _ (s/(1-s)),div_mul_cancel₀ _ D.ne'] at L
  rw [Real.log_mul k.ne' Y.ne',Real.log_mul k.ne' X.ne']
  rw [Real.log_mul k.ne' X.ne'] at L
  linarith only [L]

public lemma trade {a b u v : ℝ} (p : 0 ≤ s) (q : s < 1)
    (n : 2*(1+s)^2 ≤ (N:ℝ)*(1-s)^2)
    (h : (1-s)*a ≤ (1+s)*b) (l : (1-s)*v ≤ (1+s)*u)
    (k : N*u ≤ a) (r : 0 ≤ u) : 2*v ≤ b := by
  have D := (sub_pos.mpr q).le
  have E : 0 < 1+s := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos E (sub_pos.mpr q))
  linarith only [mul_le_mul_of_nonneg_right n r,
    mul_le_mul_of_nonneg_left h D,
    mul_le_mul_of_nonneg_left l E.le,
    mul_le_mul_of_nonneg_left k (sq_nonneg (1-s))]

end Compensation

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
