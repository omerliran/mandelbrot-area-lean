module

public import MandelbrotArea.RimReturnPlaneMotionTarget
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
# Uniform bounds for all returns with a common precritical target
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

public lemma compare_target (p : 0 < R) (h : Schottky.clear c R (n+1))
    (u : 0 < k) (v : i+k ≤ n) (Z₀ : Pull c R k Z) (a₀ : x ∈ closedBall c (R/2))
    (b₀ : 1 ≤ K) : Relative K (Punctures.cost 2 K) ‖critical i c‖ ‖Z c‖
      ‖critical i x‖ ‖Z x‖ := by
  have C : Punctures.Core c R (R/2) (R/2) 2 := ⟨by positivity,by linarith,by linarith⟩
  have A : AnalyticOnNhd ℂ (critical i) (ball c R) :=
    fun x _ ↦ (critical_entire i).analyticAt x
  have y : ∀ a ∈ ball c R, Z a ≠ 0 := by
    cases k with
    | zero => omega
    | succ k => exact Z₀.nonzero h (by omega)
  apply Rescaling.carry C (mem_closedBall_self (by positivity)) a₀ b₀ A Z₀.ana
    (fun x j ↦ h x j i (by omega)) y
  intro a l e
  apply h a l (k+i) (by omega)
  rw [critical_eq,iterate_add_apply,← critical_eq,e,Z₀.ends _ l]

/-- A single precritical point controls the relative sizes of all
orbit values reaching this scale with enough time left. -/
public theorem simultaneous (p : 0 < R) (h : Schottky.clear c R (n+1))
    (u : 0 < k) (v : i+k ≤ n) (w : j+k ≤ n)
    (g : (quad c)^[k] z = 0) (a₀ : x ∈ closedBall c (R/2))
    (m : 2*dist z (critical i c) ≤ ‖critical i c‖)
    (l : ‖critical j c‖ ≤ 2*‖critical i c‖) :
    ‖critical j x‖ ≤ (Punctures.cost 2 4)^2 * ‖critical i x‖ := by
  obtain ⟨Z,W,L⟩ := Punctures.extend h (mem_ball_self p) (by omega) g
  have y : (1:ℝ) ≤ 4 := by norm_num
  have U := compare_target p h u v W a₀ y
  have V := compare_target p h u w W a₀ y
  rw [L] at U V
  have E := dist_triangle z (critical i c) 0
  have F := dist_triangle (critical i c) z 0
  rw [dist_zero_right,dist_zero_right] at E F
  rw [dist_comm (critical i c)] at F
  have S := U.lower (by
    linarith only [m,norm_nonneg (critical i c),E])
  have B := V.upper (by
    linarith only [F,m,l])
  rw [sq,mul_assoc]
  exact B.trans (mul_le_mul_of_nonneg_left S (zero_le_one.trans (Punctures.cost_one y 2)))

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
