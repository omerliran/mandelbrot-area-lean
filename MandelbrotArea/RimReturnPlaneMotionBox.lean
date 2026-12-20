module

public import MandelbrotArea.RimReturnPlaneMotionOmit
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
# A uniform product of parameter and dynamical disks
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
/-- A common bound on the product of a parameter disk and a
dynamical disk. The scale is the first marked value at the very
parameter where the map is evaluated. -/
public theorem relative_box (u : Schottky.clear c R (n+1)) (p : 0 < R)
    (b₀ : 1 ≤ K) (l : i < j)
    (s : ∀ d, d+i ≤ n → ∀ z, (quad c)^[d] z = 0 →
      ‖critical i c‖ ≤ K*dist (critical i c) z)
    (h : 0 < m) (q : j+m ≤ n) (e : (quad c)^[m] z = 0)
    (y : 2*dist z (critical i c) ≤ ‖critical i c‖)
    (f : ‖critical j c‖ ≤ 2*‖critical i c‖)
    (g : a ∈ closedBall c (R/2)) (w : x ∈ closedBall (1:ℂ) (1/Punctures.cost 2 K/2)) :
    ‖relativeMap a i j x‖ ≤ Punctures.cost 2 (Punctures.cost 2 4)*Punctures.cost 2 4 := by
  have C : Punctures.Core c R (R/2) (R/2) 2 := ⟨by positivity,by linarith,by linarith⟩
  obtain ⟨Z,X,V⟩ := Punctures.extend u (mem_ball_self p) (by omega) e
  have A := u a (C.inside g) i (by omega)
  have J : (1:ℝ) ≤ 4 := by norm_num
  have E := compare_target p u h q X g J
  have I := compare_target p u h (by omega : i+m ≤ n) X g J
  rw [V] at E I
  have W : Z a ≠ 0 := by
    cases m with
    | zero => omega
    | succ m => exact X.nonzero u (by omega) a (C.inside g)
  refine relative_bound A (Punctures.cost_one b₀ 2) l (X.ends a (C.inside g)) h W ?_
    (Punctures.cost_one J 2) (E.upper ?_) (I.lower ?_) w
  · intro d d₀ j₀ v U
    exact moved_separation u (half_pos p).le C g b₀ s d₀ (by omega) U
  · have H := dist_triangle (critical i c) z 0
    rw [dist_zero_right,dist_zero_right,dist_comm (critical i c)] at H
    linarith only [y,f,H]
  have H := dist_triangle z (critical i c) 0
  rw [dist_zero_right,dist_zero_right] at H
  linarith only [y,H,norm_nonneg (critical i c)]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
