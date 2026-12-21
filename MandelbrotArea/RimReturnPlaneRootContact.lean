module

public import MandelbrotArea.RimReturnPlaneRootFirst
public import MandelbrotArea.SurgeryRootFloorConnectedGrowth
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
# Crossing a central pullback forces a strictly earlier small post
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- A connected pullback of a small central target that meets c is
tiny unless there was a strictly earlier small critical value. -/
public lemma contact (s : c ∉ attracting) (p : 0 < R) (a : IsPreconnected S)
    (h : c ∈ S) (m : x ∈ S) (b : MapsTo ((quad c)^[n]) S (ball 0 R))
    (e : ∀ i < n, 32*R ≤ ‖critical i c‖) : dist x c < 16384*R^2 := by
  have D := mem_ball_zero_iff.mp (b h)
  rw [← critical_eq] at D
  have t : 1 ≤ 256*‖dyn c (n+1)‖ := by
    have X := OrbitPower.local_return (no_short_of_out s (n+1)) (Nat.succ_pos n)
      (fun i l ↦ by linarith only [D,e i (by omega),p])
    simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one,div_self (by positivity : (n:ℝ)+1 ≠ 0),
      Real.one_rpow] using X
  have W (i) (l : i < n) : 8*R ≤ dist (critical i c) (critical n c) := by
    rw [dist_eq_norm]
    linarith only [e i l,D,norm_sub_norm_le (critical i c) (critical n c),p]
  obtain ⟨g,H,o⟩ := land (by positivity : 0 < 8*R) (critical_eq n c).symm W
  have A : MapsTo ((quad c)^[n]) S (ball (critical n c) (8*R*(1/2))) := by
    intro y u
    rw [mem_ball,dist_eq_norm]
    linarith only [norm_sub_le ((quad c)^[n] y) (critical n c),mem_ball_zero_iff.mp (b u),D,p]
  have Q := RootFloor.connected_growth H le_rfl a A (o.symm ▸ h) m
  have E := H.slope Charts.center_mem
  rw [o] at Q E
  change ‖dyn c n‖*‖deriv g 0‖ = _ at E
  rw [Rescaling.critical_step] at t
  linarith only [Q,mul_le_mul_of_nonneg_right t (norm_nonneg (deriv g 0)),
    congrArg (· * ‖critical n c‖) E,mul_le_mul_of_nonneg_left D.le p.le,sq_nonneg R]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
