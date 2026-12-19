module

public import MandelbrotArea.RimReturnPlaneExchangeStretch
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
# Converting expansion and inverse radii to local motion control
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
/-- Only the orbits which come back to this same disk are tested. -/
@[expose] public def Fast (c : ℂ) (U : Set ℂ) (o : ℂ) (r d : ℝ) : Prop :=
  ∀ z ∈ closedBall o r, ∀ n : ℕ, 0 < n → (quad c)^[n] z ∈ closedBall o r →
    (∀ i < n, (quad c)^[i] z ∉ U) →
    10^20 ≤ ‖deriv ((quad c)^[n]) z‖ ∧
      ∃ g, Lift c g ((quad c)^[n] z) n d ∧ g ((quad c)^[n] z) = z

public structure LocalScale (o : ℂ) (r d R : ℝ) : Prop where
  pos : 0 < R
  small : 2*R ≤ r
  wide : 10^10*R ≤ d
  margin : 64*R*(‖o‖+R) ≤ d*r

namespace LocalScale
variable (h₁ : LocalScale o r d R)
include h₁

public lemma part : closedBall o R ⊆ closedBall o r :=
  closedBall_subset_closedBall (by linarith only [h₁.small,h₁.pos])

public lemma limit : 0 < d := by linarith only [h₁.wide,h₁.pos]

public lemma capture (l : Lift c g w n d) (a : dist z w ≤ 2*R)
    (p : g z ∈ closedBall o R) : g w ∈ closedBall o r := by
  have j := h₁.limit
  have e := l.motion (z:=z) (by linarith only [a,h₁.wide,h₁.pos])
  have t : d*dist (g z) (g w) ≤ 32*R*(‖o‖+R) := by
    have x : ‖g w‖ ≤ ‖o‖ + R + dist (g z) (g w) := by
      linarith only [mem_closedBall.mp p,dist_triangle (g w) (g z) o,
        dist_comm (g w) (g z),dist_triangle (g w) o 0,dist_zero_right (g w),dist_zero_right o]
    linarith only [e,mul_le_mul_of_nonneg_left x h₁.pos.le,
      mul_le_mul_of_nonneg_right a (norm_nonneg (g w)),
      mul_le_mul_of_nonneg_right h₁.wide (dist_nonneg (x:=g z) (y:=g w)),
      mul_nonneg h₁.pos.le (dist_nonneg (x:=g z) (y:=g w))]
  have f : 2*dist (g z) (g w) ≤ r := by
    apply le_of_mul_le_mul_left _ j
    linarith only [h₁.margin,t]
  rw [mem_closedBall]
  linarith only [f,h₁.small,mem_closedBall.mp p,dist_triangle (g w) (g z) o,
    dist_comm (g w) (g z)]

public lemma displacement (t : Fast c U o r d) (l : Lift c g w n d)
    (a : 0 < h₀) (u : h₀ ≤ R) (v : w ∈ closedBall o R)
    (j : ∀ i < n, (quad c)^[i] (g w) ∉ U) (m : dist z w ≤ 2*h₀)
    (p : g z ∈ closedBall o R ∨ g w ∈ closedBall o R) :
    10^17*dist (g z) (g w) ≤ h₀ := by
  have k : g w ∈ closedBall o r :=
    p.elim (h₁.capture l (by linarith only [m,u])) (fun h ↦ h₁.part h)
  have e := (t _ k _ l.pos (by rw [l.base];exact h₁.part v) j).1
  have f := l.chain (mem_ball_self l.radius)
  have N : 10^20*‖deriv g w‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans_eq f
  have F := (physical_growth l.ana l.inj (z:=z)
    (by linarith only [m,u,h₁.wide,h₁.pos])).1
  linarith only [a,F,mul_le_mul_of_nonneg_right m (norm_nonneg (deriv g w)),
    mul_le_mul_of_nonneg_left N a.le]

end LocalScale

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
