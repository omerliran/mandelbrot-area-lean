module

public import MandelbrotArea.RimReturnPlaneExchangeQuiet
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
# A local growth bound from first returns with a buffer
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
/-- The bound contains no norm or growth term on the outer part of the disk. -/
public theorem local_bound (e : ‖c‖ ≤ 2) (b : Budget c 0 F X) (t : 0 ≤ X)
    (p : closedBall o R ⊆ ball (0:ℂ) 4) (h : AnalyticOnNhd ℂ F (closedBall o R))
    (m : MeasurableSet U) (v : U ⊆ ball (0:ℂ) 4)
    (n : MeasurableSet W) (w : W ⊆ ball (0:ℂ) 4)
    (d : Quiet c U o R) (j : Arrival c U W o R) (a : z ∈ closedBall o (R/2)) :
    R^2*‖F z‖ ≤ 4*10^19*((∫ z in W, ‖F z‖) + X) + 8*R^2*‖F o‖ := by
  have r := mem_closedBall.mp a
  have r₀ : 0 ≤ R := by linarith only [r,dist_nonneg (x:=z) (y:=o)]
  have q : z ∈ closedBall o R := mem_closedBall.mpr (by linarith only [r,r₀])
  have s : ContinuousOn (fun x ↦ (R-dist x o)^2*‖F x‖) (closedBall o R) :=
    ContinuousOn.mul (f:=fun y ↦ (R-dist y o)^2) (by fun_prop) h.continuousOn.norm
  obtain ⟨x,u,l⟩ := (isCompact_closedBall o R).exists_isMaxOn ⟨z,q⟩ s
  have J : (R-dist z o)^2*‖F z‖ ≤ (R-dist x o)^2*‖F x‖ := l q
  have y : (R-dist x o)^2*‖F x‖ ≤
      10^19*((∫ z in W, ‖F z‖) + X) + 2*R^2*‖F o‖ := by
    rcases (mem_closedBall.mp u).eq_or_lt with k|k
    · rw [k,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
      have G : 0 ≤ ∫ z in W, ‖F z‖ := integral_nonneg fun _ ↦ norm_nonneg _
      positivity
    let r' := (R-dist x o)/1024
    have l' : R-dist x o = 1024*r' := by unfold r'; ring
    have H₁ : Peak F o x R r' := ⟨h,by unfold r';linarith only [k],l',fun _ a ↦ by
      rw [← l'];exact l a⟩
    exact H₁.weight e b t p m v n w d j
  have f := pow_le_pow_left₀ (show 0 ≤ R/2 by positivity)
    (show R/2 ≤ R - dist z o by linarith only [r]) 2
  linarith only [y,J,mul_le_mul_of_nonneg_right f (norm_nonneg (F z))]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
