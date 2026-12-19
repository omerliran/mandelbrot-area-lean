module

public import MandelbrotArea.RimReturnPlaneContinuationReflected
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
# Clearance at the center of a common family of charts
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


/-- Return charts in which the pre-final orbit over the center has clearance. -/
public structure Safe (c u o : ℂ) (d K A : ℝ) (n : ℕ) (G : ℂ → ℂ) : Prop where
  family : Family G K
  right : Branch c u o d n G
  avoids : Avoid c u (u*G 0) n A

@[expose] public def fromChart (u o : ℂ) (d : ℝ) (G : ℂ → ℂ) (z : ℂ) :=
  u*G (unit o d (z/u))

public lemma at_target (v : u ≠ 0) :
    fromChart u o d G (u*z) = u*G (unit o d z) := by
  rw [fromChart,mul_div_cancel_left₀ _ v]

public lemma at_center (v : u ≠ 0) :
    fromChart u o d G (u*o) = u*G 0 := by
  rw [at_target v,unit,sub_self,zero_div]

public lemma chart_lift (v : u ≠ 0) (p : 0 < d) (a : 0 < n)
    (h : Family G K) (g : Branch c u o d n G) :
    Lift c (fromChart u o d G) (u*o) n (‖u‖*d) := by
  have j := norm_pos_iff.mpr v
  have M (z : ℂ) (m : z ∈ ball (u*o) (‖u‖*d)) : unit o d (z/u) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,unit_norm o _ p,div_lt_one p,Plane.shifted v,
      div_lt_iff₀ j,mul_comm d]
    exact mem_ball.mp m
  refine ⟨a,mul_pos j p,?_,?_⟩
  · intro z m
    have H : AnalyticAt ℂ (fun z ↦ unit o d (z/u)) z :=
      ((analyticAt_id.div_const).sub analyticAt_const).div_const
    exact analyticAt_const.mul ((h.analytic _ (M z m)).comp (f:=fun z ↦ unit o d (z/u)) H)
  intro z m
  rw [fromChart,g _ (M z m),target_unit _ _ p,mul_div_cancel₀ _ v]

public lemma safe_of_landing (v : u ≠ 0) (p : 0 < d) (a : 0 < n)
    (h : dist y o ≤ d/128) (s : dist x o ≤ d)
    (l : Lift c g (u*y) n (‖u‖*(2*d))) (m : g (u*y) = u*x)
    (j : ‖deriv ((quad c)^[n]) (u*x)‖ < 10^20) (t : Avoid c u (u*x) n A) :
    ∃ G, Safe c u o d (size o d) (A/2) n G ∧ G (unit o d y) = x := by
  obtain ⟨G,F,B,E⟩ := bounded v p h s l m j
  have L := chart_lift v p a F B
  have V := norm_pos_iff.mpr v
  have R := recenter L (z:=u*y) (mul_pos V (half_pos p))
    (by rw [dilate,←mul_add];exact mul_le_mul_of_nonneg_left (by linarith) V.le)
  have T : Avoid c u (fromChart u o d G (u*y)) n A := by
    rwa [at_target v,E]
  have H := avoid_near R T (z:=u*o) (by
    rw [dilate,mul_left_comm,dist_comm o y]
    exact mul_lt_mul_of_pos_left (by linarith) V)
  rw [at_center v] at H
  exact ⟨G,⟨F,B,H⟩,E⟩

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
