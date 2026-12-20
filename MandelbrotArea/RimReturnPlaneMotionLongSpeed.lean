module

public import MandelbrotArea.RimReturnPlaneMotionWidth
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
# Relative derivative at an arbitrary preimage meeting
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
/-- Bound the derivative of any moving preimage relative to a prior
critical value at a coincidence. -/
public lemma long_speed (basis : Nearest c R k Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist a c + 2*D ≤ r) (l : i ≤ k) (b₀ : 1 ≤ B)
    (w : Pull c R (m+1) Z) (g : ‖Z c‖^2 ≤ B*dist (Y c) c)
    (u : Z a = critical i a) :
    ‖deriv (critical i) a - deriv Z a‖ * D ≤
      (Punctures.cost (2*H) B * Span.thickness H + 2)*‖critical i a‖ := by
  have C : Punctures.Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have S : ball a D ⊆ ball c r := ball_subset_ball' (by
    linarith only [dist_comm a c,h,q])
  have W : ball a D ⊆ ball c R :=
    S.trans (ball_subset_ball (by linarith only [q,v]))
  have J := one_pos.trans_le (Punctures.cost_one b₀ (2*H))
  let L := Punctures.cost (2*H) B * Span.thickness H
  have P (x : ℂ) (o : x ∈ ball a D) : ‖Z x‖ ≤ (L+1)*‖critical i x‖ := by
    have U := root_height basis C w (by linarith only [h,q,dist_nonneg (x:=a) (y:=c)])
      (ball_subset_closedBall (S o)) b₀ g
    have V := U.trans (mul_le_mul_of_nonneg_left (basis.uniform s q v t e (S o) l) J.le)
    rw [← mul_assoc] at V
    have A := Span.thickness_pos t
    have T : 0 < L := mul_pos J A
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact V.trans (mul_le_mul_of_nonneg_right (by nlinarith only [T,sq_nonneg L] :
      L ≤ (L+1)^2) (sq_nonneg _))
  have N := crossing_deriv q (w.ana.mono W)
    (show AnalyticOnNhd ℂ (critical i) (ball a D) from
      fun x _ ↦ (critical_entire i).analyticAt x)
    (fun x y ↦ basis.free x (W y) i (Nat.lt_succ_of_le l)) P u
  rw [u,norm_sub_rev] at N
  exact N.trans (by unfold L; ring_nf; exact le_rfl)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
