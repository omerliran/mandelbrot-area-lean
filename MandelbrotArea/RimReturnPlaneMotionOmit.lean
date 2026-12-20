module

public import MandelbrotArea.RimReturnPlaneMotionSeparation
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
# Two omissions for the normalized lag map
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

/-- A marked preimage and zero supply the two omissions needed
to control the lag map on a disk about the first marked visit. -/
public theorem lag_omits (p : critical i c ≠ 0) (e : 1 ≤ K) (l : i < j)
    (g : (quad c)^[m] z = 0) (u₀ : 0 < m)
    (h : ∀ d, 0 < d → d ≤ j-i+m → ∀ y, (quad c)^[d] y = 0 →
      ‖critical i c‖ ≤ K*dist (critical i c) y)
    (v : a ∈ ball (1:ℂ) (1/K)) :
    (quad c)^[j-i] (critical i c*a) ≠ 0 ∧
    (quad c)^[j-i] (critical i c*a) ≠ z := by
  have A : 0 < K := one_pos.trans_le e
  have B : K*dist (critical i c) (critical i c*a) < ‖critical i c‖ := by
    have H := (lt_div_iff₀ A).mp (mem_ball.mp v)
    rw [dist_comm,dist_eq_norm,← mul_sub_one, norm_mul,← dist_eq_norm]
    linarith only [mul_lt_mul_of_pos_left H (norm_pos_iff.mpr p)]
  constructor
  · exact fun E ↦ B.not_ge (h _ (Nat.sub_pos_of_lt l) (by omega) _ E)
  intro E
  apply B.not_ge
  apply h (m+(j-i)) (by omega) (by omega)
  rw [iterate_add_apply,E,g]

@[expose] public def relativeMap (c : ℂ) (i j : ℕ) (z : ℂ) :=
  (quad c)^[j-i] (critical i c*z)/critical i c

public theorem relative_bound (p : critical i c ≠ 0) (e : 1 ≤ K) (l : i < j)
    (g : (quad c)^[m] z = 0) (u₀ : 0 < m) (v₀ : z ≠ 0)
    (h : ∀ d, 0 < d → d ≤ j-i+m → ∀ y, (quad c)^[d] y = 0 →
      ‖critical i c‖ ≤ K*dist (critical i c) y)
    (b₀ : 1 ≤ B) (q : ‖critical j c‖ ≤ B*‖z‖) (w : ‖z‖ ≤ B*‖critical i c‖)
    (v : a ∈ closedBall (1:ℂ) (1/K/2)) :
    ‖relativeMap c i j a‖ ≤ Punctures.cost 2 B * B := by
  have P := one_pos.trans_le e
  have C : Punctures.Core 1 (1/K) (1/K/2) (1/K/2) 2 :=
    ⟨by positivity,by linarith,by linarith⟩
  let F (t : ℂ) := (quad c)^[j-i] (critical i c*t)
  have J : AnalyticOnNhd ℂ F (ball 1 (1/K)) :=
    fun x _ ↦ (iterate_entire c (j-i) _ (mem_univ _)).comp
      (analyticAt_const.mul analyticAt_id)
  have A := Rescaling.carry C (mem_closedBall_self (by positivity)) v b₀ J
    (show AnalyticOnNhd ℂ (fun _ ↦ z) (ball (1:ℂ) (1/K)) from analyticOnNhd_const) (fun _ t ↦ (lag_omits p e l g u₀ h t).1)
    (fun _ _ ↦ v₀) (fun _ t ↦ (lag_omits p e l g u₀ h t).2)
  have E : F 1 = critical j c := by
    unfold F
    rw [mul_one,critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
  rw [E] at A
  rw [relativeMap,norm_div,div_le_iff₀ (norm_pos_iff.mpr p),mul_assoc]
  exact (A.upper q).trans
    (mul_le_mul_of_nonneg_left w (zero_le_one.trans (Punctures.cost_one b₀ _)))

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
