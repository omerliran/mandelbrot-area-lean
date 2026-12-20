module

public import MandelbrotArea.RimReturnPlaneMotionRepeat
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
# Closeness throughout a fixed parameter disk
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

/-- A configurable inner disk for a pair of disjoint graphs. -/
public theorem keep_close_core (H : ℝ) (p : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {R r D : ℝ} {m i : ℕ} {Z : ℂ → ℂ},
      Punctures.Core c R r D H → 0 ≤ r → 0 < m → Pull c R m Z →
      (∀ a ∈ ball c R, critical i a ≠ 0) →
      (∀ a ∈ ball c R, critical i a ≠ Z a) →
      dist (Z c) (critical i c) ≤ d*‖critical i c‖ →
      ∀ a ∈ closedBall c r, dist (Z a / critical i a) 1 ≤ ε := by
  let K := max 1 (1/ε)
  have k : 1 ≤ K := le_max_left ..
  let A := Punctures.cost H K
  have P := one_pos.trans_le (Punctures.cost_one k H)
  refine ⟨1/A/2,by unfold A; positivity,?_⟩
  intro c R r D m i Z Q y j W z t e a g
  have h : 0 < R := by linarith only [Q.pos,Q.room,y]
  have U : AnalyticOnNhd ℂ (critical i) (ball c R) :=
    fun a _ ↦ (critical_entire i).analyticAt a
  have V := Rescaling.carry Q g (mem_closedBall_self y) k U
    (U.fun_sub W.ana) z (fun a b ↦ sub_ne_zero.mpr (t a b)) (by
      intro a b E
      apply W.simple_root j b (i:=0)
      change Z a = 0
      exact sub_eq_self.mp E.symm)
  have B := z a (Q.inside g)
  have F := scale_dist (critical i a) (Z a) (critical i a)
  rw [div_self B] at F
  rw [F,div_le_iff₀ (norm_pos_iff.mpr B)]
  by_contra! N
  have D : ‖critical i a‖ ≤ K*‖critical i a-Z a‖ := by
    rw [← dist_eq_norm,dist_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (1/ε)) dist_nonneg)
    rw [one_div,le_inv_mul_iff₀ p]
    exact N.le
  have G := V.upper D
  rw [← dist_eq_norm,dist_comm] at G
  have X : A*(1/A/2) = 1/2 := by unfold A; field_simp
  have Y := mul_le_mul_of_nonneg_left e (show 0 ≤ A from P.le)
  rw [← mul_assoc,X] at Y
  change ‖critical i c‖ ≤ A*dist (Z c) (critical i c) at G
  linarith only [G,Y,norm_pos_iff.mpr (z _ (mem_ball_self h))]

/-- Relative closeness propagates across a fixed half disk whenever
there is no meeting. The accuracy at the center can be chosen after
the desired accuracy on the half disk. -/
public theorem keep_close (p : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {R : ℝ} {m i : ℕ} {Z : ℂ → ℂ},
      0 < R → 0 < m → Pull c R m Z →
      (∀ a ∈ ball c R, critical i a ≠ 0) →
      (∀ a ∈ ball c R, critical i a ≠ Z a) →
      dist (Z c) (critical i c) ≤ d*‖critical i c‖ →
      ∀ a ∈ closedBall c (R/2), dist (Z a / critical i a) 1 ≤ ε := by
  obtain ⟨d,q,F⟩ := keep_close_core 2 p
  refine ⟨d,q,?_⟩
  intro c R m i Z y
  have Q : Punctures.Core c R (R/2) (R/2) 2 := ⟨half_pos y,by linarith,by linarith⟩
  exact F Q (half_pos y).le

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
