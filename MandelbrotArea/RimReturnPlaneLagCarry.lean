module

public import MandelbrotArea.RimReturnPlaneLagEndpoint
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
# An identity estimate at the derivative scale propagates forward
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

public lemma transfer_size (p : 0 < d) (A : AnalyticOnNhd ℂ f (ball x (d/16)))
    (J : InjOn f (ball x (d/16))) (W : dist w x ≤ d/1024)
    (Z : dist z w ≤ d/1024) :
    dist (f z) (f w) ≤ 4*dist z w*‖deriv f x‖ := by
  have U : ball w (d/32) ⊆ ball x (d/16) := by
    intro y h
    rw [mem_ball]
    linarith only [mem_ball.mp h,W,p,dist_triangle y w x]
  have B := (physical_growth A J (show 8*dist w x < d/16 by linarith only [W,p])).2
  have D := (physical_growth (A.mono U) (J.mono U)
    (show 8*dist z w < d/32 by linarith only [Z,p])).1
  linarith only [D,mul_le_mul_of_nonneg_left B (dist_nonneg (x:=z) (y:=w))]

public lemma transmit (H : Base c k L) (s : InfiniteReturns c) (l : m ≤ n) (b : n ≤ k)
    (v : η ≤ ‖dyn c n‖) (u : ‖dyn c n‖ ≤ 16*T) (a : 0 < δ) (e : δ ≤ 1/1024)
    (r₀ : R ≤ η/8192)
    (h : ∀ z ∈ closedBall (critical m c) (‖dyn c m‖*L^2/1024),
      dist ((quad c)^[q] z) z ≤ δ*(‖dyn c m‖*L^2)) :
    Disk c (critical n c) q L R (64*T*δ) := by
  let f := (quad c)^[n-m]
  let d := ‖dyn c m‖*L^2
  have P := H.pos
  have D := norm_pos_iff.mpr (s.nonzero m)
  have p : 0 < d := by unfold d; positivity
  obtain ⟨J,F,U⟩ := step_branch H l b
  have A : AnalyticOnNhd ℂ f (ball (critical m c) (d/16)) :=
    (iterate_entire _ _).mono (subset_univ _)
  have B : ball (critical m c) (d/1024) ⊆ ball (critical m c) (d/16) :=
    ball_subset_ball (by linarith only [p])
  have G := koebe_quarter' (A.mono B) (J.mono B)
  change f (critical m c) = critical n c at F
  rw [F] at G
  have Y : d*‖deriv f (critical m c)‖ = ‖dyn c n‖*L^2 := by
    change ‖deriv f (critical m c)‖ * ‖dyn c m‖ = _ at U
    unfold d
    rw [← U]; ring
  intro y t
  obtain ⟨w,z,rfl⟩ := G (show y ∈ ball _ _ from mem_ball.mpr (by
    linarith only [Y,mem_closedBall.mp t,mul_le_mul_of_nonneg_right r₀ (sq_nonneg L),
      mul_le_mul_of_nonneg_right v (sq_nonneg L),
      mul_pos (norm_pos_iff.mpr (s.nonzero n)) (sq_pos_of_pos P)]))
  have M := h _ (ball_subset_closedBall z)
  have N := transfer_size p A J (mem_ball.mp z).le
    (M.trans (by change δ*d ≤ d/1024; linarith only [mul_le_mul_of_nonneg_right e p.le]))
  have E : (quad c)^[q] (f w) = f ((quad c)^[q] w) := by
    unfold f; rw [← iterate_add_apply,← iterate_add_apply,Nat.add_comm]
  rw [E]
  refine N.trans ?_
  calc
    _ ≤ 4*(δ*d)*‖deriv f (critical m c)‖ := by gcongr
    _ = 4*δ*(‖dyn c n‖*L^2) := by rw [← Y]; ring
    _ ≤ 4*δ*(16*T*L^2) := by gcongr
    _ = _ := by ring

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
