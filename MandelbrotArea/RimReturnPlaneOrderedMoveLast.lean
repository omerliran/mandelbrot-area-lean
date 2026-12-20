module

public import MandelbrotArea.RimReturnPlaneOrderedLastRoot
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
# Pulling the last visit through an expanding passage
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
public lemma same_prior (a : 0 < r) (b : 1024*r ≤ R) (e : r*‖x‖ ≤ R^2)
    (l : Lift c g y n (250*R)) (j : y ∈ closedBall x (r/2))
    (m : w ∈ ball x (1024*(2*r))) (i₀ : i < n)
    (u : (quad c)^[i] (g w) ∈ ball x (1024*(2*r))) :
    (quad c)^[i] (g y) ∈ ball y (1024*R) := by
  have p : 0 < R := by linarith only [a,b]
  have q : dist w y < 2049*r :=
    by linarith only [a,mem_ball.mp m,mem_closedBall.mp j,dist_triangle_right w y x]
  have v := (l.suffix i₀).motion (z:=w) (by linarith only [a,b,q])
  simp only [comp_apply] at v
  let z := (quad c)^[i] (g y)
  let Z := (quad c)^[i] (g w)
  have K : dist Z z < 512*R := by
    have d : ‖z‖ ≤ dist Z z + 2048*r + ‖x‖ := by
      have h := dist_triangle z x 0
      rw [dist_zero_right,dist_zero_right] at h
      linarith only [h,dist_triangle_left z x Z,mem_ball.mp u,dist_comm z Z,dist_comm x Z]
    have r₁ := mul_le_mul_of_nonneg_right (le_trans q.le (le_refl _)) (norm_nonneg z)
    have r₂ := mul_le_mul_of_nonneg_left d a.le
    have r₃ := mul_le_mul_of_nonneg_right b (dist_nonneg (x:=Z) (y:=z))
    have r₄ := mul_le_mul_of_nonneg_right b a.le
    have r₅ := mul_le_mul_of_nonneg_right b p.le
    apply lt_of_mul_lt_mul_left _ p.le
    change 250*R*dist Z z ≤ 8*dist w y*‖z‖ at v
    linarith only [v,r₁,r₂,r₃,r₄,r₅,e,sq_pos_of_pos p]
  apply mem_ball.mpr
  change dist z y < _
  linarith only [a,b,K,dist_triangle z Z y,dist_triangle_right Z y x,
    dist_comm z Z,mem_ball.mp u,mem_closedBall.mp j]

public lemma move_last (a : 0 < r) (b : 1024*r ≤ R)
    (l : Lift c g y n (250*R)) (j : y ∈ closedBall x (r/2))
    (v : g y ∈ closedBall x (r/2)) (m : w ∈ ball x (1024*(2*r)))
    (d : 10000 ≤ ‖deriv ((quad c)^[n]) (g y)‖) :
    g w ∈ closedBall x r ∧ (quad c)^[n] (g w) = w := by
  have q : dist w y < 2049*r :=
    by linarith only [a,mem_ball.mp m,mem_closedBall.mp j,dist_triangle_right w y x]
  have p : 8 * dist w y < 250*R := by linarith only [a,b,q]
  have h := l.chain (mem_ball_self (by linarith only [a,b]))
  have g₀ := mul_le_mul_of_nonneg_right d (norm_nonneg (deriv g y))
  have k : 10000*‖deriv g y‖ ≤ 1 := by linarith only [h,g₀]
  have s := mul_le_mul_of_nonneg_right k (dist_nonneg (x:=w) (y:=y))
  have u := (physical_growth l.ana l.inj p).1
  exact ⟨mem_closedBall.mpr (by linarith only [s,u,q,a,mem_closedBall.mp v,dist_triangle (g w) (g y) x]),
    l.inv _ (mem_ball.mpr (by linarith only [q,b,a]))⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
