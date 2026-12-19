module

public import MandelbrotArea.RimReturnPlaneExchangeFast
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
# The buffer survives every intermediate image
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
public theorem LocalScale.quiet (h₁ : LocalScale o r d R)
    (t : Fast c U o r d) (b : Disjoint (closedBall o R) U) : Quiet c U o R := by
  intro x h₀ a l z y n p q j
  let w := (quad c)^[n] z
  have h : h₀ ≤ R := by linarith only [a,l,dist_nonneg (x:=x) (y:=o)]
  have room : ball x h₀ ⊆ closedBall o R := fun v m ↦ mem_closedBall.mpr
    (by linarith only [dist_triangle v x o,mem_ball.mp m,a,l])
  have z₀ : dist z x < (1-2/10^16)*h₀ := mem_ball.mp y
  have z₁ := room (mem_ball.mpr (show dist z x < h₀ by linarith only [z₀,a]))
  have w₀ : dist w x < h₀/10000 := mem_ball.mp q
  have w₁ := room (mem_ball.mpr (show dist w x < h₀ by linarith only [w₀,a]))
  have u : ∀ i < n, (quad c)^[i] z ∉ U := by
    intro i e
    rcases Nat.eq_zero_or_pos i with rfl|m
    · exact Set.disjoint_left.mp b z₁
    exact fun v ↦ j i m e (.inl v)
  obtain ⟨g,(G : Lift c g w n d),(Y : g w = z)⟩ := (t _ (h₁.part z₁) n p
    (h₁.part w₁) u).2
  have M (v) (m : v ∈ ball x (3*h₀/4)) : dist v w ≤ 2*h₀ :=
    (dist_triangle_right v w x).trans (by linarith only [a,w₀,mem_ball.mp m])
  have D (v) (m : v ∈ ball x (3*h₀/4)) : 10^9*dist v w < d := by
    linarith only [a,h,M v m,h₁.wide]
  have S : ball x (3*h₀/4) ⊆ ball w d := fun v m ↦ mem_ball.mpr
    (by linarith only [a,h,M v m,h₁.wide])
  have Y₀ (v) (m : v ∈ ball x (3*h₀/4)) : 10^17*dist (g v) z ≤ h₀ := by
    rw [← Y]
    exact h₁.displacement t G a h w₁ (by rwa [Y]) (M v m) (.inr (by rwa [Y]))
  refine ⟨g,⟨p,strip_small a,(convex_ball _ _).isPreconnected,isOpen_ball,G.ana.mono S,
    fun v m ↦ G.inv v (S m),?_,?_⟩,Y,?_,fun v m y' k ↦ G.distortion (D v m) (D y' k)⟩
  · intro v m
    apply mem_ball.mpr
    linarith only [Y₀ v m,dist_triangle (g v) z x,z₀,a]
  · intro v m i i₀ i₁ e
    have U₁ : ∀ q < n-i, (quad c)^[q] (((quad c)^[i] ∘ g) w) ∉ U := by
      intro q k
      rw [Function.comp_apply,Y,← iterate_add_apply]
      exact u _ (by omega)
    have B := h₁.displacement t (G.suffix i₁) a h w₁ U₁ (M v m)
      (.inl (room (core_sub a e)))
    rw [Function.comp_apply,Function.comp_apply,Y] at B
    exact j i i₀ i₁ (.inr (mem_ball.mpr (by
      linarith only [B,dist_triangle_left ((quad c)^[i] z) x ((quad c)^[i] (g v)),
        show dist ((quad c)^[i] (g v)) x < (1-1/10^16)*h₀ from mem_ball.mp e,a])))
  intro v m v' m'
  linarith only [a,Y₀ v m,Y₀ v' m',dist_triangle_right (g v) (g v') z]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
