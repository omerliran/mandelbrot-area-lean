module

public import MandelbrotArea.RimReturnPlaneFlightCenter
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
# Uniform bounds for the recentered inverse branches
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
@[expose] public def size (o : ℂ) (d : ℝ) := 8*(‖o‖+d) + 2*10^20/d

public lemma size_target (o : ℂ) (p : 0 < d) :
    ‖o‖ ≤ size o d ∧ 1 ≤ size o d*d := by
  have i : 0 ≤ 2*(10:ℝ)^20/d := by positivity
  unfold size
  constructor
  · linarith only [i,norm_nonneg o,p]
  rw [add_mul,div_mul_cancel₀ _ p.ne']
  linarith only [show 0 ≤ 8*(‖o‖+d)*d by positivity]

public theorem bounded (v : u ≠ 0) (p : 0 < d) (h : dist y o ≤ d/128) (s : dist x o ≤ d)
    (l : Lift c g (u*y) n (‖u‖*(2*d))) (m : g (u*y) = u*x)
    (a : ‖deriv ((quad c)^[n]) (u*x)‖ < 10^20) :
    ∃ G, Family G (size o d) ∧ Branch c u o d n G ∧ G (unit o d y) = x := by
  obtain ⟨G,H,A,T,W,Y,D⟩ := center v p h l m a
  have w : ‖unit o d y‖ ≤ 1/128 := by
    rw [unit_norm _ _ p,div_le_iff₀ p]
    linarith only [h]
  have Q := Univalent.Punctured.near ⟨H,A⟩ W w
  rw [Y,dist_zero_right] at Q
  have i : ‖G 0‖ ≤ 2*(‖o‖+d) := by
    linarith only [s,Q,p,norm_nonneg o,dist_triangle (G 0) x o,dist_comm x (G 0),
      dist_triangle (G 0) o 0,dist_zero_right (G 0),dist_zero_right o]
  have U : ‖deriv G 0‖/4 ≤ ‖G 0‖ := by
    rw [← dist_zero_left (G 0)]
    exact le_of_not_gt fun b ↦ W (koebe_quarter H A (mem_ball.mpr b))
  have f : 0 ≤ 2*(10:ℝ)^20/d := by positivity
  refine ⟨G,⟨H,A,?_,?_,?_⟩,T,Y⟩
  · unfold size
    linarith only [i,f,p,norm_nonneg o]
  · unfold size
    linarith only [U,i,f]
  have y₀ := (physical_growth H A
    (show 8*dist (unit o d y) 0 < 1 by rw [dist_zero_right];linarith only [w])).2
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show 2*(10:ℝ)^20/d ≤ size o d from le_add_of_nonneg_left (by positivity))
    (norm_nonneg (deriv G 0)))
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [D,y₀]

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
