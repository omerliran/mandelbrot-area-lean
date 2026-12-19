module

public import MandelbrotArea.RimReturnPlaneDeliveryMotion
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
# A first hit before any return to the source disk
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- If all nearby orbits visit the compact target in bounded time, a
rapid self-return cannot avoid a slightly enlarged target. -/
public theorem no_loop (p : 0 < R) (m : 48*R < d) (q : S ⊆ ball (0:ℂ) T)
    (a : 0 < ‖u‖) (v : 48*R*T ≤ d*ε) (b : 0 < T)
    (h : ∀ z ∈ closedBall o (2*R), ∃ i ≤ k, (quad c)^[i] z ∈ physical u S)
    (f : Fast c (physical u S) o R d) (j : z ∈ closedBall o R)
    (l : 0 < n) (e : (quad c)^[n] z ∈ closedBall o R)
    (g : ∀ i < n, (quad c)^[i] z ∉ physical u (cthickening ε S)) : False := by
  have w : ∀ i < n, (quad c)^[i] z ∉ physical u S :=
    fun i t y ↦ g i t (image_mono (self_subset_cthickening S) y)
  obtain ⟨H,G,L,U⟩ := f z j n l e w
  rw [← U] at H j
  have A : closedBall o (2*R) ⊆ ball ((quad c)^[n] z) d :=
    closedBall_subset_ball' (by
      linarith only [mem_closedBall.mp e,m,p,dist_comm o ((quad c)^[n] z)])
  apply forbidden (g:=G) h l (mem_closedBall_self (x:=o) (show 0 ≤ 2*R by positivity))
    (fun _ y ↦ small_image L p m e j H y) (fun _ y ↦ L.inv _ (A y))
  intro y i r t Y
  have I : dist y ((quad c)^[n] z) ≤ 3*R := by
    linarith only [mem_closedBall.mp e,mem_closedBall.mp i,dist_triangle_right y ((quad c)^[n] z) o]
  have J : 16 * dist y ((quad c)^[n] z) * T ≤ d*ε := by
    linarith only [mul_le_mul_of_nonneg_right I b.le,v]
  have W := motion (L.suffix t) (by linarith only [I,m]) q a J Y
  rw [Function.comp_apply,U] at W
  exact g r t W

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
