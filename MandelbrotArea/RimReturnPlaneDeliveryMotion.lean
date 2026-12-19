module

public import MandelbrotArea.RimReturnPlaneDeliveryLoop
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
# Controlling every intermediate point of a return branch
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

public theorem motion (h : Lift c g w n d)
    (m : 16*dist y w < d) (q : S ⊆ ball (0:ℂ) T)
    (p : 0 < ‖u‖) (v : 16*dist y w*T ≤ d*ε)
    (r : g y ∈ physical u S) : g w ∈ physical u (cthickening ε S) := by
  have a : ball y (d/2) ⊆ ball w d := ball_subset_ball'
    (by linarith only [m,dist_nonneg (x:=y) (y:=w)])
  have b : Lift c g y n (d/2) := ⟨h.pos,half_pos h.radius,h.ana.mono a,
    fun z l ↦ h.inv z (a l)⟩
  have A := b.motion (z:=w) (by rw [dist_comm];linarith only [m])
  have R := mem_ball_zero_iff.mp (physical_sub p q r)
  rw [dist_comm w y] at A
  have I : dist (g w) (g y) ≤ ε*‖u‖ := by
    apply le_of_mul_le_mul_left _ h.radius
    linarith only [A,mul_le_mul_of_nonneg_left R.le
      (dist_nonneg (x:=y) (y:=w)),mul_le_mul_of_nonneg_right v p.le]
  obtain ⟨z,H,e⟩ := r
  change u*z = g y at e
  refine ⟨g w/u,mem_cthickening_of_dist_le _ _ _ _ H ?_,mul_div_cancel₀ _ (norm_pos_iff.mp p)⟩
  rw [Plane.shifted (norm_pos_iff.mp p),div_le_iff₀ p,e]
  exact I

public theorem small_image (h : Lift c g w n d)
    (p : 0 < R) (m : 48*R < d)
    (a : w ∈ closedBall o R) (b : g w ∈ closedBall o R)
    (f : 10^20 ≤ ‖deriv ((quad c)^[n]) (g w)‖)
    (v : y ∈ closedBall o (2*R)) : g y ∈ closedBall o (2*R) := by
  have H : dist y w ≤ 3*R := by
    linarith only [mem_closedBall.mp a,mem_closedBall.mp v,dist_triangle_right y w o]
  have N : 10^20*‖deriv g w‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right f (norm_nonneg _)).trans_eq
      (h.chain (mem_ball_self h.radius))
  have L := (physical_growth h.ana h.inj (z:=y) (by linarith only [H,m,p])).1
  rw [mem_closedBall]
  linarith only [L,dist_triangle (g y) (g w) o,mem_closedBall.mp b,p,
    mul_le_mul_of_nonneg_right H (norm_nonneg (deriv g w)),
    mul_le_mul_of_nonneg_left N p.le]

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
