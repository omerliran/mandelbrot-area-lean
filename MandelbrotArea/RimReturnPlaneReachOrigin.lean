module

public import MandelbrotArea.RimReturnPlaneReachCritical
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
# A punctured disk about zero reaches any earlier strong puncture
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
namespace Reach

public theorem from_zero (s : InfiniteReturns c) (b : 1 ≤ B) (p : 0 < η)
    (g : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      ∃ i < κ₀ v, η ≤ ‖dyn c (i+1)‖ ∧ dist (Moment.point c (κ₀ v) i) x ≤ ε) :
    links l c κ₀ 0 x := by
  intro r y
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  have A₀ := one_pos.trans_le a
  let T := ‖x‖+1
  have t : 1 ≤ T := le_add_of_nonneg_left (norm_nonneg _)
  have T₀ := one_pos.trans_le t
  obtain ⟨ν,q,w₀,J⟩ := narrow (half_pos y) t
  obtain ⟨d,u,D⟩ := quad_small a q
  refine ⟨d,u,fun z e i ↦ ?_⟩
  rw [dist_zero_right] at e i
  let μ := min (1/16) (A*(‖z‖/2)^2)
  have h : 0 < μ := by unfold μ; positivity
  have U : 16*μ ≤ 1 := by linarith only [show μ ≤ 1/16 from min_le_left _ _]
  let K := μ*η/(16*T*A)
  have K₀ : 0 < K := by unfold K; positivity
  apply shifted_reach s (half_pos K₀) (half_pos e)
  filter_upwards [g _ (lt_min one_pos (lt_min (half_pos y) (half_pos K₀)))] with n v w m
  obtain ⟨P,j,G,H,V⟩ := v
  obtain ⟨I,L,N⟩ := (le_min_iff.mp V).imp_right le_min_iff.mp
  have Z := mem_closedBall.mp m
  rw [dist_eq_norm] at Z
  have f := abs_le.mp ((abs_norm_sub_norm_le w z).trans Z)
  have B₀ : ‖w‖ ≤ 2*d := by linarith only [f.2,i,e]
  have D₀ : μ ≤ A*‖w‖^2 := by
    refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ 2) A₀.le)
    linarith only [f.1]
  obtain ⟨a₁,b₁⟩ := central t a q w₀ (F s P (norm_nonneg _)) G.le H (nearby I)
    (D _ B₀) h U D₀
  let Y := (quad c)^[j+1] (critical (κ₀ n) c*w)/critical (κ₀ n) c
  change K < dist Y _ at a₁
  refine ⟨j+1,G,?_,?_⟩
  · linarith only [a₁,N,dist_triangle_right Y (Moment.point c (κ₀ n) j) x]
  linarith only [b₁,J,L,dist_triangle Y (Moment.point c (κ₀ n) j) x]

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
