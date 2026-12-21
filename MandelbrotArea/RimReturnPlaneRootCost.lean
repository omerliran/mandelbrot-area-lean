module

public import MandelbrotArea.RimReturnPlaneRootChoice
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
# Uniform landing derivative at both signs of a chart root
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- Uniform landing cost at both signs, without a choice of sign. -/
public theorem root_cost (s : InfiniteReturns c) (t : 1 ≤ K)
    (w : Marker c k n G p v K) (y : x^2 = G 0) :
    ‖mulAt c (critical k c*x) (n+1)‖ ≤ 2*K^3 := by
  let u := critical k c
  have f : quad c (u*x) = c+u^2*G 0 := by rw [quad,mul_pow,y,add_comm]
  have D : mulAt c (u*x) (n+1) = mulAt c (c+u^2*G 0) n * (2*(u*x)) := by
    have h := ((state c (quad c (u*x)) n).2.comp (u*x) (quad_deriv c (u*x))).deriv
    change deriv (((quad c)^[n]) ∘ quad c) (u*x) = mulAt c (quad c (u*x)) n * _ at h
    rw [← iterate_succ,(state c (u*x) (n+1)).2.deriv,f] at h
    exact h
  have P := congrArg norm (w.velocity (show ‖(0:ℂ)‖ < 1 by simp))
  rw [norm_mul,norm_mul,norm_mul,norm_pow] at P
  change ‖mulAt c (c+u^2*G 0) n‖ * (‖u‖^2*‖deriv G 0‖) = ‖u‖*‖v‖ at P
  have R := one_pos.trans_le t
  have z : 0 < ‖u‖ := norm_pos_iff.mpr (s.no_center k)
  have Q : ‖mulAt c (c+u^2*G 0) n‖ * ‖u‖ ≤ K^2 := by
    apply le_of_mul_le_mul_right _ z
    have X := mul_le_mul_of_nonneg_left w.family.lower
      (show 0 ≤ ‖mulAt c (c+u^2*G 0) n‖*‖u‖^2 by positivity)
    linarith only [X,congrArg (· * K) P,mul_le_mul_of_nonneg_left w.size
      (show 0 ≤ ‖u‖*K by positivity)]
  change ‖mulAt c (u*x) (n+1)‖ ≤ _
  rw [D,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul Q (root_size t w y) (norm_nonneg _) (sq_nonneg _)]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
