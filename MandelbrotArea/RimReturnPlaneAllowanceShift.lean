module

public import MandelbrotArea.RimReturnPlaneAllowanceSetup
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Displacements selected by the scaled partial sums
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

/-- Use a path through disks around the scaled complex sums to
construct trial displacements of the entire orbit. -/
@[expose] public def shift (c a : ℂ) (f : ℕ → ℂ) (i : ℕ) :=
  dyn c i * ((a-c)*partialSum c (i+1)-f (i+1))

public lemma shift_bound
    (h : ∀ i, ‖(a-c)*partialSum c i-Y₀ i‖ ≤ 2*lag T₀ i) (i : ℕ) :
    ‖shift c a Y₀ i‖ ≤ 2*T₀ i*‖dyn c i‖ := by
  rw [shift,norm_mul,mul_comm (‖dyn c i‖)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [lag] using h (i+1)

public lemma initial_size (a c : ℂ) (q : Y₀ 0 = 0) :
    Response.cost c a (shift c a Y₀) 0 = ‖Y₀ 1-Y₀ 0‖ := by
  simp [Response.cost,shift,q,partialSum,dyn,orbit]

public lemma error_identity (s : InfiniteReturns c) (a : ℂ) (f : ℕ → ℂ) (i : ℕ) :
    residual c a (shift c a f) i =
      dyn c (i+1)*(f (i+2)-f (i+1)) + shift c a f i ^ 2 := by
  unfold residual shift
  rw [partialSum_step (i:=i+1),← mul_assoc,← dyn_succ]
  have Q := mul_inv_cancel₀ (s.nonzero (i+1))
  linear_combination -(a-c)*Q

public lemma shift_ratio (s : InfiniteReturns c)
    (h : ‖Z i‖ ≤ 2*T₀ i*‖dyn c i‖) :
    ‖dyn c i‖*‖Z i‖*‖dyn c (i+1)‖⁻¹ ≤ ratio c T₀ i := by
  have p := norm_pos_iff.mpr (s.no_center i)
  have y := norm_pos_iff.mpr (s.nonzero i)
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two,ratio]
  field_simp
  linarith only [h]

public lemma squared (s : InfiniteReturns c)
    (h : ‖Z i‖ ≤ 2*T₀ i*‖dyn c i‖) (q : 0 ≤ T₀ i) :
    ‖Z i‖^2*‖dyn c (i+1)‖⁻¹ ≤ 2*T₀ i*ratio c T₀ i := by
  have W := mul_le_mul_of_nonneg_right h
    (show 0 ≤ ‖Z i‖*‖dyn c (i+1)‖⁻¹ by positivity)
  linarith only [W,mul_le_mul_of_nonneg_left (shift_ratio s h) q]
end Allowance
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
