module

public import MandelbrotArea.RimReturnPlaneIntervalsSelection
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
# The linear recurrence as a path through disks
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

/-- Vertex i+1 represents the orbit time i. Vertex 0 is fixed at
the origin, so the initial discrepancy is counted in the path. -/
@[expose] public def endpoint (c : ℂ) : ℕ → ℝ
  | 0 => 0
  | i+1 => ‖dyn c i‖⁻¹

@[expose] public def gain (c : ℂ) (M : ℝ) :=
  score (partialSum c) (fun i ↦ M*endpoint c i)

@[expose] public def transform (c : ℂ) (f : ℕ → ℂ) (i : ℕ) :=
  dyn c i * (partialSum c (i+1)-f (i+1))

@[expose] public def recover (c : ℂ) (Y : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | i+1 => partialSum c (i+1)-Y i/dyn c i

public lemma endpoint_nonnegative (c : ℂ) (i : ℕ) : 0 ≤ endpoint c i := by
  cases i with
  | zero => rw [endpoint]
  | succ i => rw [endpoint];positivity

public lemma inverse (s : InfiniteReturns c) (Y : ℕ → ℂ) :
    transform c (recover c Y) = Y := by
  funext i
  rw [transform,recover,sub_sub_cancel,mul_div_cancel₀ _ (s.nonzero _)]

public lemma transform_bound (s : InfiniteReturns c)
    (H : ‖partialSum c (i+1)-Y₀ (i+1)‖ ≤ M*endpoint c (i+1)) :
    ‖transform c Y₀ i‖ ≤ M := by
  rw [transform,norm_mul]
  rw [endpoint] at H
  apply (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans
  rw [mul_left_comm,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (s.nonzero _)),mul_one]

public lemma recover_bound
    (H : ∀ i ≤ n, ‖Y₀ i‖ ≤ M) (j : ℕ) (v : j ≤ n+1) :
    ‖partialSum c j-recover c Y₀ j‖ ≤ M*endpoint c j := by
  cases j with
  | zero => simp [partialSum,recover,endpoint]
  | succ i =>
    rw [recover,endpoint,sub_sub_cancel,norm_div,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (H i (Nat.le_of_succ_le_succ v)) (by positivity)

/-- The error at the first vertex. -/
public lemma initial (c : ℂ) (F : Y₀ 0 = 0) :
    defect c (transform c Y₀) 0 = ‖Y₀ 1-Y₀ 0‖ := by
  simp [defect,transform,F,partialSum,dyn,orbit]

/-- The reciprocal derivative weight cancels exactly. -/
public lemma step (s : InfiniteReturns c) (Y : ℕ → ℂ) (i : ℕ) :
    miss c (transform c Y) i * ‖dyn c (i+1)‖⁻¹ = ‖Y (i+2)-Y (i+1)‖ := by
  have A : 2*critical i c*transform c Y i+1-transform c Y (i+1) =
      dyn c (i+1)*(Y (i+2)-Y (i+1)) := by
    unfold transform
    rw [partialSum_step (i:=i+1),← mul_assoc,← dyn_succ]
    have Q := mul_inv_cancel₀ (s.nonzero (i+1))
    linear_combination -Q
  rw [miss,A,norm_mul,mul_right_comm,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (s.nonzero _)),one_mul]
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
