module

public import MandelbrotArea.RimReturnPlaneCouplingStep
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
# Transport through arbitrarily many steps at a signed normalization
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

namespace Coupling

/-- The normalized difference through any number of matched steps.
Only the logarithmic velocities on the reference segment enter
the step bound. We enlarge their sum to the full prefix here. -/
public theorem propagation (Ω : Source c k r R A B δ) (q : 1 ≤ A)
    (p : 0 < ν) (w : 6144*ν ≤ 1) (U : x ∈ ball c (ν*R))
    (L : (quad c)^[j] x = critical i c) (N : h+j ≤ k) :
    ‖delta c i j h - delta c i j 0‖ ≤
      8*ν*r^2*‖dyn c j‖*(∑ m ∈ Finset.range (h+j), ‖velocity c m‖) := by
  induction h with
  | zero =>
    rw [sub_self,norm_zero]
    positivity
  | succ h ih =>
    have I : h+j ≤ k := by omega
    rw [show h+1+j=h+j+1 by omega,Finset.sum_range_succ]
    linarith only [ih I,delta_step Ω q p w U L I,
      norm_sub_le_norm_sub_add_norm_sub (delta c i j (h+1))
        (delta c i j h) (delta c i j 0)]

public lemma start_delta (s : InfiniteReturns c) (i j : ℕ) :
    delta c i j 0 = deriv (critical i) c-deriv (critical j) c := by
  rw [delta,zero_add,zero_add,div_self (s.nonzero _),one_mul]

/-- The target signed sum can be recovered at the cost of a
relative error in a phase-derivative quotient. -/
public lemma finish (s : InfiniteReturns c) (U : Bound c k K)
    (P : h+j ≤ k)
    (H : ‖dyn c i/dyn c (h+i)-dyn c j/dyn c (h+j)‖ ≤
        M*‖dyn c j/dyn c (h+j)‖) :
    ‖dyn c i*partialSum c (h+i+1) - dyn c j*partialSum c (h+j+1) - delta c i j h‖ ≤
      M*‖dyn c j‖*K := by
  have E : dyn c i*partialSum c (h+i+1)-dyn c j*partialSum c (h+j+1) - delta c i j h =
      (dyn c i/dyn c (h+i)-dyn c j/dyn c (h+j))*deriv (critical (h+j)) c := by
    rw [partialSum,partialSum,← ratio_up_to (s.nonzero _),← ratio_up_to (s.nonzero _),delta]
    ring
  rw [E,norm_mul]
  have Z := mul_le_mul_of_nonneg_right H (norm_nonneg (deriv (critical (h+j)) c))
  apply Z.trans
  have A := U.sums _ P
  rw [partialSum,← ratio_up_to (s.nonzero _),norm_div] at A
  have g : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans H)
    (norm_pos_iff.mpr (div_ne_zero (s.nonzero _) (s.nonzero _)))
  rw [norm_div,show M*(‖dyn c j‖ / ‖dyn c (h+j)‖)*‖deriv (critical (h+j)) c‖ =
    M*‖dyn c j‖*(‖deriv (critical (h+j)) c‖ / ‖dyn c (h+j)‖) by ring]
  exact mul_le_mul_of_nonneg_left A (by positivity)
end Coupling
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
