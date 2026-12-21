module

public import MandelbrotArea.RimReturnPlaneClearAbsent
public import MandelbrotArea.SurgeryRootFloorLogarithm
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

/-!
# Excluding centers for all fixed multiples with logarithmic savings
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

/-- The full logarithmic saving is allowed. S may be taken to be
the maximum of the absolute values of the complex partial sums. -/
public theorem centers (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (L : ℝ) (N : ℕ) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k h n : ℕ} {X : ℝ},
      Shielded c k B → ‖critical k c‖ < d →
      Absent c k h A η → n ≤ N*(h+1) →
      (∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ X) → X ≤ weights c n →
        L*(1+Real.log (weights c n/X))*‖critical k c‖^2 <
          weights c n*proximity c n := by
  obtain ⟨K,t,F⟩ := RootFloor.logarithmic_compare
  obtain ⟨A,η,d,u,p,q,H⟩ := missing s f b (show 1 ≤ max 1 (K*L) from le_max_left ..) N
  refine ⟨A,η,d,u,p,q,?_⟩
  intro k h n X U Y Z m V Q
  obtain ⟨x,E,R⟩ := F s.exceptional_mem.2 V Q
  have X₀ : 1 ≤ X := by simpa [partialSum,dyn,orbit] using V 0 (Nat.zero_le _)
  have J := Real.log_nonneg ((one_le_div (one_pos.trans_le X₀)).mpr Q)
  have W := (mul_le_mul_of_nonneg_right (le_max_right ..)
    (sq_nonneg _)).trans_lt (H U Y Z m x E)
  apply lt_of_mul_lt_mul_left _ (zero_le_one.trans t)
  linarith only [R,mul_lt_mul_of_pos_left W
    (show 0 < 1+Real.log (weights c n/X) by positivity)]

/-- In particular the nearest parameter center is far away in
units of the return scale squared over the absolute mass. -/
public theorem far (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (L : ℝ) (N : ℕ) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k h n : ℕ},
      Shielded c k B → ‖critical k c‖ < d →
      Absent c k h A η → n ≤ N*(h+1) →
        L*‖critical k c‖^2 < weights c n*proximity c n := by
  obtain ⟨A,η,d,u,p,q,H⟩ := centers s f b L N
  refine ⟨A,η,d,u,p,q,?_⟩
  intro k h n U Y Z m
  simpa only [div_self (weights_pos c n).ne',Real.log_one,add_zero,mul_one] using
    H U Y Z m (fun _ l ↦ partialSum_le (Nat.succ_le_succ l)) le_rfl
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
