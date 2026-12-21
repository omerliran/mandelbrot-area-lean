module

public import MandelbrotArea.RimReturnPlaneConcentrationTest
public import MandelbrotArea.RimReturnPlaneResponseTrial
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
# The exact cost of the linearized critical orbit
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

namespace Tangent
open Coupling Concentration

/-- The real first moment before the terminal time. The velocity
at n is omitted here even though it occurs in speeds. -/
@[expose] public def before (c : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ‖velocity c i‖

public lemma before_le (c : ℂ) (n : ℕ) : before c n ≤ speeds c n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
    (fun _ _ _ ↦ norm_nonneg _)

public lemma moment_nn (c : ℂ) (n : ℕ) : 0 ≤ moment c n := by unfold moment;positivity

public lemma step (s : InfiniteReturns c) (i : ℕ) (R X : ℝ) :
    6*(R*‖deriv (critical i) c‖^2+4*X*‖dyn c i‖*‖deriv (critical i) c‖)*
      ‖dyn c (i+1)‖⁻¹ =
    3*R*(‖partialSum c (i+1)‖*‖velocity c i‖)+12*X*‖velocity c i‖ := by
  have L := norm_pos_iff.mpr (s.no_center i)
  have D := norm_pos_iff.mpr (s.nonzero i)
  rw [partialSum,← ratio_up_to (s.nonzero _),velocity,dyn_succ,
    norm_mul,norm_mul,Complex.norm_two,norm_div,norm_div]
  field_simp
  ring

public theorem exact_trial (s : InfiniteReturns c) (n : ℕ) (R X : ℝ) :
    trial c (fun i ↦ deriv (critical i) c) R X n =
      3*R*moment c n + 12*X*before c n := by
  induction n with
  | zero =>
    have E : deriv (critical 0) c = 1 := (hasDerivAt_id' c).deriv
    simp [trial,E,moment,before]
  | succ n ih =>
    have E : miss c (fun i ↦ deriv (critical i) c) n = 0 := by
      simp [miss,(Turning.recurrence c n).2]
    rw [trial,E,zero_add,step s,ih,moment,moment,before,before,
      Finset.sum_range_succ,Finset.sum_range_succ (f:=fun i ↦ ‖velocity c i‖)]
    ring

public lemma cost_le (s : InfiniteReturns c) (D : dist a c ≤ R)
    (h : 24*R*before c n ≤ 1) :
    Response.cost c a (fun i ↦ (a-c)*deriv (critical i) c) n ≤ 6*R^2*moment c n := by
  let X := 6*R^2*moment c n
  have t := moment_nn c n
  have p : 0 ≤ X := by unfold X; positivity
  have H : R*trial c (fun i ↦ deriv (critical i) c) R X n ≤ X := by
    rw [exact_trial s]
    linarith only [mul_le_mul_of_nonneg_right h p,show X=6*R^2*moment c n from rfl]
  exact (trial_bound D p H).trans H
end Tangent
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
