module

public import MandelbrotArea.RimReturnPlaneLinearResponseDebit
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
# Uniform error from the first and mixed moments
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

/-- Simultaneous estimate in the phase and parameter variables. -/
public theorem debit_bound (p : dist a c ≤ P) (d : dist y a ≤ L) (v : 0 ≤ X)
    (u : L+P*trial c Y₀ P X n ≤ X) :
    debit c a y (fun j ↦ (a-c)*Y₀ j) n ≤ L+P*trial c Y₀ P X n := by
  have h := dist_nonneg.trans p
  induction n with
  | zero =>
    rw [debit,trial,show (y-c)-(a-c)*Y₀ 0 = y-a+(a-c)*(1-Y₀ 0) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,← dist_eq_norm,← dist_eq_norm]
    exact add_le_add d (mul_le_mul_of_nonneg_right p (norm_nonneg _))
  | succ n ih =>
    have T := (add_le_add (le_refl L)
      (mul_le_mul_of_nonneg_left (trial_mono h v (Nat.le_succ n)) h)).trans u
    have K := ih T
    have W := (residual_le (Y₀:=Y₀) (n:=n) p).trans (mul_le_mul_of_nonneg_right
      p (by unfold miss;positivity))
    rw [debit,trial,norm_mul,← dist_eq_norm]
    have F := mul_le_mul (K.trans T) p dist_nonneg v
    linarith only [K,mul_le_mul_of_nonneg_right W
      (by positivity : 0 ≤ ‖dyn c (n+1)‖⁻¹),
      mul_le_mul_of_nonneg_right F
        (by positivity : 0 ≤ ‖dyn c n‖*‖Y₀ n‖*‖dyn c (n+1)‖⁻¹)]

public theorem uniform_debit (s : InfiniteReturns c) (p : dist a c ≤ R)
    (d : dist y a ≤ L) (h : 24*R*before c n ≤ 1) :
    debit c a y (fun j ↦ (a-c)*deriv (critical j) c) n ≤ 2*L+6*R^2*moment c n := by
  let X := 2*L+6*R^2*moment c n
  have t := moment_nn c n
  have l := dist_nonneg.trans d
  have v : 0 ≤ X := by unfold X; positivity
  have H : L+R*trial c (fun i ↦ deriv (critical i) c) R X n ≤ X := by
    rw [exact_trial s]
    linarith only [mul_le_mul_of_nonneg_right h v,show X=2*L+6*R^2*moment c n from rfl]
  exact (debit_bound p d v H).trans H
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
