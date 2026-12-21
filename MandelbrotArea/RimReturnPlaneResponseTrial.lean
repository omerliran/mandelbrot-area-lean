module

public import MandelbrotArea.RimReturnPlaneResponseTrack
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
# Testing the linearized recurrence on a whole parameter disk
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

/-- Error of a proposed solution of the linearized parameter equation. -/
@[expose] public def miss (c : ℂ) (Y : ℕ → ℂ) (n : ℕ) :=
  ‖2 * critical n c * Y n + 1 - Y (n+1)‖

@[expose] public def defect (c : ℂ) (Y : ℕ → ℂ) : ℕ → ℝ
  | 0 => ‖1 - Y 0‖
  | n+1 => defect c Y n + miss c Y n * ‖dyn c (n+1)‖⁻¹

/-- P bounds parameter steps and X is a candidate cost bound. -/
@[expose] public def trial (c : ℂ) (Y : ℕ → ℂ) (P X : ℝ) : ℕ → ℝ
  | 0 => ‖1 - Y 0‖
  | n+1 => trial c Y P X n + 6*(miss c Y n + P*‖Y n‖^2 +
      4*X*‖dyn c n‖*‖Y n‖)*‖dyn c (n+1)‖⁻¹

public lemma trial_nonneg (p : 0 ≤ P) (v : 0 ≤ X) (n : ℕ) :
    0 ≤ trial c Y₀ P X n := by
  induction n with
  | zero => rw [trial];positivity
  | succ n ih => rw [trial];unfold miss;positivity

public lemma trial_mono (p : 0 ≤ P) (v : 0 ≤ X) :
    Monotone (trial c Y₀ P X) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [trial]
  exact le_add_of_nonneg_right (by unfold miss;positivity)

public lemma residual_le (h : dist a c ≤ P) :
    ‖residual c a (fun n ↦ (a-c)*Y₀ n) n‖ ≤
      dist a c*(miss c Y₀ n+P*‖Y₀ n‖^2) := by
  have J : residual c a (fun n ↦ (a-c)*Y₀ n) n =
      (a-c)*(2*critical n c*Y₀ n+1-Y₀ (n+1)+(a-c)*Y₀ n^2) := by
    unfold residual
    ring
  rw [J,norm_mul,← dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,← dist_eq_norm a c]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg _))

/-- A computable upper bound for the translated lift, uniform in
the parameter disk and independent of any orbit at the new parameter. -/
public theorem trial_bound (p : dist a c ≤ P) (v : 0 ≤ X)
    (u : P*trial c Y₀ P X n ≤ X) :
    cost c a (fun j ↦ (a-c)*Y₀ j) n ≤ P*trial c Y₀ P X n := by
  have h := dist_nonneg.trans p
  induction n with
  | zero =>
    rw [cost,trial,← mul_one_sub,norm_mul,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right p (norm_nonneg _)
  | succ n ih =>
    have T := (mul_le_mul_of_nonneg_left (trial_mono h v (Nat.le_succ n)) h).trans u
    have K := ih T
    have W := (residual_le (Y₀:=Y₀) (n:=n) p).trans (mul_le_mul_of_nonneg_right
      p (by unfold miss;positivity))
    rw [cost,trial,norm_mul,← dist_eq_norm]
    have F := mul_le_mul (K.trans T) p dist_nonneg v
    linarith only [K,mul_le_mul_of_nonneg_right W
      (by positivity : 0 ≤ ‖dyn c (n+1)‖⁻¹),
      mul_le_mul_of_nonneg_right F
        (by positivity : 0 ≤ ‖dyn c n‖*‖Y₀ n‖*‖dyn c (n+1)‖⁻¹)]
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
