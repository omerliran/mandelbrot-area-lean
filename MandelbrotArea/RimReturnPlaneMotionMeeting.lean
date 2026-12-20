module

public import MandelbrotArea.RescaleSplitDerivative
public import MandelbrotArea.PullRegular
public import MandelbrotArea.RimReturnPlaneMotionStable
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
# Exact period and normalized crossing derivative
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}

/-- A regular prefix followed by a moving preimage has exact return
time. The length of the prefix need not lie in a disk free of centers. -/
public lemma first_at_meeting (v : a ∈ ball c R) (y : Pull c R m Y)
    (u : dyn a n ≠ 0) (h : critical n a = Y a) : FirstHit a (n+m) := by
  refine ⟨by rw [← critical_split,h]; exact y.ends a v,?_⟩
  intro i t
  by_cases l : i < n
  · rw [critical_eq]
    exact point_nonzero (show mulAt a a n ≠ 0 from u) i l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
    rw [← critical_split,h]
    exact y.simple_root (by omega : k < m) v

/-- Factoring out the moving scale at a meeting cancels its
derivative completely. -/
public lemma meeting_derivative (e : critical i a ≠ 0)
    (v : a ∈ ball c R) (y : Pull c R m Y) (h : critical n a = Y a) :
    deriv (critical n) a - deriv Y a =
      critical i a * deriv (fun b ↦ critical n b / critical i b - Y b / critical i b) a := by
  have D := (critical_entire i a).hasDerivAt
  rw [(((critical_entire n a).hasDerivAt.fun_div D e).fun_sub
    ((y.ana a v).differentiableAt.hasDerivAt.fun_div D e)).deriv,h]
  field_simp
  ring

public theorem meeting_score (e : critical i a ≠ 0) (u : dyn a n ≠ 0)
    (v : a ∈ ball c R) (y : Pull c R m Y) (h : critical n a = Y a) :
    ‖centerDerivative a (n+m)‖ =
      (2*‖critical i a‖*‖dyn a n‖) * ‖mulAt a (Y a) m‖^2 *
        ‖deriv (fun b ↦ critical n b / critical i b - Y b / critical i b) a‖ := by
  have P : 0 < R - dist a c := sub_pos.mpr (mem_ball.mp v)
  have S : ball a (R - dist a c) ⊆ ball c R :=
    ball_subset_ball' (by linarith only [dist_comm a c])
  have Q : Pull a (R - dist a c) m Y := ⟨y.ana.mono S, fun b o ↦ y.ends b (S o)⟩
  rw [split_jacobian P Q h.symm (first_at_meeting v y u h),meeting_derivative e v y h,
    norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_two]
  ring

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
