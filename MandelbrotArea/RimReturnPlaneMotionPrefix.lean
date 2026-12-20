module

public import MandelbrotArea.RimReturnPlaneMotionSample
public import MandelbrotArea.RimReturnPlaneMotionStretch
public import MandelbrotArea.RescaleSplitDerivative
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
# Derivative along a confined orbit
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

public lemma sample_dynamic (e : critical i a ≠ 0) (j n : ℕ) :
    dyn a (i+(n+1)*(j-i)) =
      deriv (relativeMap a i j) (sample i j n a) * dyn a (i+n*(j-i)) := by
  rw [relative_slope e,sample,mul_div_cancel₀ _ e,Nat.succ_mul,← Nat.add_assoc,dyn_tail]

/-- No critical hit during the sampled orbit and a controlled
derivative in the units of its initial visit. -/
public theorem sample_price (e : critical i a ≠ 0) (e₀ : dyn a i ≠ 0)
    (p : 0 < r) (m : 0 < M) (h : Stretch (relativeMap a i j) 1 (2*r) L M)
    (g : ∀ t ≤ n, dist (sample i j t a) 1 ≤ r) :
    dyn a (i+n*(j-i)) ≠ 0 ∧
      2*‖critical i a‖*‖dyn a (i+n*(j-i))‖ ≤ ‖dyn a (i+1)‖ * M^n := by
  induction n with
  | zero => simpa only [zero_mul,Nat.add_zero,pow_zero,mul_one,critical_step] using
      And.intro e₀ (le_refl (2*‖critical i a‖*‖dyn a i‖))
  | succ n ih =>
    obtain ⟨u,v⟩ := ih fun t w ↦ g t (w.trans (Nat.le_succ _))
    have S := h.slope (sample i j n a)
      (mem_ball.mpr (by linarith only [g n (Nat.le_succ n),p]))
    have P := norm_pos_iff.mp ((zero_lt_one.trans h.factor).trans_le S.1)
    rw [sample_dynamic e,norm_mul,pow_succ]
    refine ⟨mul_ne_zero P u,?_⟩
    rw [mul_comm ‖deriv _ _‖,← mul_assoc,← mul_assoc]
    exact mul_le_mul v S.2 (norm_nonneg _) (by positivity)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
