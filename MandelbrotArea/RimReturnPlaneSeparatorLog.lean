module

public import MandelbrotArea.RimReturnPlaneSeparatorActive
public import MandelbrotArea.RescalePassageLift
public import MandelbrotArea.SurgeryHarnack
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
# A uniform branch of the logarithm through a contact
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}


open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}

/-- A logarithm normalized to zero at a meeting has a bound on
the inner disk depending only on the upper modulus and margin. -/
public theorem bounded_log (H : ℝ) (u : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c a : ℂ} {R r D : ℝ} {f : ℂ → ℂ},
      Punctures.Core c R r D H → AnalyticOnNhd ℂ f (ball c R) →
      (∀ z ∈ ball c R, f z ≠ 0) → (∀ z ∈ ball c R, ‖f z‖ < A) →
      a ∈ closedBall c r → f a = 1 →
      ∃ F, F a = 0 ∧ ContinuousOn F (closedBall c r) ∧
        ∀ z ∈ closedBall c r, exp (F z) = f z ∧ ‖F z‖ ≤ M := by
  let b := (A:ℂ)⁻¹
  have j : (A:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  have p : b ≠ 0 := inv_ne_zero j
  obtain ⟨T,t,G⟩ := Span.Passage.log_bound H ‖Complex.log b‖
  refine ⟨T+‖Complex.log b‖,by linarith only [t,norm_nonneg (Complex.log b)],?_⟩
  intro c a R r D f h d n v w e
  have N : Punctures.Omits (fun z ↦ f z/(A:ℂ)) c R := by
    refine ⟨fun z l ↦ (d z l).div analyticAt_const j,
      fun z l ↦ div_ne_zero (n z l) j,?_⟩
    intro z m g
    have E := (div_eq_one_iff_eq j).mp g
    have V := v z m
    rw [E,Complex.norm_real,Real.norm_of_nonneg u.le] at V
    exact (lt_irrefl _ V)
  obtain ⟨Y,g,q,k⟩ := Span.Passage.normalize N (h.inside w)
    (show exp (Complex.log b) = f a/(A:ℂ) by rw [Complex.exp_log p,e,one_div])
  have X := G h g (fun z i ↦ (k z i).trans_ne (N.ne z i)) w (le_of_eq (congrArg norm q))
  refine ⟨fun z ↦ Y z-Complex.log b,by simp only [q,sub_self],
    (g.continuousOn.mono (fun _ i ↦ h.inside i)).sub continuousOn_const,?_⟩
  intro z i
  refine ⟨?_,(norm_sub_le _ _).trans (add_le_add_left (X z i) _)⟩
  rw [Complex.exp_sub,k z (h.inside i),Complex.exp_log p]
  unfold b
  rw [div_inv_eq_mul,div_mul_cancel₀ _ j]

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
