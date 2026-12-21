module

public import MandelbrotArea.RimReturnPlaneRiccatiShift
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
# Uniform bounds for changes of the initial input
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

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

namespace Riccati
open scoped ComplexConjugate
variable {b' g' u' v' y' p' s' q' z' : ℂ} {μ₀ : ℝ}
variable {d' a' v₁ : ℂ}
variable {X₅ Z₅ G₅ : ℕ → ℂ}

/-- Bounds on the unshifted problem. -/
public structure Stable (X G : ℕ → ℂ) (K θ : ℝ) (n : ℕ) : Prop where
  size : ∀ i ≤ n, ‖X i‖ ≤ K
  phase : ∀ i ≤ n, ‖drift G i‖ ≤ K
  length : volumeCost X G n ≤ K
  square : velocityCost X G n ≤ θ
  quadratic : ∀ i ≤ n, ‖force X G i‖ ≤ θ

public lemma volume_eq (X G : ℕ → ℂ) (n : ℕ) :
    volumeCost X G n = variation X n+energy G n := by
  rw [volumeCost,Finset.sum_add_distrib];rfl

public lemma cross_le (h : Stable X₅ G₅ K θ n) (I : i ≤ n) :
    ‖cross X₅ G₅ i‖ ≤ 2*K^2 := by
  have p := (norm_nonneg _).trans (h.phase i I)
  have m : variation X₅ i ≤ K := by
    have y := h.length
    rw [volume_eq] at y
    have d : 0 ≤ energy G₅ n := by unfold energy;positivity
    apply le_trans _ ((le_add_of_nonneg_right d).trans y)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono I)
      fun _ _ _ ↦ norm_nonneg _
  rw [parts]
  refine ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le ..))).trans ?_
  rw [norm_mul]
  have t := mul_le_mul (h.phase i I) (h.size i I) (norm_nonneg _) p
  apply le_trans (b:=K*K+K*variation X₅ i) (add_le_add t ?_)
  · linarith only [mul_le_mul_of_nonneg_left m p]
  rw [variation,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j a
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h.phase _ ((Nat.succ_le_of_lt
    (Finset.mem_range.mp a)).trans I)) (norm_nonneg _)

public theorem force_le (h : Stable X₅ G₅ K θ n)
    (p : ‖z‖ ≤ θ) (l : θ ≤ 1) (I : i ≤ n) :
    ‖force (translate X₅ z) G₅ i‖ ≤ (1+4*K^2+K)*θ := by
  have r := (norm_nonneg _).trans p
  rw [translate_force]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  rw [norm_mul (2*z),norm_mul (2:ℂ),Complex.norm_two,norm_mul (z^2),norm_pow]
  have H := mul_le_mul p (cross_le h I) (norm_nonneg _) r
  have J := mul_le_mul (show ‖z‖^2 ≤ θ by
    linarith only [p,mul_le_mul_of_nonneg_left (p.trans l) (norm_nonneg z)])
      (h.phase i I) (norm_nonneg _) r
  linarith only [H,J,h.quadratic i I]
end Riccati
end Signed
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
