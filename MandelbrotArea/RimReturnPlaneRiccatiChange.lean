module

public import MandelbrotArea.RimReturnPlaneRiccatiWeight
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
# Two Lipschitz estimates for the phase correction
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

public lemma denom_sub (ρ : ℝ) (x y : ℂ) :
    ‖(denom ρ y:ℂ)-(denom ρ x:ℂ)‖ ≤ (‖x‖+‖y‖)*‖y-x‖ := by
  rw [← Complex.ofReal_sub,Complex.norm_real,denom,denom,add_sub_add_left_eq_sub,
    show ‖y‖^2-‖x‖^2 = (‖x‖+‖y‖)*(‖y‖-‖x‖) by ring,
    norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

public lemma weight_change (p : 0 < ρ) (D : ‖b‖ ≤ K) (Y : ‖z‖ ≤ K*ρ^2) (x y : ℂ) :
    ‖weight ρ b z x-weight ρ b z y‖*denom ρ x ≤
      (4*K*ρ^2+K*ρ*‖x‖)*‖y-x‖ := by
  have H : (weight ρ b z x-weight ρ b z y)*(denom ρ x:ℂ) =
      num ρ b z (x-y)+weight ρ b z y*((denom ρ y:ℂ)-(denom ρ x:ℂ)) := by
    rw [sub_mul,mul_sub,show weight ρ b z x*(denom ρ x:ℂ) = num ρ b z x from
      div_mul_cancel₀ _ (denom_ne p _),
      show weight ρ b z y*(denom ρ y:ℂ) = num ρ b z y from div_mul_cancel₀ _ (denom_ne p _)]
    unfold num
    rw [map_sub]
    ring
  have W := norm_add_le (num ρ b z (x-y))
    (weight ρ b z y*((denom ρ y:ℂ)-(denom ρ x:ℂ)))
  rw [← H,norm_mul,Complex.norm_real,Real.norm_of_nonneg (denom_pos p x).le,
    norm_mul] at W
  have U := (num_bound p D Y (x-y))
  rw [norm_sub_rev] at U
  obtain ⟨R,S⟩ := weight_bounds p D Y y
  linarith only [W,U,mul_le_mul_of_nonneg_left (denom_sub ρ x y)
      (norm_nonneg (weight ρ b z y)),
    mul_le_mul_of_nonneg_right R (show 0 ≤ ‖x‖*‖y-x‖ by positivity),
    mul_le_mul_of_nonneg_right S (norm_nonneg (y-x))]

public lemma lipschitz (p : 0 < ρ) (D : ‖b‖ ≤ K) (Y : ‖z‖ ≤ K*ρ^2) (x y : ℂ) :
    ‖weight ρ b z x-weight ρ b z y‖ ≤ 5*K*‖y-x‖ ∧
    ‖weight ρ b z x-weight ρ b z y‖*‖x‖ ≤ 5*K*ρ*‖y-x‖ := by
  have k := (norm_nonneg _).trans D
  have W := weight_change p D Y x y
  have U : 0 ≤ K*‖y-x‖ := by positivity
  have G : 0 ≤ K*ρ*‖y-x‖ := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ (denom_pos p x)
    unfold denom at W ⊢
    linarith only [W,mul_nonneg U (sq_nonneg (ρ-‖x‖)),mul_nonneg U (sq_nonneg ρ),
      mul_nonneg U (sq_nonneg ‖x‖)]
  · apply le_of_mul_le_mul_right _ (denom_pos p x)
    unfold denom at W ⊢
    linarith only [mul_le_mul_of_nonneg_right W (norm_nonneg x),
      mul_nonneg G (sq_nonneg (ρ-‖x‖)),mul_nonneg G (sq_nonneg ρ),
      mul_nonneg G (sq_nonneg ‖x‖)]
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
