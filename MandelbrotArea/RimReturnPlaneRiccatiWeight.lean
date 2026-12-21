module

public import MandelbrotArea.RimReturnPlaneSignedResponseSecond
public import MandelbrotArea.SurgeryFlightResponseBend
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
# A regularized primitive for a quadratic recurrence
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

/-- A bounded primitive of the mixed first-order increment, up
to steps controlled by variation of the input. -/
@[expose] public def denom (ρ : ℝ) (x : ℂ) := ρ^2+‖x‖^2

@[expose] public def num (ρ : ℝ) (b q x : ℂ) := q*conj x+(ρ:ℂ)^2*b*x

@[expose] public def weight (ρ : ℝ) (b q x : ℂ) :=
  num ρ b q x / (denom ρ x:ℂ)

public lemma denom_pos (p : 0 < ρ) (x : ℂ) : 0 < denom ρ x := by
  unfold denom;positivity

public lemma denom_ne (p : 0 < ρ) (x : ℂ) : (denom ρ x:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (denom_pos p x).ne'

public lemma freeze (p : 0 < ρ) (b q x g : ℂ) :
    weight ρ (b+g) (q+g*x^2) x = weight ρ b q x + g*x := by
  have H := denom_ne p x
  unfold weight num
  field_simp
  simp only [denom,Complex.ofReal_add,Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  ring

public lemma num_bound (p : 0 < ρ) (D : ‖b‖ ≤ K) (Y : ‖z‖ ≤ K*ρ^2) (x : ℂ) :
    ‖num ρ b z x‖ ≤ 2*K*ρ^2*‖x‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_conj,norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg p.le]
  linarith only [mul_le_mul_of_nonneg_right Y (norm_nonneg x),
    mul_le_mul_of_nonneg_right D (show 0 ≤ ρ^2*‖x‖ by positivity)]

public lemma weight_bounds (p : 0 < ρ) (D : ‖b‖ ≤ K) (Y : ‖z‖ ≤ K*ρ^2) (x : ℂ) :
    ‖weight ρ b z x‖ ≤ K*ρ ∧ ‖weight ρ b z x‖*‖x‖ ≤ 2*K*ρ^2 := by
  have k := (norm_nonneg _).trans D
  have W := num_bound p D Y x
  have A := denom_pos p x
  rw [weight,norm_div,Complex.norm_real,Real.norm_of_nonneg A.le,
    div_le_iff₀ A,div_mul_eq_mul_div,div_le_iff₀ A]
  unfold denom
  constructor
  · linarith only [W,mul_nonneg (mul_nonneg k p.le) (sq_nonneg (ρ-‖x‖))]
  · linarith only [mul_le_mul_of_nonneg_right W (norm_nonneg x),
      show 0 ≤ K*ρ^4 by positivity]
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
