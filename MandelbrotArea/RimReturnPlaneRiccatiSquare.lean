module

public import MandelbrotArea.RimReturnPlaneRiccatiState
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
# A quadratic remainder controlled in the sum of squares norm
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

@[expose] public def cost (x y g : ℂ) (M : ℝ) :=
  (‖y-x‖+‖g‖^2)*M+‖g*x‖^2

public lemma cost_low (x y g : ℂ) (l : 0 ≤ M) :
    ‖y-x‖*M ≤ cost x y g M := by
  unfold cost
  linarith only [mul_nonneg (sq_nonneg ‖g‖) l,sq_nonneg ‖g*x‖]

public theorem square (k : 1 ≤ K) (t : 0 < ρ) (m : ρ+‖u‖+‖w‖ ≤ M)
    (P : 4*K*M ≤ 1) (D : ‖b‖ ≤ K) (N : ‖p‖ ≤ K*ρ)
    (X : ‖x‖ ≤ K) (h : Represents b p x z u w) (g : ℂ) :
    ‖g^2*z^2*(x+u)‖ ≤ 16*K*(‖g*x‖^2+‖g‖^2*M) := by
  obtain ⟨q,_,l⟩ := small k t m P
  have e := t.le.trans q
  obtain ⟨Z,U,_⟩ := control k t m P D N X h
  have W : ‖z‖^2 ≤ 8*(‖x‖^2+M) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) Z 2,
      sq_nonneg (‖x‖-M),mul_le_mul_of_nonneg_left l e]
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_mul,mul_pow]
  have G := mul_le_mul W U (norm_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left G (sq_nonneg ‖g‖)]

public theorem update_bound (k : 1 ≤ K) (t : 0 < ρ) (m : ρ+‖u‖+‖w‖ ≤ M)
    (P : 4*K*M ≤ 1) (D : ‖b‖ ≤ K) (N : ‖p‖ ≤ K*ρ)
    (X : ‖x‖ ≤ K) (h : Represents b p x z u w)
    (D₁ : ‖b'‖ ≤ K) (N₁ : ‖p'‖ ≤ K*ρ)
    (A : ‖a‖*‖x‖ ≤ 5*K*ρ*‖y-x‖) (g : ℂ) :
    ‖update b' p' a g x y z u w‖ ≤ 16*K*cost x y g M := by
  have q := (small k t m P).1
  have o := one_pos.trans_le k
  have R := square k t m P D N X h g
  have F := multiplier k m D₁ N₁
  unfold update cost
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_mul a,norm_mul (y-x)]
  linarith only [A,R,mul_le_mul_of_nonneg_left F (norm_nonneg (y-x)),
    mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ K*‖y-x‖),
    show 0 ≤ K*‖y-x‖*ρ by positivity]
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
