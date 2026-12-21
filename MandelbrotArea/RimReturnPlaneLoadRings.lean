module

public import MandelbrotArea.RimReturnPlaneLoadRadial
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
# A contact in every prescribed outer annulus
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

namespace Switch
variable {X₆ G₆ Z₆ : ℕ → ℂ} {Φ : ℕ → ℂ → ℂ}
variable {c₀ c₁ t₁ : ℝ}

namespace Active
open Response.Suffix
variable {Ψ : ℕ → ℕ → ℂ → ℂ} {J₇ J₈ L₇ : ℝ}

namespace Echo
open Gap.ContactsAtScale
variable {r₂ s₂ : ℝ}

namespace Chain
variable {F₁ : ℂ → ℂ} {Z₁₁ : ℕ → ℝ} {W₁₁ : ℕ → ℕ → ℝ}
namespace Load
variable {t v₀ b₀₀ : ℕ} {Y₁₂ : ℕ → ℝ}
public lemma Repeated.larger (U : Repeated c i t q R) (s : InfiniteReturns c)
    (p : 0 < L) (h : 4*(5*q*R) ≤ L) :
    ∃ m < t-i, ∃ g v, Hit c t m (L*‖dyn c t‖) g v := by
  have w := norm_pos_iff.mpr (s.nonzero t)
  have a := U.strict.le
  apply Gap.ContactsAtScale.first (by positivity) (Nat.sub_le t i)
  rw [Nat.sub_sub_self a]
  intro F
  exact U.folded (Suffix.injective (by positivity) a F
    (mul_le_mul_of_nonneg_right h w.le) s)

/-- If the return derivatives stay small throughout the block, each
prescribed radius has an earlier visit in its outer relative annulus. -/
public theorem Repeated.ring (U : Repeated c i t q R) (s : InfiniteReturns c)
    (p : 0 < L) (h : 4*(5*q*R) ≤ L) (u : L ≤ A) (e : 0 < δ)
    (D : ∀ k, i ≤ k → k < t → 2*A*‖dyn c k‖ < δ^2*‖critical k c‖) :
    ∃ m < t-i, ∃ g v, Hit c t m (L*‖dyn c t‖) g v ∧
      (1-δ)*L*‖dyn c t‖ < dist (critical m c) (critical t c) := by
  obtain ⟨m,b,g,v,H⟩ := U.larger s p h
  refine ⟨m,b,g,v,H,?_⟩
  have x := H.prior
  have a := (radial s H (k:=t-m-1) (by omega)).1
  have f := mem_ball_zero_iff.mp H.inside
  have j := D (t-m-1) (by omega) (by omega)
  have y : 1-δ < ‖v‖ := by
    by_contra! n
    have l := pow_le_pow_left₀ e.le (show δ ≤ 1-‖v‖ by linarith only [n]) 2
    have o := (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans a
    have W : 2*L*‖v‖ ≤ 2*A := by
      linarith only [mul_lt_of_lt_one_right (show 0 < 2*L by positivity) f,u]
    exact j.not_ge (o.trans (mul_le_mul_of_nonneg_right W (norm_nonneg _)))
  have w := norm_pos_iff.mpr (s.nonzero t)
  rw [H.radius,mul_assoc,mul_comm (L*‖dyn c t‖)]
  exact mul_lt_mul_of_pos_right y (by positivity)
end Load
end Chain
end Echo
end Active
end Switch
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
