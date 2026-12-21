module

public import MandelbrotArea.RimReturnPlaneRootLinear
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
# A single derivative power at every shielded preimage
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- Every precritical point through the shielded time has clearance. -/
public lemma root_clear (H : Extension.Base c k R)
    (j₁ : j ≤ k+1) (w : (quad c)^[j] x = 0) :
    Backward.Clear c x j (R/8) := by
  intro i l
  by_contra! a
  have Z := central_gap H a (by omega : 0 < j-i) (by omega)
  rw [← iterate_add_apply,Nat.sub_add_cancel l.le,w,norm_zero] at Z
  linarith only [H.pos,Z]

/-- A single power replaces the squared derivative cost at every
shielded root. No bound on its rescaled position is needed. -/
public theorem sharp (b : 1 ≤ B) (a : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x z : ℂ} {k j n : ℕ} {r : ℝ},
      c ∉ attracting → Shielded c k B → 0 < j → j ≤ k+1 →
      (quad c)^[j] x = 0 → 0 < r → ‖mulAt c x j‖*r ≤ δ*‖critical k c‖ →
      0 < n → Continuation.Avoid c (critical k c) z n α →
      (quad c)^[n] z ∈ closedBall x r →
      ∃ G, Lift c G ((quad c)^[n] z) n (250*r) ∧ G ((quad c)^[n] z) = z := by
  obtain ⟨d,p,F⟩ := linear
  obtain ⟨e,u,_,E⟩ := Extension.base b
  let t := min (e/8) α
  have q : 0 < t := lt_min (by positivity) a
  refine ⟨d*t,by positivity,?_⟩
  intro c x z k j n r s h l m w v y J U Q
  have D := norm_pos_iff.mpr (LocalSize.no_zero s k)
  refine F (no_short_of_out s _) (mul_pos q D) l J w ?_ ?_ v (by rwa [← mul_assoc]) Q
  · intro i a
    have Z : t*‖critical k c‖ ≤ e/8*‖critical k c‖ := mul_le_mul_of_nonneg_right (min_le_left ..) D.le
    rw [div_mul_eq_mul_div] at Z
    exact Z.trans (root_clear (E s h) m w i a)
  · intro i a
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) D.le).trans (U i a)
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
