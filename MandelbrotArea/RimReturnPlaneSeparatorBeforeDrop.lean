module

public import MandelbrotArea.RimReturnPlaneSeparatorEitherClearance
public import MandelbrotArea.RimReturnPlaneSeparatorListDrop
public import MandelbrotArea.RimReturnGapPacketFraction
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
# From a short drop to an early visit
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
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- A drop within a fixed multiple of the time from the first visit
forces a weak copy of the second visit arbitrarily early. -/
public theorem before_drop (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < δ) (u : 0 < ε) (L N : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j n : ℕ}, Shielded c k B → i < j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ d*‖critical k c‖ →
      n ≤ k + L*(k+1-i) → (1+δ)*proximity c n ≤ proximity c j →
      ∃ a ≤ i, N*(a+1) ≤ i+1 ∧ ‖dyn c (a+1)‖ ≤ ε ∧
        dist (critical a c) (critical j c) ≤ ε*‖critical j c‖ := by
  obtain ⟨ρ,r,r₀,F⟩ := Extension.base b
  have v := half_pos (mul_pos u r)
  obtain ⟨θ,z,G⟩ := Sweep.Packet.shielded N b t v
  obtain ⟨γ,_,o,q,w⟩ := reserve p (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨e,h,H⟩ := first_clearance s f b t z o q L
  refine ⟨min e (ε*ρ/2),lt_min h v,?_⟩
  intro k i j n y I J V X W K D
  have R := norm_nonneg (critical k c)
  have A : ‖dyn c (i+1)‖ ≤ θ := by
    by_contra! E
    have U := H y I J V X E.le (W.trans (mul_le_mul_of_nonneg_right (min_le_left ..) R))
    have Z := mul_lt_mul_of_pos_right w (proximity_pos s.exceptional_mem.2 n)
    linarith only [Z,U.trans (proximity_mono c K),mul_le_mul_of_nonneg_left D o.le]
  obtain ⟨a,M,P,Y,Z,_⟩ := G s y (I.le.trans J) A V
  refine ⟨a,M,P,Y.trans ((half_le_self (mul_pos u r).le).trans
    (mul_le_of_le_one_right u.le r₀)),?_⟩
  have U := W.trans (mul_le_mul_of_nonneg_right (min_le_right ..) R)
  have E := mul_le_mul_of_nonneg_left ((F s.exceptional_mem.2 y).earlier _ J) u.le
  linarith only [E,dist_triangle (critical a c) (critical i c) (critical j c),Z,U]


end WeakReturn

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
