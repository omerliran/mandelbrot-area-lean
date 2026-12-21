module

public import MandelbrotArea.RimReturnPlaneMassReference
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

/-!
# Absolute velocities throughout an expanding collision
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

/-- One and the same earlier record controls velocities through k.
The relative error can be prescribed before choosing the record. -/
public theorem absolute (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < η) (v : 1 < A) (e : 0 < ε) (K : ℝ) :
    ∃ L δ : ℝ, 1 ≤ L ∧ 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B →
      Revisit c k i j T η δ → A*‖dyn c i‖ ≤ ‖dyn c j‖ →
      ∃ h < k, (∀ m ≤ h, ‖critical h c‖ ≤ ‖critical m c‖) ∧
        K*‖critical k c‖ < ‖critical h c‖ ∧ ‖critical h c‖ ≤ L*‖critical k c‖ ∧
        ∀ n ≤ k, ∀ M : ℝ, 1 ≤ M → ‖Moment.point c k n‖ ≤ M →
          ‖critical k c‖^2*‖velocity c n‖ ≤ ε*(‖partialSum c (h+1)‖ +
            (1+Real.log M)*(‖critical k c‖^2/proximity c k)) := by
  obtain ⟨L,d,a,l,o,q,H⟩ := reference s f b (half_pos e) K
  obtain ⟨u,g,F⟩ := expanding_small s f b t p v (lt_min q (half_pos e))
  obtain ⟨w,y,Y⟩ := ExpansionGap.automatic s b T η o
  refine ⟨L,min u w,l,lt_min g y,?_⟩
  intro k i j U W R
  obtain ⟨P,r,Z,X⟩ := F U (W.relax (min_le_left ..)) R
  obtain ⟨h,m,N,D,E,J⟩ := H U (Y U (W.relax (min_le_right ..)))
    ⟨P,r,Z.trans (min_le_left ..),X⟩
  refine ⟨h,m,N,D,E,?_⟩
  intro n G M a₀ V
  have S : Small c k (ε/2) := ⟨P,r,Z.trans (min_le_right ..),X⟩
  have I := S.velocity_bound s G a₀ V
  have B₀ := proximity_pos s.exceptional_mem.2 k
  have L₀ : ‖critical k c‖^2*‖velocity c n-velocity c k‖ ≤
      ε/2*((1+Real.log M)*(‖critical k c‖^2/proximity c k)) := by
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ B₀]
    linarith only [mul_le_mul_of_nonneg_left I (sq_nonneg ‖critical k c‖)]
  have C := norm_sub_le_norm_sub_add_norm_sub (velocity c n) (velocity c k) 0
  rw [sub_zero,sub_zero] at C
  have U₀ := Real.log_nonneg a₀
  linarith only [mul_le_mul_of_nonneg_left C (sq_nonneg ‖critical k c‖),L₀,J,
    show 0 ≤ ε*‖partialSum c (h+1)‖ by positivity,
    show 0 ≤ ε*Real.log M*(‖critical k c‖^2/proximity c k) by positivity]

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
