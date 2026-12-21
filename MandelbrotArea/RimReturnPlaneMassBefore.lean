module

public import MandelbrotArea.RimReturnPlaneMassBetween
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
# Simultaneous exclusion before a single peak forced by a center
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

/-- At a nearby center, a single large peak can be chosen before
the second visit of every strong pair in any prescribed band.
In particular, the center itself need not precede the pairs. -/
public theorem first_peak (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (v : 0 < L) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {T η : ℝ}, 1 ≤ T → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {k h n : ℕ} {a : ℂ}, Shielded c k B →
        h ≤ k → n ≤ k → critical n a = 0 → weights c k*dist c a ≤ L*‖critical k c‖^2 →
        (∀ m < h, C*‖critical k c‖ < ‖critical m c‖) →
        ∃ l, Peak c h (max h n) l ∧ ε*weights c k < ‖partialSum c (l+1)‖ ∧
          ∀ {i j : ℕ}, Revisit c k i j T η δ → h ≤ i →
            l < j ∧ ε*weights c k < |weights c l-weights c i| ∧
              ε*weights c k < weights c j-weights c l := by
  obtain ⟨ε,C,u,q,H⟩ := delay b v
  refine ⟨ε/2,C,half_pos u,q,?_⟩
  intro T η t p
  obtain ⟨d,o,F⟩ := before_pair s f b t p u
  obtain ⟨w,y,G⟩ := endpoints s f b t p (half_pos u)
  refine ⟨_,lt_min o y,?_⟩
  intro k h n a U g r Z J Q
  obtain ⟨z,I,A,X⟩ := H s U g r Z J Q
  obtain ⟨l,P⟩ := choose_peak c (le_max_left h n)
  have D := X.trans_le (P.2.2 z I A)
  refine ⟨l,P,by linarith only [D,mul_pos u (weights_pos c k)],?_⟩
  intro i j V Y
  have R := F U (V.relax (min_le_left ..)) Y (max_le g r) P D.le
  obtain ⟨E,M⟩ := G U (V.relax (min_le_right ..))
  have B₁ := (norm_sub_norm_le _ _).trans (interval c i l)
  have B₂ := norm_sub_norm_le (partialSum c (l+1)) (partialSum c (j+1))
  rw [norm_sub_rev] at B₂
  exact ⟨R,by linarith only [B₁,E,D],by linarith only [B₂.trans (segment_mass c R.le),M,D]⟩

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
