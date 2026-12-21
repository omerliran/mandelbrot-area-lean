module

public import MandelbrotArea.RimReturnPlanePivotPrefix
public import MandelbrotArea.RimReturnPlaneMassEnds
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
# Large signed sums at strong visits force all strong collisions into a late tail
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
namespace Pivot
open Revisit

/-- If a strong return carries significant signed mass, every
strong collision in any prescribed fixed band has to start later.
It must also leave arbitrarily little absolute mass unspent. -/
public theorem terminal_pairs (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (e : 0 < ε)
    (m : 1 ≤ M) (q : 0 < θ) (y : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j l : ℕ}, Shielded c k B → Revisit c k i j T η δ →
      l ≤ k → ‖critical l c‖ ≤ M*‖critical k c‖ → θ ≤ ‖dyn c (l+1)‖ →
      ε*weights c k ≤ ‖partialSum c (l+1)‖ →
      l < i ∧ weights c k-weights c i < α*weights c k ∧
        ε/2*weights c k ≤ weights c i-weights c l := by
  obtain ⟨r,a,H⟩ := peak_growth s f b t p e
  obtain ⟨d,o,G⟩ := mass_growth s b t p y
  obtain ⟨u,v,F⟩ := small_sum s f b t p
    (show 1 < 1+min r d by linarith only [lt_min a o]) m q (half_pos e)
  obtain ⟨w,z,J⟩ := endpoints s f b t p (half_pos e)
  refine ⟨min (min r d) (min u w),lt_min (lt_min a o) (lt_min v z),?_⟩
  intro k i j l U V I X Y Q
  have R : ‖dyn c j‖ < (1+min r d)*‖dyn c i‖ := by
    by_contra! E
    have C := F U (V.relax ((min_le_right ..).trans (min_le_left ..))) E l I X Y
    linarith only [C,Q,mul_pos e (weights_pos c k)]
  have L : l < i := by
    by_contra! B₀
    have C := H U (V.relax ((min_le_left ..).trans (min_le_left ..))) l B₀ I Q
    exact R.not_ge ((mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_left ..))
      (norm_nonneg _)).trans C)
  refine ⟨L,?_,?_⟩
  · by_contra! B₀
    have C := G U (V.relax ((min_le_left ..).trans (min_le_right ..))) B₀
    exact R.not_ge ((mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_right ..))
      (norm_nonneg _)).trans C)
  have E := (J U (V.relax ((min_le_right ..).trans (min_le_right ..)))).1
  have A := norm_sub_norm_le (partialSum c (l+1)) (partialSum c (i+1))
  rw [norm_sub_rev] at A
  linarith only [A.trans (segment_mass c L.le),E,Q]
end Pivot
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
