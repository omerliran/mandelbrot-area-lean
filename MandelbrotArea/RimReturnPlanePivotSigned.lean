module

public import MandelbrotArea.RimReturnPlanePivotAnchor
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
# No collision is needed for a signed-sum comparison with logarithmic cost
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

/-- No collision or expansion assumption. All signed sums are
controlled by an arbitrarily small coefficient of one early sum
and a logarithmic term involving the center distance. -/
public theorem signed (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) (N : ℕ) :
    ∃ A C d : ℝ, 1 ≤ A ∧ 1 ≤ C ∧ 0 < d ∧ ∀ {k : ℕ}, Shielded c k B →
      ‖critical k c‖ < d →
      ∃ m, N*(m+1) < k ∧ m < k ∧ T*‖critical k c‖ < ‖critical m c‖ ∧
        ‖critical m c‖ ≤ A*‖critical k c‖ ∧
        (∀ i < m, A*‖critical k c‖ < ‖critical i c‖) ∧
        ∀ i ≤ k, ∀ M : ℝ, 1 ≤ M → ‖critical i c‖ ≤ M*‖critical k c‖ →
          ‖dyn c (i+1)‖*‖partialSum c (i+1)‖ ≤ M^2*(ε*‖partialSum c (m+1)‖ +
            8*Real.log (C*M)*(‖critical k c‖^2/proximity c k)) := by
  obtain ⟨A,d,u,p,H⟩ := anchor s f b t (half_pos e) N
  obtain ⟨C,w,F⟩ := log_gap s b u
  refine ⟨A,C,d,u,w,p,?_⟩
  intro k U Y
  obtain ⟨m,D,J,G,X,V,Q⟩ := H U Y
  refine ⟨m,D,J,G,X,V,?_⟩
  intro i I M h Z
  have K := F U J.le ((le_mul_of_one_le_left (norm_nonneg _) t).trans G.le) X i I M h Z
  have L : ‖critical k c‖^2*‖velocity c i-velocity c m‖ ≤
      4*Real.log (C*M)*(‖critical k c‖^2/proximity c k) := by
    rw [← mul_div_assoc,le_div_iff₀ (proximity_pos s.exceptional_mem.2 k)]
    linarith only [mul_le_mul_of_nonneg_left K (sq_nonneg ‖critical k c‖)]
  have a := norm_sub_le_norm_sub_add_norm_sub (velocity c i) (velocity c m) 0
  rw [sub_zero,sub_zero] at a
  have R : 2*‖critical k c‖^2*‖velocity c i‖ ≤ ε*‖partialSum c (m+1)‖ +
      8*Real.log (C*M)*(‖critical k c‖^2/proximity c k) := by
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg ‖critical k c‖),L,Q]
  have P := pow_le_pow_left₀ (norm_nonneg _) Z 2
  rw [mul_pow] at P
  rw [← reaction_square s]
  linarith only [mul_le_mul_of_nonneg_left R (sq_nonneg M),
    mul_le_mul_of_nonneg_right P (norm_nonneg (velocity c i))]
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
