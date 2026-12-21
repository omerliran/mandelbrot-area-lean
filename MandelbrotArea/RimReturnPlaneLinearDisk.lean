module

public import MandelbrotArea.RimReturnPlaneClearCoverage
public import MandelbrotArea.SurgeryRootFloorDerivativeLift
public import MandelbrotArea.SurgeryRootFloorFinalLinear
public import MandelbrotArea.SurgeryRootFloorScaledDerivative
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
# A uniform bound for simultaneous variation of the parameter and input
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
namespace Linear

/-- Complex derivatives at different starting points on one common
univalent disk. The bound on the right is independent of the depth. -/
public lemma lower_bound (s : InfiniteReturns c) (p : 0 < R)
    (h : InjOn ((quad c)^[n]) (ball c (16*R))) (z : ℂ) (e : z ∈ ball c (R/2)) :
    1 < 3*‖dyn c n‖⁻¹*‖deriv ((quad c)^[n]) z‖ := by
  have w := mem_ball.mp e
  have V : ball z (8*R) ⊆ ball c (16*R) :=
    ball_subset_ball' (by linarith only [p,w])
  have D := (physical_growth ((iterate_entire c n).mono (subset_univ _))
    (h.mono V) (z:=c) (by rw [dist_comm]; linarith only [w,p])).2
  rw [(state c c n).2.deriv] at D
  have A := norm_pos_iff.mpr (s.nonzero n)
  rw [mul_right_comm,← div_eq_mul_inv,lt_div_iff₀ A]
  change ‖dyn c n‖ ≤ _ at D
  linarith only [D,A]

/-- A bound on the full two-variable orbit over weighted disks.
The mass and the last derivative are evaluated only at the original
parameter. -/
public theorem orbit_bound (s : InfiniteReturns c) (p : 0 < R)
    (h : ∀ j ≤ n, InjOn ((quad c)^[j]) (ball c (16*R)))
    (g : dist x c + weights c n*dist a c ≤ R/512) :
    ‖(quad a)^[n] x-critical n c‖ ≤
      12*(dist x c+weights c n*dist a c)*‖dyn c n‖ := by
  let b := fun j ↦ 3*‖dyn c j‖⁻¹
  have H : ∑ j ∈ Finset.range (n+1), b j = 3*weights c n := by
    rw [weights,Finset.mul_sum]
  have q := mul_nonneg (weights_pos c n).le (dist_nonneg (x:=a) (y:=c))
  have v := dist_nonneg (x:=x) (y:=c)
  have u : 48*dist c a/R*(∑ j ∈ Finset.range (n+1), b j) ≤ 1/2 := by
    rw [H,div_mul_eq_mul_div,div_le_iff₀ p,dist_comm c a]
    linarith only [g,p,v]
  obtain ⟨y,Y,D,_⟩ := derivative_lift p
    (fun j l ↦ And.intro (show 0 < b j by unfold b; have := norm_pos_iff.mpr (s.nonzero j); positivity)
      (lower_bound s p (h j l))) (show dist x c ≤ R/8 by linarith only [p,g,q]) u
  rw [H,dist_comm c a] at D
  have W := (physical_growth ((iterate_entire c n).mono (subset_univ _))
    (h n le_rfl) (z:=y) (by linarith only [g,q,v,p,D])).1
  rw [Y,← critical_eq,dist_eq_norm,(state c c n).2.deriv] at W
  refine W.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith only [D,v]
end Linear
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
