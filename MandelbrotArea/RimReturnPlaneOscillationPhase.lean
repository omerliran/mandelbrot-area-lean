module

public import MandelbrotArea.RimReturnPlaneTurningPair
public import MandelbrotArea.RimReturnPlaneLinearBlock
public import MandelbrotArea.RimReturnPlaneLinearRepeat
public import MandelbrotArea.RimReturnPlaneLagFinite
public import MandelbrotArea.SurgeryRootFloorEitherMass
public import MandelbrotArea.SurgeryRootFloorOrbitMass
public import MandelbrotArea.SurgeryRootFloorEntryMass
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
# Control of the full phase derivative history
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
namespace Oscillation
open Turning
open Revisit Pivot Still

/-- A small fixed fraction of the weighted disk controls every
phase derivative through the cutoff, at the perturbed parameter.
The estimate does not require failure of coverage. -/
public theorem phase (b : 1 ≤ B) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {c a : ℂ} {k n : ℕ}, InfiniteReturns c →
      Shielded c k B → n ≤ k → weights c n*dist a c ≤ δ*‖critical k c‖^2 →
      ‖dyn a n-dyn c n‖ ≤ ε*‖dyn c n‖ := by
  obtain ⟨A,t,H⟩ := FlightWindow.source b
  obtain ⟨M,v,G⟩ := Linear.direction (show 0 < ε/16 by positivity)
  have o := one_pos.trans_le t
  have l := one_pos.trans_le v
  let δ := 1/(4*M*A)
  have d : 0 < δ := by unfold δ;positivity
  refine ⟨δ,d,?_⟩
  intro c a k n s U I W
  let R := δ*‖critical k c‖^2
  have p : 0 < R := mul_pos d (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k)))
  have V : M*(4*R) = ‖critical k c‖^2/A := by unfold R δ; field_simp
  have D : dist a c ≤ R := (le_mul_of_one_le_left dist_nonneg (weights_one c n)).trans W
  change weights c n*dist a c ≤ R at W
  have Y : ∀ i ≤ n, InjOn ((quad c)^[i]) (ball c (M*(4*R))) := by
    rw [V]
    exact fun i h ↦ (H s U (norm_nonneg _)).injective (h.trans I)
  let w := (partialSum c (n+1)-1)*(a-c)
  let F := fun y ↦ (quad a)^[n] y-critical n c-dyn c n*(y-c+w)
  have g : AnalyticOnNhd ℂ F (ball a R) :=
    fun y _ ↦ ((iterate_entire a n y (mem_univ _)).sub analyticAt_const).sub
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).add analyticAt_const))
  have J (y) (Z : y ∈ ball a R) : ‖F y‖ ≤ ε/16*((4*R)*‖dyn c n‖) := by
    have X : ‖y-c‖+weights c n*‖a-c‖ ≤ 4*R := by
      rw [← dist_eq_norm,← dist_eq_norm]
      linarith only [D,W,p,mem_ball.mp Z,dist_triangle y a c]
    have L := G s (by positivity : 0 < 4*R) Y X
    rw [add_sub_cancel,add_sub_cancel] at L
    exact L.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right X (norm_nonneg _)) (by positivity))
  have P := Revisit.half_derivative p g J (mem_closedBall_self (half_pos p).le)
  have Q : HasDerivAt F (dyn a n-dyn c n) a := by
    have V₀ : deriv ((quad a)^[n]) a = dyn a n := (state a a n).2.deriv
    simpa only [mul_one,V₀] using ((((iterate_entire a n a (mem_univ _)).differentiableAt.hasDerivAt).sub_const (critical n c)).fun_sub
      ((((hasDerivAt_id' a).sub_const c).add_const w).const_mul (dyn c n)))
  rw [Q.deriv,le_div_iff₀ p] at P
  apply le_of_mul_le_mul_right _ p
  linarith only [P]
end Oscillation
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
