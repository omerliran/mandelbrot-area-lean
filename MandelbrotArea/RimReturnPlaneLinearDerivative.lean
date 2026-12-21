module

public import MandelbrotArea.RimReturnPlaneLinearTogether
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
# Relative control of every earlier derivative in a product of disks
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

/-- Relative error of each complex phase derivative on the same
family of weighted disks. The parameter and the point may vary
with the time being tested. -/
public theorem derivative (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (v : 1 ≤ L) (e : 0 < ε) (N : ℕ) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k h : ℕ}, Shielded c k B →
      ‖critical k c‖ < d → Absent c k h A η →
      ∀ n ≤ N*(h+1), ∀ a x : ℂ, dist x c+weights c n*dist a c ≤ L*‖critical k c‖^2 →
        ‖deriv ((quad a)^[n]) x-dyn c n‖ ≤ ε*‖dyn c n‖ := by
  obtain ⟨A,η,d,u,p,q,G⟩ := together s f b
    (show 1 ≤ 2*L by linarith only [v]) (show 0 < ε/8 by positivity) N
  refine ⟨A,η,d,u,p,q,?_⟩
  intro k h U Y Z n m a x D
  let R := L*‖critical k c‖^2
  have P : 0 < R := mul_pos (one_pos.trans_le v) (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k)))
  let w := (partialSum c (n+1)-1)*(a-c)
  let F := fun y ↦ (quad a)^[n] y-critical n c-dyn c n*(y-c+w)
  have V : AnalyticOnNhd ℂ F (ball x R) :=
    fun y _ ↦ ((iterate_entire a n y (mem_univ _)).sub analyticAt_const).sub
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).add analyticAt_const))
  have W (y) (J : y ∈ ball x R) : ‖F y‖ ≤ ε/8*((2*R)*‖dyn c n‖) := by
    have T : dist y c+weights c n*dist a c ≤ 2*L*‖critical k c‖^2 := by
      have H := mem_ball.mp J
      unfold R at H
      linarith only [D,dist_triangle y x c,H]
    refine (G U Y Z n m a y T).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold R
    rwa [← mul_assoc]
  have I := Revisit.half_derivative P V W (mem_closedBall_self (half_pos P).le)
  have Q : HasDerivAt F (deriv ((quad a)^[n]) x-dyn c n) x := by
    simpa only [mul_one] using
      (((iterate_entire a n x (mem_univ _)).differentiableAt.hasDerivAt.sub_const
        (critical n c)).fun_sub ((((hasDerivAt_id' x).sub_const c).add_const w).const_mul
          (dyn c n)))
  rw [Q.deriv,le_div_iff₀ P] at I
  apply le_of_mul_le_mul_right _ P
  linarith only [I]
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
