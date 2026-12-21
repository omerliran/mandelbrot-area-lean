module

public import MandelbrotArea.RimReturnPlaneClearCenters
public import MandelbrotArea.RimReturnGapTubeSpeed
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
# From a root-free record to a univalent disk at a fixed cost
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

/-- At a record minimum, clearance of all preimages including
the terminal depth forces injectivity on a fixed subdisk.
No bound on the length or on the derivatives is required. -/
public theorem record_disk :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {h : ℕ} {r : ℝ},
      c ∉ attracting → 0 < r →
      (∀ j ≤ h, ‖critical h c‖ ≤ ‖critical j c‖) →
      (∀ z ∈ zeros c h, K*r < dist z c) →
        InjOn ((quad c)^[h]) (ball c r) := by
  obtain ⟨W,t,F⟩ := PhaseTube.ordering
  obtain ⟨N,G⟩ := capacity 1 one_pos
  obtain ⟨C,a,H⟩ := PhaseTube.mark one_pos t G
  refine ⟨3*C,by linarith only [a],?_⟩
  intro c h r s p m Y
  have z := mul_pos (one_pos.trans_le a) p
  have y : r ≤ C*r := le_mul_of_one_le_left p.le a
  have U (i) (l : i ≤ h) (x) (V : dist x c ≤ 3*(C*r)) : (quad c)^[i] x ≠ 0 :=
    fun X ↦ (Y x ⟨i,l,X⟩).not_ge (by rwa [mul_assoc])
  apply inject_slow p (fun i l x v ↦ U i l.le x (by linarith only [mem_ball.mp v,y,p]))
  intro i l x v
  have Q : ¬ RootRing.Radial c (h+1) i W := by
    intro P
    have D := F s P h l (Nat.lt_succ_self h)
    rw [one_mul] at D
    exact D.not_ge (m i l.le)
  unfold RootRing.Radial at Q
  push Not at Q
  obtain ⟨j,w,L,E,D,R⟩ := Q
  have w₀ : w ≠ 0 := by
    intro e
    rw [e,norm_zero,mul_zero] at R
    exact (norm_pos_iff.mpr (LocalSize.no_zero s i)).not_ge R
  let V := closedBall c (C*r)
  have X : x ∈ V := mem_closedBall.mpr ((mem_ball.mp v).le.trans y)
  have Z : Growth.Crossing V (1*(C*r)) c x :=
    fun _ g u ↦ u c (mem_closedBall_self z.le) x X
      (by rw [one_mul,dist_comm];exact mem_closedBall.mp X) g
  apply le_of_mul_le_mul_left _ (one_pos.trans_le a)
  rw [← mul_assoc,mul_one]
  refine H z (fun _ J ↦ by rw [one_mul];exact mem_closedBall.mp J) X Z
    (iterate_entire c i) ?_ w₀ (by rwa [← critical_eq]) (by rwa [← critical_eq])
  intro a A b B₀
  have L₀ : dist b c ≤ 3*(C*r) := by
    linarith only [mem_closedBall.mp A,mem_ball.mp B₀,dist_triangle b a c]
  refine ⟨U i l.le b L₀,?_⟩
  intro e
  apply U (j+i) (by omega) b L₀
  rw [iterate_add_apply,e,E]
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
