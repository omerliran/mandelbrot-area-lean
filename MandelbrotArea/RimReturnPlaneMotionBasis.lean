module

public import MandelbrotArea.RimReturnPlaneMotionSample
public import MandelbrotArea.RimReturnPlaneMotionFamily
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
# Holomorphic return maps in the two variables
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
open Punctures.Contacts

/-- Normality on disks of fixed relative size, now including both
holomorphic slices. -/
public theorem sample_family (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ d r M : ℝ, 0 < d ∧ d ≤ 1/2 ∧ 0 < r ∧ 2 ≤ M ∧
      ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ}, InfiniteReturns c →
        Shielded c k B → Revisit c k i j T η ε → 0 < ε → ε ≤ d →
          LocalFamily (fun a ↦ relativeMap a i j) c 1 (d*proximity c k) r M := by
  obtain ⟨d,r,M,p,q,u,v,F⟩ := normal_lag b₀ t e
  refine ⟨d,r,M+2,p,q,u,by linarith,?_⟩
  intro c k i j ε s h z f g
  have S := proximity_pos s.exceptional_mem.2 k
  have W : d*proximity c k ≤ proximity c k := mul_le_of_le_one_left S.le
    (by linarith only [q])
  have P (a : ℂ) (x : a ∈ ball c (d*proximity c k)) : critical i a ≠ 0 :=
    gap_clear c k a (ball_subset_ball W x) i (Nat.lt_succ_of_le (z.first.le.trans z.last))
  refine ⟨mul_pos p S,u,by linarith,?_,?_,?_⟩
  · intro a x b _
    have H : AnalyticAt ℂ (fun b ↦ critical i a*b) b :=
      analyticAt_const.fun_mul analyticAt_id
    exact ((iterate_entire a (j-i) _ (mem_univ _)).comp H).div analyticAt_const (P a x)
  · intro b _
    have J : AnalyticOnNhd ℂ (fun a ↦ critical i a*b) (ball c (d*proximity c k)) :=
      fun a _ ↦ ((critical_entire i).analyticAt a).fun_mul analyticAt_const
    have L := analytic_iterates analyticOnNhd_id J (j-i)
    exact fun a x ↦ (L a x).fun_div ((critical_entire i).analyticAt a) (P a x)
  · intro a x b y
    exact (F s h z f g a (ball_subset_closedBall x) b (ball_subset_closedBall y)).trans
      (by linarith)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
