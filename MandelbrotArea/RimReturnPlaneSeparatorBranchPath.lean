module

public import MandelbrotArea.RimReturnPlaneSeparatorBranches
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
# A path avoiding the controlled terminal preimages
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

/-- A collision away from the slow branches yields a path with
uniform width at the base, through the original phase points. -/
public theorem branch_path (u₀ : 1 ≤ B) (p : 0 < β) (q : β < 1) :
    ∃ K d : ℝ, 2 ≤ K ∧ 0 < d ∧
      ∀ {c a : ℂ} {R t C : ℝ} {n m i : ℕ} {Z : ℂ → ℂ},
        0 < R → Schottky.clear c R (n+1) → i ≤ n → m ≤ n →
        0 < t → t ≤ R → a ∈ closedBall c (β*t) →
        AnalyticOnNhd ℂ Z (ball c t) → Z a = critical i a →
        (∀ z ∈ ball c t, ‖Z z/critical i z‖ ≤ B) →
        ‖critical i c‖ ≤ B*dist (Z c) (critical i c) →
        (∀ Y ∈ branches c R C m, AnalyticOnNhd ℂ Y (ball c t) ∧
          ∀ z ∈ ball c t, critical i z ≠ Y z ∧ Z z ≠ Y z ∧
            ‖critical i z/(critical i z-Y z)‖ ≤ B) →
          ∀ δ : ℝ, 0 < δ →
            Rescaling.Growth.Crossing (Rescaling.Growth.Tube (critical i c)
              (poles c m C) K d (dist (Z c) (critical i c)))
              (δ*dist (Z c) (critical i c)) (critical i c) (Z c) := by
  obtain ⟨K,d,k,b,H⟩ := path_of_traces p q
    (show 1 ≤ B+1 by linarith only [u₀])
  refine ⟨K,d,k,b,?_⟩
  intro c a R t C n m i Z v u l j t₀ r₀ y G J M W F
  have A := ball_subset_ball (x:=c) r₀
  have T : ∀ z ∈ ball c t, critical i z ≠ 0 :=
    fun z h ↦ u z (A h) i (Nat.lt_succ_of_le l)
  have E : Z c ≠ critical i c := by
    intro e
    rw [e,dist_self,mul_zero] at W
    exact (norm_pos_iff.mpr (T _ (mem_ball_self t₀))).not_ge W
  obtain ⟨𝒲,L,N⟩ := moving_traces t₀ u₀
    (fun z _ ↦ (critical_entire i).analyticAt z) T G M
    (closedBall_subset_ball (mul_lt_of_lt_one_left t₀ q) y) J W F (branch_apart u j r₀)
  apply H L y E
  intro z f
  obtain ⟨Y,Y₀,D⟩ := Punctures.extend u (mem_ball_self v) (Nat.succ_le_succ j) f.1
  have a₀ : Y ∈ branches c R C m := ⟨Y₀,by rw [D]; exact f.2⟩
  obtain ⟨V,w,e⟩ := N _ a₀
  exact ⟨V,w,by rw [← D]; exact e⟩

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
