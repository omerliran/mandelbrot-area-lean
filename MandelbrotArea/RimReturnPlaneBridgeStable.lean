module

public import MandelbrotArea.RimReturnPlaneBridgePath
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
# Moving both endpoints while preserving a fixed target radius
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

/-- The endpoint can move in both coordinates. One target size
and one bound on the test point preimage work for all moves. -/
public theorem stable (o : IsOpen D) (h : Dᶜ.Countable) (m : a ∈ D) (n : b ∈ D) :
    ∃ (W : Set ℂ) (r d : ℝ), IsCompact W ∧ W ⊆ D ∧ 0 < r ∧ r < 1 ∧ 0 < d ∧
    ∀ y ∈ closedBall a d, ∀ x ∈ closedBall b d,
      ∃ χ : ℂ → ℂ, Univalent.Sheet χ ∧ MapsTo χ Renorm.disk W ∧
       χ 0 = y ∧ x ∈ χ '' ball 0 r ∧ d ≤ ‖deriv χ 0‖/8 := by
  obtain ⟨f,U,H,Z,⟨w,V,J⟩,G,Q,Y⟩ := path_disk o h m n
  obtain ⟨ε,p,A⟩ := Q.exists_cthickening_subset_open o Y
  obtain ⟨r,q,l⟩ := exists_between (mem_ball_zero_iff.mp V)
  have P := (norm_nonneg w).trans_lt q
  have R := sub_pos.mpr q
  have T : ball w (r-‖w‖) ⊆ ball 0 r :=
    ball_subset_ball' (by rw [dist_zero_right,sub_add_cancel])
  have S := T.trans (ball_subset_ball l.le)
  have F := koebe_quarter' (H.ana.mono S) (H.inj.mono S)
  have L := norm_pos_iff.mpr (H.inj.deriv_ne_zero isOpen_ball V (H.ana w V))
  have I := norm_pos_iff.mpr (H.inj.deriv_ne_zero isOpen_ball Charts.center_mem
    (H.ana _ Charts.center_mem))
  let d := min ε (min (‖deriv f 0‖/8) ((r-‖w‖)*‖deriv f w‖/16))
  have B : 0 < d := by unfold d; positivity
  refine ⟨cthickening ε U,r,d,Q.cthickening,A,P,l,B,?_⟩
  intro y y₀ x x₀
  have j : ‖y-a‖ ≤ d := by rwa [mem_closedBall,dist_eq_norm] at y₀
  let χ (z : ℂ) := (y-a)+f z
  refine ⟨χ,⟨fun z z₀ ↦ analyticAt_const.add (H.ana z z₀),
    fun _ z₀ _ t e ↦ H.inj z₀ t (add_left_cancel e)⟩,?_,?_,?_,?_⟩
  · intro z v
    apply mem_cthickening_of_dist_le (χ z) (f z) ε U (G v)
    unfold χ
    rw [dist_eq_norm,add_sub_cancel_right]
    exact j.trans (min_le_left ..)
  · simp [χ,Z]
  · have M : x-(y-a) ∈ ball (f w) ((r-‖w‖)*‖deriv f w‖/4) := by
      rw [J,mem_ball,dist_eq_norm,sub_right_comm]
      have E : d ≤ (r-‖w‖)*‖deriv f w‖/16 :=
        (min_le_right ..).trans (min_le_right ..)
      rw [mem_closedBall,dist_eq_norm] at x₀
      linarith only [norm_sub_le (x-b) (y-a),B,E,j,x₀]
    obtain ⟨z,v,k⟩ := F M
    exact ⟨z,T v,by simp [χ,k]⟩
  unfold χ
  rw [deriv_const_add]
  exact (min_le_right ..).trans (min_le_left ..)

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
