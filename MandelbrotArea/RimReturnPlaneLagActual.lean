module

public import MandelbrotArea.RimReturnPlaneLagFlexible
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
# From complex derivative control to a repelling periodic point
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

public lemma actual_cycle (t : 1 ≤ T) (a : 0 < α) (o : α ≤ 1) (e : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ {c x : ℂ} {i k m : ℕ} {L κ : ℝ}, Base c k L → InfiniteReturns c →
      Balanced c k i m L (T+1) κ d α → dist (critical m c) x ≤ d*L^2 →
      dist (mulAt c (critical m c) (i-m)) 1 < ε/2 →
      ∃ z : ℂ, Cycle c z (i-m) ε ∧ dist z x < ε*L^2 ∧
        dist (mulAt c z (i-m)) 1 < ε := by
  obtain ⟨θ,b,F⟩ := Sweep.NearlyNeutral.period (show 1 ≤ T+2 by linarith only [t]) a o (half_pos e)
  let ν := min 1 (ε/2)
  have r : 0 < ν := by unfold ν; positivity
  have j : ν ≤ 1 := min_le_left ..
  have z : ν ≤ ε/2 := min_le_right ..
  let d := min ν (min θ 1/(8*(T+1)))
  have T₀ := one_pos.trans_le t
  have w : 0 < d := by unfold d;positivity
  have M : d ≤ ν := min_le_left _ _
  have V : d ≤ min θ 1/(8*(T+1)) := min_le_right _ _
  refine ⟨d,w,M.trans j,?_⟩
  intro c x i k m L κ H s Y X J₀
  have P := H.pos
  have D := Y.mono M
  have R := (D.ratio s).1
  have I := Y.stop
  have J := Y.bound
  have U := Y.start
  have W : L^2 ≤ dist (critical m c) c := by
    nth_rw 1 [← Nat.sub_add_cancel U]
    rw [square_distance]
    exact pow_le_pow_left₀ P.le (H.earlier (m-1) (by omega)) _
  have N := Y.move.trans (mul_le_mul (mul_le_mul_of_nonneg_left Y.low (by norm_num : (0:ℝ) ≤ 8))
    Y.point dist_nonneg (by positivity))
  have A : dist (critical m c) (critical i c) ≤ min θ 1*L^2 := N.trans (by
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp V) (sq_nonneg L)])
  have K : dist (critical m c) c ≤ (T+2)*L^2 := by
    have Q := A.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    linarith only [Q,Y.point,dist_triangle (critical m c) (critical i c) c]
  obtain ⟨w,L₀,W₀,X₀,A₀⟩ := F H s (Nat.sub_pos_of_lt I) (by omega) W K Y.inverse
    (by linarith only [R,j]) (A.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  refine ⟨w,⟨Nat.sub_pos_of_lt I,L₀,A₀,?_⟩,?_,?_⟩
  · rw [dist_eq_norm] at X₀
    linarith only [X₀,z,R,norm_sub_norm_le (mulAt c w (i-m)) (mulAt c (critical m c) (i-m))]
  · linarith only [W₀,X,mul_le_mul_of_nonneg_right (M.trans z) (sq_nonneg L),
      dist_triangle w (critical m c) x]
  linarith only [X₀,J₀,dist_triangle (mulAt c w (i-m)) (mulAt c (critical m c) (i-m)) 1]

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
