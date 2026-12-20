module

public import MandelbrotArea.RimReturnPlaneLagCharts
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
# Bounds for the full lag after a strong return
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

/-- An extra final squaring is allowed, even if the second
visit occurs at the very last index. -/
public lemma last_square (B : Base c k L) (j : 0 < n) (h : n ≤ k+1)
    (u : dist (critical n c) c ≤ T*L^2)
    (v : y ∈ closedBall c (L^2/4/16)) :
    dist ((quad c)^[n] y) c ≤ 4*T*L^2 := by
  have H := B.clear.orbit (j:=n-1) (by omega) v
  have D : ‖(quad c)^[n-1] y‖ ≤ 2*‖critical (n-1) c‖ := by
    rw [dist_eq_norm] at H
    linarith only [H,norm_nonneg (critical (n-1) c),
      norm_sub_norm_le ((quad c)^[n-1] y) (critical (n-1) c)]
  rw [← Nat.sub_add_cancel j,square_distance] at u
  rw [← Nat.sub_add_cancel j,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  linarith only [u,pow_le_pow_left₀ (norm_nonneg _) D 2]

public lemma strong_bound (B : Base c k L) (l : n ≤ k) (j : 0 < q) (b : n+q ≤ k+1)
    (u : dist (critical n c) c ≤ T*L^2) (v : dist (critical (n+q) c) c ≤ T*L^2)
    (g : η ≤ ‖dyn c n‖) (r : R ≤ η/256) (w : z ∈ ball (0:ℂ) R) :
    ‖Rotor.zoom c (critical n c) q (L^2) z‖ ≤ 5*T := by
  let x := critical n c + ((L^2:ℝ):ℂ)*z
  have P := sq_pos_of_pos B.pos
  have A := (initial_inj B l).mono (ball_subset_ball (show L^2/4/16 ≤ L^2/4 by
    linarith only [P]))
  have F := koebe_quarter' ((iterate_entire c n).mono (subset_univ _)) A
  rw [← critical_eq,(state c c n).2.deriv] at F
  have Z : x ∈ ball (critical n c) (L^2/4/16*‖dyn c n‖/4) := by
    rw [mem_ball,dist_eq_norm,show x = _ from rfl,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg P.le]
    linarith only [mul_lt_mul_of_pos_left ((mem_ball_zero_iff.mp w).trans_le r) P,
      mul_le_mul_of_nonneg_left g P.le]
  obtain ⟨y,m,M⟩ := F Z
  have U := last_square B (by omega : 0 < n+q) b v (ball_subset_closedBall m)
  rw [Nat.add_comm,iterate_add_apply,M] at U
  rw [(zoom_point P q _ x c z rfl).1,div_le_iff₀ P]
  linarith only [U,u,dist_triangle_right ((quad c)^[q] x) (critical n c) c]

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
