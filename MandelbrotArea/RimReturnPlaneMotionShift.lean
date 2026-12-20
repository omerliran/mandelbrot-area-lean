module

public import MandelbrotArea.RimReturnPlaneMotionRatio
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
# Moving a pair of marked orbit positions by Schwarz's lemma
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

/-- Relative positions are uniformly continuous at the base parameter
in units of the radius of a center-free disk. -/
public theorem ratio_shift (b₀ : 1 ≤ B) (t : 1 ≤ T) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c x : ℂ} {k i j : ℕ} {R : ℝ}, InfiniteReturns c →
      Shielded c k B → i ≤ k → j ≤ k → ‖Moment.point c k j‖ ≤ T →
      0 < R → Schottky.clear c R (k+1) → dist x c ≤ R/2 →
      dist (critical j x/critical i x) (critical j c/critical i c) ≤ L * (dist x c/R) := by
  let U := ratioBound 7 (T^2*B) * Span.thickness 7 + 1
  have Y := one_pos.trans_le (ratio_one (by norm_num : (1:ℝ) ≤ 7)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b₀))
  have P := Span.thickness_pos (by norm_num : (1:ℝ) ≤ 7)
  have l : 0 < U := by unfold U; positivity
  refine ⟨4*U,by positivity,?_⟩
  intro c x k i j R s h m n g p w q
  let F (z : ℂ) := critical j z/critical i z
  have A : AnalyticOnNhd ℂ F (ball c (3*R/4)) :=
    (ratio_analytic w m j).mono (ball_subset_ball (by linarith only [p]))
  have V (z) (d : z ∈ ball c (3*R/4)) : ‖F z‖ ≤ U :=
    ratio_bound s b₀ t h m n g p w (show 0 < R/8 by positivity)
      (show 7*R/8+R/8 ≤ R by linarith) (by norm_num) (by linarith only [p])
      (by linarith only [mem_ball.mp d])
  have Q : MapsTo F (ball c (3*R/4)) (closedBall (F c) (2*U)) := by
    intro z d
    apply mem_closedBall.mpr
    apply (dist_le_norm_add_norm _ _).trans
    linarith only [V z d,V c (mem_ball_self (by positivity))]
  have J : x ∈ ball c (3*R/4) := mem_ball.mpr (by linarith only [q,p])
  apply (Complex.dist_le_div_mul_dist_of_mapsTo_ball A.differentiableOn Q J).trans
  field_simp
  linarith only [dist_nonneg (x:=x) (y:=c)]

public lemma ratio_base (Ω : Source c k r R A B δ) (z : Revisit c k i j T η ε) :
    dist (critical j c / critical i c) 1 ≤ A*ε := by
  have p := Ω.pos
  have P := norm_pos_iff.mpr (Ω.returns.no_center i)
  have G := z.gap
  rw [Moment.point,Moment.point,scale_dist,Ω.final,div_le_iff₀ p] at G
  have e₀ := dist_nonneg.trans z.gap
  have W := mul_le_mul_of_nonneg_left (Ω.earlier i (z.first.le.trans z.last)) e₀
  have F := scale_dist (critical i c) (critical j c) (critical i c)
  rw [div_self (Ω.returns.no_center _)] at F
  rw [F,div_le_iff₀ P]
  linarith only [G,W]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
