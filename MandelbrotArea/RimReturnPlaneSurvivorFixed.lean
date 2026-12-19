module

public import MandelbrotArea.RimReturnPlaneSurvivorInverse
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
# An inverse scale independent of both time and central avoidance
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


open Duo

public lemma priced {r t D₁ : ℝ} (p : 0 < α) (c : 0 < C) (b : D₁ ≤ C)
    (q : 0 ≤ r) (a : α*r ≤ t) : D₁*r^2 ≤ C/α^2*t^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) a 2) (by positivity : (0:ℝ) ≤ C/α^2))
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right b (sq_nonneg _)

/-- Comparison of the fixed normalized scale with the actual endpoint.
The lower bound on intermediate distances can be arbitrarily small. -/
public lemma setup (s : InfiniteReturns c) (p : 0 < α) (g : 10^103 ≤ C)
    (a : 1025*r ≤ ‖o‖) (b : 1025*r ≤ ρ)
    (h : ∀ i : ℕ, dist (Moment.point c k i) o ≤ ρ → After c k (C/α^2) i)
    (j : (quad c)^[n] z = y)
    (m : y ∈ closedBall (critical k c*o) (‖critical k c‖*r))
    (v : ∀ i < n, α*‖critical k c‖ ≤ ‖(quad c)^[i] z‖) :
    Segment c y z k n (C/α^2) (‖critical k c‖*r) := by
  have u := norm_pos_iff.mpr (s.no_center k)
  have I := mem_closedBall.mp m
  have y₀ : 0 < C := (by norm_num : (0:ℝ) < 10^103).trans_le g
  refine ⟨j,by positivity,?_,?_,?_⟩
  · have E := dist_triangle (critical k c*o) y 0
    rw [dist_zero_right,dist_zero_right,norm_mul,dist_comm (critical k c*o)] at E
    linarith only [E,I,mul_le_mul_of_nonneg_left a u.le]
  · intro i w
    exact priced p y₀ g (norm_nonneg _) (v i w)
  intro i q
  apply h
  rw [Moment.point,Plane.shifted (s.no_center _),div_le_iff₀ u]
  linarith only [mem_ball.mp q,I,dist_triangle (critical i c) y (critical k c*o),
    mul_le_mul_of_nonneg_left b u.le]

/-- The normalized lift radius works for every fixed central exclusion
scale. Only the threshold of sufficiently fine trials depends on that scale. -/
public theorem fixed [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (h : Fine l c κ₀ B T η)
    (g : o ∈ Reach.clear l c κ₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ α : ℝ, 0 < α → ∀ᶠ v in l,
      ∀ z : ℂ, ∀ n : ℕ, 0 < n →
        let u := critical (κ₀ v) c
        let y := (quad c)^[n] z
        y ∈ closedBall (u*o) (‖u‖*r) →
        (∀ i < n, α*‖u‖ ≤ ‖(quad c)^[i] z‖) →
        separate c y z n (‖u‖*r) →
        ∃ G, Lift c G y n (250*(‖u‖*r)) ∧ G y = z := by
  obtain ⟨ρ,p,F⟩ := h.after s b t e g
  obtain ⟨R,d,H⟩ := g
  let r := min R ρ/1025
  have P : 0 < r := by unfold r;positivity
  have E : 1025*r = min R ρ := by unfold r; ring
  have q : 1025*r ≤ ‖o‖ := E.le.trans ((min_le_left _ _).trans H.exists.choose_spec.1)
  refine ⟨r,P,?_⟩
  intro α a
  filter_upwards [F (10^103/α^2)] with v f z n n₀ u y m l w
  exact (setup s a le_rfl q (E.le.trans (min_le_right _ _)) f rfl m l).inverse
    (mul_pos (norm_pos_iff.mpr (s.no_center _)) P) n₀ w

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
