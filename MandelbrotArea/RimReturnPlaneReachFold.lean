module

public import MandelbrotArea.RimReturnPlaneReachOrigin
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
# Every prefix position appears before the second visit in the limit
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
namespace Reach

open Duo

/-- Under a strong collision, every visit in the full prefix already has a
representative by the second visit, with uniformly small relative error. -/
public theorem fold (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (q : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {i j k n : ℕ}, InfiniteReturns c →
      Shielded c k B → Revisit c k i j T η ε → n ≤ k →
      ∃ w ≤ j, dist (Moment.point c k n) (Moment.point c k w) ≤
        d*‖Moment.point c k n‖ := by
  obtain ⟨A,a,H⟩ := FlightWindow.source b
  obtain ⟨h,N,p,F⟩ := Revisit.fixed_spacing b t e
  have T₀ := one_pos.trans_le t
  have A₀ := one_pos.trans_le a
  let u := η/(16*T*A)
  have r : 0 < u := by unfold u; positivity
  let L := 1+8*T/u
  have M : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have v := one_pos.trans_le M
  let ε := min h (min 1 d*u/(16*L^N))
  have E : 0 < ε := by unfold ε; positivity
  refine ⟨ε,E,?_⟩
  intro c i j k n s g z lm
  by_cases l : n ≤ j
  · exact ⟨n,l,by rw [dist_self]; positivity⟩
  have J := F s g z E (min_le_left _ _)
  obtain ⟨w,m,l₁,l₂,l₃,l₄⟩ := Revisit.indices z.first.le (le_refl j)
    (lt_of_not_ge l) (show n ≤ j+N*(j-i) by have := z.first;omega)
  have y : 16*(L^m*ε) ≤ min 1 d*u := by
    have U : ε ≤ min 1 d*u/(16*L^N) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at U
    rw [mul_comm ε,mul_assoc] at U
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ M l₃) E.le) (by norm_num : (0:ℝ) ≤ 16)).trans U
  have y₀ : 16*(L^m*ε) ≤ u := y.trans (mul_le_of_le_one_left r.le (min_le_left _ _))
  have y₁ : 16*(L^m*ε/u) ≤ min 1 d := by
    rwa [← mul_div_assoc,div_le_iff₀ r]
  have P := Revisit.shifted (H s g (norm_nonneg _)) t r le_rfl z E y₀ l₁ (l₂.trans z.last)
  rw [← l₄] at P
  have S : ‖Moment.point c k w‖ ≤ 2*‖Moment.point c k n‖ := by
    have I := dist_triangle (Moment.point c k w) (Moment.point c k n) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (Moment.point c k w)] at I
    have Z := mul_le_mul_of_nonneg_right (y₁.trans (min_le_left _ _))
      (norm_nonneg (Moment.point c k w))
    linarith only [P,I,Z]
  refine ⟨w,l₂,P.trans ?_⟩
  have D := mul_le_mul_of_nonneg_left S (by positivity : 0 ≤ 8*(L^m*ε/u))
  linarith only [D,mul_le_mul_of_nonneg_right (y₁.trans (min_le_right _ _))
    (norm_nonneg (Moment.point c k n))]

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
