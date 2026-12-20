module

public import MandelbrotArea.RimReturnPlaneMotionSpread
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
# A disk of univalence and an upper derivative bound for the lag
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
/-- A disk on which the entire return is univalent and omits zero. -/
public theorem univalent_lag (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ}, InfiniteReturns c →
      Shielded c k B → Revisit c k i j T η ε →
      InjOn ((quad c)^[j-i]) (ball (critical i c) (d*‖critical k c‖)) ∧
      d*‖deriv ((quad c)^[j-i]) (critical i c)‖ ≤ 4*T := by
  obtain ⟨A,h,F⟩ := FlightWindow.source b₀
  have P := one_pos.trans_le h
  have Q := one_pos.trans_le t
  let d := 1/16*η/(16*T*A)
  have p : 0 < d := by unfold d; positivity
  refine ⟨d,p,?_⟩
  intro c k i j ε s u z
  have Ω := F s u (norm_nonneg _)
  let S := ball (critical i c) (d*‖critical k c‖)
  have a (y : ℂ) (m : y ∈ S) :
      ∃ x ∈ ball c (‖critical k c‖^2/A), (quad c)^[i] x = y := by
    obtain ⟨x,g,E⟩ := lift_point t h (by norm_num : (0:ℝ) < 1/16) (by norm_num) Ω
      (z.first.le.trans z.last) z.strong z.bounded
      ((div_le_iff₀ Ω.pos).mpr (mem_ball.mp m).le)
    exact ⟨x,ball_subset_ball (mul_le_of_le_one_left Ω.clear.pos.le (by norm_num)) g,E⟩
  have E := z.first
  have I : InjOn ((quad c)^[j-i]) S := by
    intro x m y q g
    obtain ⟨w,w₀,rfl⟩ := a x m
    obtain ⟨v,v₀,rfl⟩ := a y q
    rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel E.le] at g
    exact congrArg _ (Ω.injective z.last w₀ v₀ g)
  refine ⟨I,?_⟩
  have W := z.next
  rw [Moment.point,norm_div,div_le_iff₀ Ω.pos] at W
  by_contra! X
  have y : 0 ∈ ball (((quad c)^[j-i]) (critical i c))
      (d*‖critical k c‖*‖deriv ((quad c)^[j-i]) (critical i c)‖/4) := by
    rw [mem_ball,dist_zero_left,critical_eq i,← iterate_add_apply,Nat.sub_add_cancel E.le,
      ← critical_eq,← critical_eq]
    linarith only [W,mul_lt_mul_of_pos_right X Ω.pos]
  obtain ⟨x,m,U⟩ := koebe_quarter' ((iterate_entire c _).mono (subset_univ _)) I y
  obtain ⟨w,w₀,rfl⟩ := a x m
  rw [← iterate_add_apply,Nat.sub_add_cancel E.le] at U
  exact Ω.clear.avoids _ z.last _ w₀ U

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
