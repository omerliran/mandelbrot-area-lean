module

public import MandelbrotArea.RimReturnPlaneLagTailored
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
# No balanced returns at a prescribed nonresonant slope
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

/-- For a fixed inverse radius a strong collision of prescribed
infinite-order slope rules out every sufficiently accurate balanced
return near its starting point. -/
public theorem blocked_at (t : 1 ≤ T) (g : 0 < η) (v : a ≠ 0)
    (f : ∀ n : ℕ, 0 < n → a^n ≠ 1) (p : 0 < α) (o : α ≤ 1) :
    ∃ ε : ℝ, ∃ N : ℕ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ {c : ℂ} {k n q i m : ℕ} {L κ : ℝ},
      Base c k L → InfiniteReturns c → 0 < n → n ≤ k → 0 < q → n+q ≤ k+1 →
      dist (critical n c) c ≤ T*L^2 → dist (critical (n+q) c) c ≤ T*L^2 →
      η ≤ ‖dyn c n‖ → dist (critical (n+q) c) (critical n c) ≤ ε*L^2 →
      dist (mulAt c (critical n c) q) a ≤ ε →
      i ≤ n → N*i ≤ k+1 → Balanced c k i m L (T+1) κ ε α →
      dist (critical m c) (critical n c) ≤ ε*L^2 → False := by
  obtain ⟨d,r,H⟩ := incompatible t g p o v f
  obtain ⟨_,_,F⟩ := direction_at t g
  obtain ⟨θ,N,z,θ₀,W⟩ := F (T+1) d r
  let ε := min (θ*α) (d/(1+8*(T+1)))
  have h := one_pos.trans_le t
  have R : ε ≤ θ*α := min_le_left ..
  have P : 0 < ε := by unfold ε; positivity
  have M : ε*(1+8*(T+1)) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have E : ε ≤ d := by linarith only [M,P,mul_pos P h]
  refine ⟨ε,N,P,R.trans ((mul_le_of_le_one_right z.le o).trans θ₀),?_⟩
  intro c k n q i m L κ B s n₀ n₁ j₀ j₁ X Y A D Q u l Z I
  have J := Z.stop
  have V := W p o B s (J.le.trans u) n₁ n₀ X A (Z.mono R) (by
    rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans l)
  have C := mul_le_mul_of_nonneg_right E (sq_nonneg L)
  refine H B s n₀ n₁ j₀ j₁ X Y A (D.trans C) (Q.trans E)
    (Nat.sub_pos_of_lt J) (by omega : i-m ≤ k+1) ?_ Z.inverse (I.trans C) ?_ V.1.le
  · rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel J.le,critical_eq]
  have U := Z.move.trans (mul_le_mul (mul_le_mul_of_nonneg_left Z.low
    (by norm_num : (0:ℝ) ≤ 8)) Z.point dist_nonneg (by positivity))
  linarith only [U,I,mul_le_mul_of_nonneg_right M (sq_nonneg L),
    dist_triangle_left (critical i c) (critical n c) (critical m c),
    dist_comm (critical n c) (critical m c),dist_comm (critical i c) (critical m c)]

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
