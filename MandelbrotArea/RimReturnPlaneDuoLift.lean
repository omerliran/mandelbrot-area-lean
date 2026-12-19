module

public import MandelbrotArea.RimReturnPlaneDuoAdvance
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
# Lifting a complete disk one lag back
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- The same change of lag works on a disk of starting points. -/
public theorem lift_lag (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (s : Revisit c k i j T η ε) (v : 0 < ν) (n₀ : 16*ν ≤ 1)
    (q : 0 < α) (a : α ≤ 1) (y : (8*T+1)*α ≤ η/(16*T*A))
    (u : ε ≤ ν*α) (m : z ∈ ball c (ν*α*R)) :
    ∃ x ∈ ball c (ν*R), (quad c)^[i] x = (quad c)^[j] z := by
  have p := Ω.pos
  have b := Ω.clear.pos
  have d := one_pos.trans_le t
  have h := s.next
  rw [Moment.point,norm_div,Ω.final,div_le_iff₀ p] at h
  have o : ν*α ≤ ν := mul_le_of_le_one_right v.le a
  have w : 8*dist z c < R := by
    linarith only [b,mul_le_mul_of_nonneg_right o b.le,mem_ball.mp m,
      mul_le_mul_of_nonneg_right n₀ b.le]
  have F := (physical_growth ((iterate_entire c j).mono (subset_univ _))
    (Ω.injective s.last) w).1
  rw [← critical_eq,(state _ _ _).2.deriv] at F
  change dist ((quad c)^[j] z) (critical j c) ≤ 2*dist z c*‖dyn c j‖ at F
  apply lift_point t Ω.norm v n₀ Ω (s.first.le.trans s.last) s.strong s.bounded
  have H := s.gap.trans u
  rw [Moment.point,Moment.point,scale_dist,Ω.final,div_le_iff₀ p] at H
  rw [div_le_iff₀ p,mul_div_assoc]
  have U : R*‖dyn c j‖ ≤ 4*(T*r) :=
    (Ω.clear.slope s.last).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  apply (dist_triangle _ (critical j c) _).trans
  linarith only [F,H,mul_le_mul_of_nonneg_right (mem_ball.mp m).le (norm_nonneg (dyn c j)),
    mul_le_mul_of_nonneg_left U (mul_pos v q).le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y v.le) p.le]

public lemma reduce_lag (l : i ≤ j) (h : j ≤ n) (a : (quad c)^[i] x = (quad c)^[j] z) :
    (quad c)^[n] z = (quad c)^[n-(j-i)] x := by
  rw [show n-(j-i) = n-j+i by omega,iterate_add_apply,a,← iterate_add_apply,
    Nat.sub_add_cancel h]

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
