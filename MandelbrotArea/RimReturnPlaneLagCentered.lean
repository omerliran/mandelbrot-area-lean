module

public import MandelbrotArea.RimReturnPlaneLagImage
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
# Disks and derivatives of powers in centered coordinates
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

/-- Use the entry derivative and extra clearance to get a
positive radius for a prescribed number of laps. -/
public lemma initial_disk (s : InfiniteReturns c) (u : i ≤ k) (a : 0 < A) (t : 0 < T)
    (h : ClearDisk c (k+n) (‖critical k c‖^2/A))
    (e : η ≤ ‖dyn c (i+1)‖) (v : ‖Moment.point c k i‖ ≤ T) :
    InjOn ((quad c)^[n]) (ball (critical i c) (‖critical k c‖*(η/(8*T*A)))) := by
  have H := Revisit.branch (i:=i) (j:=i+n) (by omega)
    (h.injective (by omega)) (h.injective (by omega))
  rw [Nat.add_sub_cancel_left] at H
  apply H.mono
  apply ball_subset_ball
  have P := norm_pos_iff.mpr (s.no_center k)
  rw [Moment.point,norm_div,div_le_iff₀ P] at v
  rw [Rescaling.critical_step] at e
  have D := e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
  field_simp
  linarith only [D]

public lemma advance (s : InfiniteReturns c) (i j k m : ℕ) (z : ℂ) :
    (Revisit.lagMap c k i j)^[m] z =
      ((quad c)^[m*(j-i)] (critical i c + critical k c*z)-critical i c)/critical k c := by
  induction m with
  | zero => simp [mul_div_cancel_left₀ _ (s.no_center k)]
  | succ m ih =>
    rw [iterate_succ_apply',ih,Revisit.lag_step s,Nat.succ_mul,add_comm (m*(j-i)),
      iterate_add_apply]

public lemma base (s : InfiniteReturns c) (i j k m : ℕ) :
    (Revisit.lagMap c k i j)^[m] 0 =
    Moment.point c k (i+m*(j-i)) - Moment.point c k i := by
  rw [advance s,mul_zero,add_zero,critical_eq i,← iterate_add_apply,
    add_comm (m*(j-i)),← critical_eq,← critical_eq i,sub_div,Moment.point,Moment.point]

public lemma slope (s : InfiniteReturns c) (i j k m : ℕ) :
    deriv ((Revisit.lagMap c k i j)^[m]) 0 =
    deriv ((quad c)^[m*(j-i)]) (critical i c) := by
  let F := (quad c)^[m*(j-i)]
  let P (z : ℂ) := critical i c + critical k c*z
  have H : HasDerivAt P (critical k c) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (critical k c)).const_add
      (critical i c))
  have Y : HasDerivAt F (deriv F (P 0)) (P 0) :=
    (iterate_entire c _ _ (mem_univ _)).differentiableAt.hasDerivAt
  have m₀ := ((((Y.comp 0 H).sub_const (critical i c)).div_const (critical k c))).deriv
  rw [mul_div_cancel_right₀ _ (s.no_center k),show P 0 = critical i c by simp [P]] at m₀
  rw [funext (advance s i j k m)]
  exact m₀

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
