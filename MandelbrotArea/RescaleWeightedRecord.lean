module

public import MandelbrotArea.RescaleNearbyGuided
public import MandelbrotArea.RescaleCompare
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Allowing a quadratic loss at returns farther from the critical point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

open Ramified.Landing.FullPull
open Gap
open MandelbrotArea.Univalent

/-- A more distant earlier return may have a smaller derivative, with
relaxation proportional to the square of the critical modulus ratio.
At the initial index the derivative still has an absolute bound. -/
@[expose] public def WeightedLow (c : ℂ) (A : ℝ) (n : ℕ) :=
  ∀ i ≤ n, dist (critical n c) c * ‖dyn c n‖ ≤
    A * max (dist (critical n c) c) (dist (critical i c) c) * ‖dyn c i‖

public lemma weighted_of_low (h : Low c A n) (a : 1 ≤ A) : WeightedLow c A n := by
  intro i d
  linarith only [mul_le_mul_of_nonneg_left (h i d) (dist_nonneg (x:=critical n c) (y:=c)),
    mul_le_mul_of_nonneg_right (le_max_left (dist (critical n c) c) (dist (critical i c) c))
      (mul_nonneg (zero_le_one.trans a) (norm_nonneg (dyn c i)))]

public lemma active_dist (s : NoShort c (n+1)) :
    0 < dist (critical (n+1) c) c := by
  rw [square_distance]
  apply sq_pos_of_pos
  by_contra! m
  have v := norm_eq_zero.mp (le_antisymm m (norm_nonneg _))
  have F := s.nonzero
  have U : ‖dyn c (n+1)‖ = 0 := by rw [critical_step,v,norm_zero];ring
  exact F (norm_eq_zero.mp U)

public lemma WeightedLow.nearby (h : WeightedLow c A (n+1))
    (s : NoShort c (n+1)) (p : 1 ≤ A) : NearbyLow c (100*A) (n+1) := by
  intro i d b
  apply le_of_mul_le_mul_left _ (active_dist s)
  have U := max_le (by linarith only [active_dist s] :
    dist (critical (n+1) c) c ≤ 100*dist (critical (n+1) c) c) b
  linarith only [h i d,mul_le_mul_of_nonneg_right U
    (mul_nonneg (zero_le_one.trans p) (norm_nonneg (dyn c i)))]

public lemma WeightedLow.product (h : WeightedLow c A (n+1)) (s : m ≤ n) (p : 1 ≤ A) :
    ‖critical n c‖^3 * ‖dyn c n‖ ≤
      A * (max ‖critical n c‖ ‖critical m c‖)^3 * ‖dyn c m‖ := by
  have t := h (m+1) (Nat.succ_le_succ s)
  rw [square_distance,square_distance,critical_step,critical_step] at t
  rcases le_total ‖critical n c‖ ‖critical m c‖ with v|v
  · rw [max_eq_right v]
    rw [max_eq_right (pow_le_pow_left₀ (norm_nonneg _) v 2)] at t
    linarith only [t]
  rw [max_eq_left v]
  rw [max_eq_left (pow_le_pow_left₀ (norm_nonneg _) v 2)] at t
  linarith only [t,mul_le_mul_of_nonneg_right v (show
    0 ≤ A * ‖critical n c‖^2 * ‖dyn c m‖ by positivity)]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
