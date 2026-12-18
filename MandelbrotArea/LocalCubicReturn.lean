module

public import MandelbrotArea.LocalCubicDescent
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

/-!
# Cubic derivative bounds in units of a first return time
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

public lemma radius_pos (s : NoShort c (n+1)) : 0 < ‖critical n c‖ := by
  have p := norm_pos_iff.mpr s.nonzero
  rw [Rescaling.critical_step] at p
  by_contra! e
  rw [le_antisymm e (norm_nonneg _),mul_zero,zero_mul] at p
  exact lt_irrefl _ p

namespace Rate
variable {θ : ℝ}

/-- Let X_j = f^j(0). If the multiplier rate is at least θ and there is no visit |X_j| < 16|X_p| for
0 < j < m, then |(f^p)'(c)| ≥ θ^p (m/p)^3/4096. -/
public theorem returns (s : Safe c (n+1) θ) (u : 0 < m)
    (h : ∀ i : ℕ, i+1 < m → 16*‖critical n c‖ ≤ ‖critical i c‖) :
    ((m:ℝ)/(n+1))^3 ≤ 4096*speed c θ (n+1) := by
  have v : Prefix c m (‖critical n c‖^2) := by
    rintro (_|i) p j
    · omega
    rw [Gap.square_distance]
    linarith only [pow_le_pow_left₀ (by positivity) (h i j) 2]
  simpa only [share,Nat.cast_add,Nat.cast_one] using
    lower s v (sq_pos_of_pos (norm_pos_iff.mpr s.avoids)) u (Nat.succ_pos n) (Gap.square_distance c n).le

end Rate

/-- Let X_j = f^j(0). If there is no visit |X_j| < 16|X_p| for
0 < j < m, then |(f^p)'(c)| ≥ (m/p)^3/4096. -/
public theorem returns (s : NoShort c (n+1)) (u : 0 < m)
    (h : ∀ i : ℕ, i+1 < m → 16*‖critical n c‖ ≤ ‖critical i c‖) :
    ((m:ℝ)/(n+1))^3 ≤ 4096*‖dyn c (n+1)‖ := by
  simpa only [Rate.speed_one] using Rate.returns (Rate.safe_one s) u h

/-- In particular the radius factor of the earlier visit is absolute,
independent of how small a fraction of the orbit is requested. -/
public theorem early (s : NoShort c (n+1)) (u : 0 < m)
    (d : 4096*‖dyn c (n+1)‖ < ((m:ℝ)/(n+1))^3) :
    ∃ i : ℕ, i+1 < m ∧ ‖critical i c‖ < 16*‖critical n c‖ := by
  by_contra! h
  exact d.not_ge (returns s u h)

public theorem fraction (s : NoShort c (n+1)) (u : 0 < m)
    (d : 4096*(m:ℝ)^3*‖dyn c (n+1)‖ < 1) :
    ∃ i : ℕ, m*(i+1) < n+1 ∧ ‖critical i c‖ < 16*‖critical n c‖ := by
  classical
  have t : ∃ i : ℕ, ‖critical i c‖ < 16*‖critical n c‖ :=
    ⟨n,by linarith only [radius_pos s]⟩
  let j := Nat.find t
  refine ⟨j,?_,Nat.find_spec t⟩
  have V := returns (m:=j+1) s (Nat.succ_pos _)
    (fun i e ↦ le_of_not_gt (Nat.find_min t (show i < j by omega)))
  by_contra! h
  have W : 1 ≤ ((↑(j+1:ℕ):ℝ)/(n+1))*(m:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast h
  have G := one_le_pow₀ W (n:=3)
  rw [mul_pow] at G
  linarith only [G,d,mul_le_mul_of_nonneg_right V (show 0 ≤ (m:ℝ)^3 by positivity)]

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
