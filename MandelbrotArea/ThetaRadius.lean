module

public import MandelbrotArea.ThetaLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact radius and absolute convergence on the circle

Inside the disk, comparison with the positive endpoint suffices.
Outside it, Bernoulli's inequality would make the first moment
summable.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm PolynomialGrid

variable {q : ℂ}

public lemma mass_series (q : ℂ) {z : ℂ} :
    HasSum (term P q) z ↔ HasSum (fun n ↦ (multiplex grids n:ℂ) * q^(n+1)) z :=
  series (multiplex_term programs) (room _) q

public theorem inside (u : ‖q‖ ≤ 1/4) : Summable (term P q) := by
  apply at_quarter.summable.norm.of_norm_bounded
  intro x
  simp only [term,norm_pow,norm_div,norm_one,Complex.norm_ofNat]
  exact pow_le_pow_left₀ (norm_nonneg _) u _

public lemma outside (u : 1/4 < ‖q‖) : ¬Summable (term P q) := by
  intro h
  have s := ((mass_series q).mp h.hasSum).summable.norm
  have p : 0 < 4*‖q‖-1 := by linarith
  apply slow
  refine (s.div_const (4*‖q‖-1)).of_nonneg_of_le
    (fun n ↦ by unfold momentCost jump; positivity) ?_
  intro n
  have a := one_add_mul_sub_le_pow (show -1 ≤ 4*‖q‖ by linarith) (n+1)
  have b : (n:ℝ)*(4*‖q‖-1) ≤ 4^(n+1)*‖q‖^(n+1) := by
    rw [← mul_pow]
    push_cast at a
    linarith
  simp only [norm_mul,Complex.norm_natCast,norm_pow,momentCost,jump,pow_one]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (multiplex grids n))]

public theorem radius (q : ℂ) : Summable (term P q) ↔ ‖q‖ ≤ 1/4 :=
  ⟨fun h ↦ le_of_not_gt fun r ↦ outside r h,inside⟩

public theorem circle (w : ℂ) (u : ‖w‖ = 1) :
    HasSum (fun x ↦ ‖term P (w/4) x‖) (16 - 4*MeasureTheory.volume.real Periods.exceptional) := by
  apply Complex.hasSum_ofReal.mp
  push_cast
  apply at_quarter.congr_fun
  intro x
  simp only [term,norm_pow,norm_div,u,Complex.norm_ofNat]
  push_cast
  rfl

end
end MandelbrotArea.LatticeTheta
