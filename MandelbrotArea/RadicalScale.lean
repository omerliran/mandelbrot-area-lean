module

public import MandelbrotArea.RadicalContinue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Normalizing the parameter by the reciprocal of its positive fixed point
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def β (t : ℝ) := (1+√(1-4*t))/2
@[expose] public def coord (t : ℝ) := (β t)⁻¹
@[expose] public def par (s : ℝ) := (s-1)/s^2

public lemma one_le_beta (e : t ≤ 0) : 1 ≤ β t := by
  have r := Real.sqrt_le_sqrt (by linarith : 1 ≤ 1-4*t)
  rw [Real.sqrt_one] at r
  unfold β
  linarith

public lemma beta_pos (e : t ≤ 0) : 0 < β t := zero_lt_one.trans_le (one_le_beta e)
public lemma coord_pos (e : t ≤ 0) : 0 < coord t := inv_pos.mpr (beta_pos e)
public lemma coord_le (e : t ≤ 0) : coord t ≤ 1 := inv_le_one_of_one_le₀ (one_le_beta e)

public lemma beta_eq (e : t ≤ 0) : β t ^ 2 + t = β t := by
  unfold β
  nlinarith [Real.sq_sqrt (show 0 ≤ 1-4*t by linarith)]

public lemma par_coord (e : t ≤ 0) : par (coord t) = t := by
  have l := beta_pos e
  rw [par,coord]
  field_simp
  linarith [beta_eq e]

public lemma par_sub (h : 0 < s) (l : 0 < u) :
    par u - par s = (1-s/u)*(1+s/u-s)/s^2 := by
  unfold par
  field_simp
  ring

public lemma par_inc (h : 0 < s) (p : s < u) (l : u ≤ 1) : par s < par u := by
  have a := h.trans p
  have g := div_lt_one a |>.mpr p
  have e : s ≤ s/u := (le_div_iff₀ a).mpr (mul_le_of_le_one_right h.le l)
  rw [← sub_pos,par_sub h a]
  exact div_pos (mul_pos (sub_pos.mpr g) (by linarith)) (by positivity)

public lemma coord_inc (p : t < a) (u : a ≤ 0) : coord t < coord a := by
  have b := p.trans_le u
  rw [coord,coord,inv_lt_inv₀ (beta_pos b.le) (beta_pos u)]
  have m := Real.sqrt_lt_sqrt (show 0 ≤ 1-4*a by linarith)
    (show 1-4*a < 1-4*t by linarith)
  unfold β
  linarith

public lemma before (e : a ≤ 0) (h : 0 < s) (b : s < coord a) : par s < a :=
  (par_inc h b (coord_le e)).trans_eq (par_coord e)

public lemma coord_factor (e : a ≤ 0) (p : s < u) :
    1 + s / coord a - s ≤ 1 + u / coord a - u := by
  rw [coord,div_inv_eq_mul,div_inv_eq_mul]
  nlinarith [one_le_beta e]

end Radical

end
end MandelbrotArea.Rigidity.Segment
