module

public import MandelbrotArea.RadialSumPackingGrid
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# Spacing and displacement for radial samples
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

/-- Disk coordinate at continuous positive time. -/
@[expose] public def node (w : ℂ) (t : ℝ) : ℂ := (Real.exp (-t):ℂ)*w

public lemma amplitude (u : ‖w‖ = 1) (t : ℝ) : ‖node w t‖ = Real.exp (-t) :=
  radial_norm u t

public lemma exp_range (p : 0 ≤ t) (q : t ≤ 1/2) :
    t/2 ≤ 1-Real.exp (-t) ∧ 1-Real.exp (-t) ≤ t := by
  refine ⟨?_,by linarith [Real.add_one_le_exp (-t)]⟩
  rw [Real.exp_neg,le_sub_comm,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t)
    (by linarith : 0 ≤ 1-t/2)]

public lemma exp_increment (p : 0 ≤ s) (q : s ≤ t) (a : t ≤ 1/2) :
    (t-s)/4 ≤ Real.exp (-s)-Real.exp (-t) ∧ Real.exp (-s)-Real.exp (-t) ≤ t-s := by
  have e : Real.exp (-s)-Real.exp (-t) = Real.exp (-s)*(1-Real.exp (-(t-s))) := by
    rw [mul_sub,mul_one,← Real.exp_add,show -s + -(t-s) = -t by ring]
  obtain ⟨l,r⟩ := exp_range (sub_nonneg.mpr q) (by linarith)
  have h : 1/2 ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  rw [e]
  constructor
  · nlinarith [mul_le_mul h l (by linarith) (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (by linarith)
    (Real.exp_le_one_iff.mpr (by linarith))).trans r

public lemma node_step (u : ‖w‖ = 1) (p : 0 ≤ t) (q : t ≤ 1/2) :
    dist (node w (t*ratio)) (node w t) ≤ t/256 := by
  have h := exp_increment (mul_nonneg p ratio_pos.le) (mul_le_of_le_one_right p ratio_small.le) q
  rw [dist_eq_norm,node,node,← sub_mul,norm_mul,u,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [mul_le_of_le_one_right p ratio_small.le])]
  nlinarith only [h.2,mul_le_mul_of_nonneg_left ratio_lower p]

end Packing

end
end MandelbrotArea.Periods.Renorm
