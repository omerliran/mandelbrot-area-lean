module

public import MandelbrotArea.InvertedSheet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Approaching a boundary mark with a free step size
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public lemma nearer (l : ‖v‖ < 1) (q : 0 ≤ s) (p : 0 ≤ t) (b : t < 1)
    (e : 1-t = s*(1-‖v‖)) : ‖mobius v (v*(t:ℂ))‖ ≤ s := by
  have y : ‖v*(t:ℂ)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p]
    exact (mul_le_of_le_one_right (norm_nonneg v) b.le).trans_lt l
  rw [mobius_def,norm_div]
  have a := norm_sub_norm_le (1:ℂ) (conj v*(v*(t:ℂ)))
  rw [norm_one,norm_mul,Complex.norm_conj] at a
  have d : 1-‖v‖ ≤ ‖1-conj v*(v*(t:ℂ))‖ := by
    linarith [mul_le_of_le_one_right (norm_nonneg v) y.le]
  rw [div_le_iff₀ (by linarith),show v-v*(t:ℂ) = v*((1-t:ℝ):ℂ) by push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left (by linarith) l.le).trans (e.le.trans
    (mul_le_mul_of_nonneg_left d q))

public lemma Sheet.approach (h : Sheet f) (l : ‖v‖ < 1) (q : 0 ≤ s) (a : s ≤ 1/2)
    (p : 0 ≤ t) (b : t < 1) (e : 1-t = s*(1-‖v‖)) :
    dist (f (v*t)) (f v) ≤ 8*s*(1-‖v‖)*‖deriv f v‖ := by
  let z := mobius v (v*t)
  have u : ‖z‖ ≤ s := nearer l q p b e
  have o := h.shifted l
  have w := growth o.ana o.inj (show ‖z‖ < 1 by linarith)
  have m : ‖v*(t:ℂ)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p]
    exact (mul_le_of_le_one_right (norm_nonneg v) b.le).trans_lt l
  rw [comp_apply,comp_apply,mobius_zero,show mobius v z = v*t from mobius_mobius l m,
    ← dist_eq_norm] at w
  have j : (1:ℝ)/4 ≤ (1-‖z‖)^2 := by nlinarith
  rw [le_div_iff₀ (by linarith : 0 < (1-‖z‖)^2)] at w
  have k := mul_le_mul_of_nonneg_left u (norm_nonneg (deriv (f ∘ mobius v) 0))
  rw [h.moved_deriv l] at k w
  linarith only [k,w,mul_le_mul_of_nonneg_left j (dist_nonneg (x:=f (v*t)) (y:=f v)),
    mul_nonneg (sq_nonneg (1-‖v‖)) (mul_nonneg q (norm_nonneg (deriv f v)))]

end
end MandelbrotArea.Univalent
