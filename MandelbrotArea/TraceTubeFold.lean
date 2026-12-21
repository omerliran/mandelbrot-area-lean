module

public import MandelbrotArea.TraceTubeInjective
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A tube admits only one possible merging step along any orbit
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

/-- An opposite pair in the starting disk necessarily meets the
critical disk at the penultimate step of its first merger. -/
public lemma merge (u : m ≤ depth h)
    (p : Confined c x (depth h)) (q : Confined c y (depth h))
    (a : dist x z < radius h) (b : dist y z < radius h) (g : x ≠ y)
    (e : (quad c)^[m] x = (quad c)^[m] y) :
    ∃ i < m, (quad c)^[i] x = -(quad c)^[i] y ∧
      ‖(quad c)^[i] x‖ ≤ (scale h)^4096 ∧ ‖(quad c)^[i] y‖ ≤ (scale h)^4096 := by
  induction m with
  | zero => exact (g e).elim
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply',quad,quad,add_left_inj] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k|k
    · obtain ⟨i,l,w⟩ := ih (by omega) k
      exact ⟨i,by omega,w⟩
    have l : m ≤ depth h := by omega
    have D := (dist_triangle_right x y z).trans_lt (add_lt_add a b)
    have T := (propagation p q m l).trans_lt (mul_lt_mul_of_pos_left D
      (by positivity : 0 < (6:ℝ)^m))
    rw [dist_eq_norm,k,sub_eq_add_neg,← neg_add,norm_neg,← two_mul,norm_mul,
      Complex.norm_two] at T
    have P : (6:ℝ)^m ≤ (2^h:ℝ)^4096 := by
      refine (pow_le_pow_left₀ (by norm_num) (show (6:ℝ) ≤ 2^3 by norm_num) _).trans ?_
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by unfold depth at l;omega)
    have r : 6^m * radius h ≤ (scale h)^4096 := by
      refine (mul_le_mul_of_nonneg_right P (pow_nonneg (scale_pos h).le 8192)).trans_eq ?_
      rw [show 8192 = 4096+4096 by decide,pow_add,← mul_assoc,scale,inv_pow,
        mul_inv_cancel₀ (by positivity),one_mul]
    refine ⟨m,by omega,k,?_⟩
    rw [k,norm_neg]
    constructor <;> linarith only [r,T]

public lemma unique_visit (u : 0 < h) (s : NoShort c (depth h)) (e : ‖c‖ ≤ 3)
    (l : i < depth h) (m : j < depth h)
    (a : ‖(quad c)^[i] z‖ ≤ (scale h)^4096)
    (b : ‖(quad c)^[j] z‖ ≤ (scale h)^4096) : i = j := by
  have P : 2*(6:ℝ)^(depth h)*(scale h)^4096 ≤ 1 := by
    rw [scale,inv_pow,← pow_mul,← div_eq_mul_inv,div_le_one (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 6) (show (6:ℝ) ≤ 2^3 by norm_num) _) (by norm_num)) ?_
    rw [← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by unfold depth; omega)
  have p := pow_pos (scale_pos h) 4096
  have H := Backward.quiet s (by norm_num : (4:ℝ) ≤ 6) (by linarith only [e]) p P
  exact spacing H (by omega) l.le m.le (by linarith only [a,p]) (by linarith only [b,p])
    ((Nat.div_eq_of_lt l).trans (Nat.div_eq_of_lt m).symm)
end Tube

end
end MandelbrotArea.Periods.Backward
