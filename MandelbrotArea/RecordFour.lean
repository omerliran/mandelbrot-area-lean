module

public import MandelbrotArea.RecordParameter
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
# A real trapping interval through the fourth iterate
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

variable {b s x y : ℝ}

public lemma four_bounds (h : (5:ℝ)/4 ≤ s) (v : s ≤ 11/8) (e : b = s^2-s) :
    5/16 ≤ b ∧ b ≤ 129/250 ∧ -(3/20) < (s-b^2)^2-s := by
  have l : 5/16 ≤ b := by nlinarith
  have r : b ≤ 33/64 := by nlinarith
  refine ⟨l,by linarith,?_⟩
  have f : 13/8*(11/8-s) ≤ 33/64-b := by nlinarith
  have d : 11/8-s ≤ (33/64)^2 - b^2 := by
    nlinarith only [f,v,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr r)]
  nlinarith only [d,v]

public lemma two_bounds (h : (5:ℝ)/4 ≤ s) (v : s ≤ 11/8) (e : b = s^2-s)
    (d : |x| ≤ 3/20) (f : y = (x^2-s)^2-s) :
    0 < y ∧ y ≤ b ∧ b-y ≤ (11/4)*x^2 ∧ s-b^2 > 0 := by
  obtain ⟨j,k,_⟩ := four_bounds h v e
  have g : x^2 ≤ (3/20)^2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 3/20)];exact d)
  have u : b-y ≤ (11/4)*x^2 := by
    nlinarith only [e,f,sq_nonneg (x^2),mul_le_mul_of_nonneg_right v (sq_nonneg x)]
  refine ⟨by linarith,?_,u,by nlinarith⟩
  nlinarith only [e,f,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
    (show x^2-2*s ≤ 0 by linarith)]

public lemma gain_bound (h : (5:ℝ)/16 ≤ b) (k : b ≤ 129/250)
    (v : s ≤ 11/8) (u : b-y ≤ 99/1600) :
    b*(s-y^2) < 20/33 := by
  have e : s-y^2 ≤ 11/8-(b-99/1600)^2 := by nlinarith
  have f : b*(11/8-(b-99/1600)^2) ≤
      129/250*(11/8-(129/250-99/1600)^2) := by
    have d : 0 ≤ 11/8 - (b-99/1600)^2 -
      129/250*(129/250+b-2*99/1600) := by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr k) d]
  linarith only [f,mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ b)]

public lemma return_four (h : (5:ℝ)/4 ≤ s) (v : s ≤ 11/8) (e : b = s^2-s)
    (d : |x| ≤ 3/20) (f : y = (x^2-s)^2-s) :
    (s-b^2)^2-s ≤ (s-y^2)^2-s ∧
    (s-y^2)^2-s ≤ (s-b^2)^2-s + (20/3)*x^2 := by
  obtain ⟨j,k,_⟩ := four_bounds h v e
  obtain ⟨p,q,a,w⟩ := two_bounds h v e d f
  have g : x^2 ≤ (3/20)^2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 3/20)];exact d)
  have u : y^2 ≤ b^2 := by nlinarith
  have m := gain_bound j k v (by linarith : b-y ≤ 99/1600)
  have l : (b+y)*(2*s-y^2-b^2) ≤ 80/33 := by
    have o : 0 < 2*s-y^2-b^2 := by linarith
    have a := mul_le_mul (by linarith : b+y ≤ 2*b)
      (by linarith : 2*s-y^2-b^2 ≤ 2*(s-y^2)) o.le (by linarith)
    nlinarith only [a,m]
  constructor
  · exact sub_le_sub_right (pow_le_pow_left₀ w.le (sub_le_sub_left u _) _) _
  have i := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr q)
  linarith only [i,a]

end Records

end
end MandelbrotArea.Rigidity.Segment
