module

public import MandelbrotArea.RecordSign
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
# Intervals on which every noncentral factor expands by two
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

public lemma expanded (v : 1 ≤ |mark q (j+1) t|) :
    |forward q t j| ≤ |forward q t (j+1)| - |forward q t j| := by
  simp only [forward,D,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [mul_le_mul_of_nonneg_right v (abs_nonneg (D q j t))]

public lemma left_expansion (p : l ≤ i)
    (e : ∀ j, l ≤ j → j < i → 1 ≤ |mark q (j+1) t|) :
    0 ≤ total (forward q t) l (i+1) * forward q t i :=
  sign_of_left p ((tail_control (V := fun j ↦ |forward q t j|) p
    (fun j a b ↦ expanded (e j a b))).trans (sub_le_self _ (abs_nonneg _)))

public lemma reverse_value (h : Shadow t q z) (s : j < q-1) :
    |mark q (j+1) t| * |reverse q t j| = (2 * |D q (j+1) t|)⁻¹ := by
  have e := mark_ne h s
  have g := D_ne h (by omega : j < q)
  simp only [reverse,D,abs_div,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have a := abs_pos.mpr e
  have b := abs_pos.mpr g
  field_simp

public lemma reverse_step (h : Shadow t q z) (s : j < q-1)
    (u : |mark q (i+1) t| ≤ |mark q (j+1) t|) (v : 1 ≤ |mark q (j+1) t|) :
    |mark q (i+1) t| * |reverse q t j| ≤
      (2*|D q j t|)⁻¹ - (2*|D q (j+1) t|)⁻¹ := by
  refine (mul_le_mul_of_nonneg_right u (abs_nonneg _)).trans ?_
  rw [reverse_value h s]
  have b := abs_pos.mpr (D_ne h (by omega : j < q))
  simp only [D,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have a : 0 < |mark q (j+1) t| := lt_of_lt_of_le zero_lt_one v
  field_simp
  linarith

public lemma right_expansion (h : Shadow t q z) (s : r < q) (d : i < r)
    (e : ∀ j, i < j → j < r →
      |mark q (i+1) t| ≤ |mark q (j+1) t| ∧ 1 ≤ |mark q (j+1) t|) :
    0 ≤ total (reverse q t) i r * reverse q t i := by
  have b := abs_pos.mpr (mark_ne h (by omega : i < q-1))
  apply sign_of_right d
  apply le_of_mul_le_mul_left _ b
  rw [reverse_value h (by omega),← abs_of_pos b,← abs_mul]
  let U := fun j ↦ |mark q (i+1) t| * reverse q t j
  let V := fun j ↦ -(2*|D q j t|)⁻¹
  have k : total U (i+1) r = |mark q (i+1) t| * total (reverse q t) (i+1) r :=
    (Finset.mul_sum _ _ _).symm
  rw [← k]
  refine (tail_control (V := V) d ?_).trans ?_
  · intro j a b
    obtain ⟨u,w⟩ := e j a b
    dsimp only [U,V]
    rw [abs_mul,abs_abs,neg_sub_neg]
    exact reverse_step h (by omega) u w
  · dsimp only [V]
    rw [neg_sub_neg]
    exact sub_le_self _ (by positivity)

end Records

end
end MandelbrotArea.Rigidity.Segment
