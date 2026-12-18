module

public import MandelbrotArea.PushPeakFind
public import MandelbrotArea.RealJets
public import MandelbrotArea.RealCoverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A Chebyshev polynomial isolating one endpoint of a gapped interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence Renorm.RealBounds
open Polynomial.Chebyshev

namespace Interval
variable {d : ℝ}

@[expose] public def edge (B : ℝ) := Real.cosh (Real.log (1+B))
@[expose] public def testValue (k : ℕ) (z : ℂ) := (T ℂ k).eval z

public lemma limits (p : 0 < B) (l : B ≤ 2) :
    1 ≤ edge B ∧ edge B ≤ 2 ∧ 2*edge B ≤ 2+B^2 := by
  have v : 0 < 1+B := by linarith
  refine ⟨Real.one_le_cosh _,?_,?_⟩
  · rw [edge,Real.cosh_log v]
    linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1+B)]
  rw [edge,Real.cosh_log v]
  field_simp
  linarith [show 0 ≤ B^3 by positivity]

public lemma edge_value (p : 0 < B) (k : ℕ) :
    1 ≤ ‖testValue k (edge B)‖ ∧ (1+B)^k ≤ 2 * ‖testValue k (edge B)‖ := by
  rw [testValue,← complex_ofReal_eval_T,Complex.norm_real,Real.norm_eq_abs,edge,T_real_cosh,
    abs_of_pos (Real.cosh_pos _)]
  refine ⟨Real.one_le_cosh _,?_⟩
  push_cast
  rw [Real.cosh_eq,Real.exp_nat_mul,Real.exp_log (by positivity : 0 < 1+B)]
  linarith [Real.exp_pos (-((k:ℝ)*Real.log (1+B)))]

public lemma inside (p : 0 < B) (l : B ≤ 2) (k : ℕ)
    (q : B ≤ |d|) (y : |d| ≤ 2) : ‖testValue k ((edge B : ℂ)-(d:ℂ)^2/2)‖ ≤ 1 := by
  have t : |edge B - d^2/2| ≤ 1 := by
    rw [abs_le]
    obtain ⟨a,b,w⟩ := limits p l
    have j := pow_le_pow_left₀ p.le q 2
    have v := pow_le_pow_left₀ (abs_nonneg _) y 2
    rw [sq_abs] at j v
    constructor <;> linarith
  rw [testValue,show (edge B:ℂ)-(d:ℂ)^2/2 = ((edge B-d^2/2:ℝ):ℂ) by push_cast;rfl,
    ← complex_ofReal_eval_T,Complex.norm_real,Real.norm_eq_abs]
  exact abs_eval_T_real_le_one _ t

public lemma cost (t : ‖z‖ ≤ 5) (k : ℕ) : ‖testValue k z‖ ≤ 11^k := by
  unfold testValue
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using t.trans (by norm_num : (5:ℝ) ≤ 11)
  | more k u v =>
    push_cast at *
    rw [T_add_two,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_ofNat]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_two]
    have a := mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2))
      v (norm_nonneg _) (by norm_num)
    rw [pow_succ,pow_succ] at *
    linarith [show (0:ℝ) ≤ 11^k by positivity]

end Interval

end
end MandelbrotArea.Periods.Pushforward
