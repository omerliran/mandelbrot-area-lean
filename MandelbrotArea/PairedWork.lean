module

public import MandelbrotArea.PairedReal
public import MandelbrotArea.PreimageHeight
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
# An exact quadratic correction to the real endpoint derivative
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Distances
variable {x y X Y r s R S m p u M P U A B : ℝ} {j n : ℕ}

variable {w : ℂ}

/-- Signed quadratic correction for a displacement of the marks. -/
@[expose] public def squareSum (q n : ℕ) (a c : ℝ) :=
  ∑ j ∈ Finset.range n, D q j a * (mark q (j+1) a - mark q (j+1) c)^2

@[expose] public def correction (q : ℕ) (a c : ℝ) :=
  D q (q-1) a * squareSum q (q-1) a c

public lemma expand (h : Shadow a q z) (g : Shadow c q w) (l : n < q) :
    D q n a * (mark q n a - mark q n c - (a-c)*v q n a) = squareSum q n a c := by
  induction n with
  | zero => simp [mark,squareSum]
  | succ n ih =>
    have e := ih (by omega)
    rw [mark_step h (by omega : n < q-1),mark_step g (by omega : n < q-1),
      v_step h (by omega : n < q-1)] at e
    rw [squareSum,Finset.sum_range_succ,← squareSum,D]
    linear_combination e

public theorem endpoint_identity (h : Hit a q) (g : Shadow c q w) :
    (a-c) * deriv (height q) a =
      D q (q-1) a^2 * (mark q (q-1) c - c) + correction q a c := by
  have e := expand (at_center h) g (show q-1 < q by have := h.pos;omega)
  rw [start (at_center h) h.pos,Complex.ofReal_re] at e
  rw [← endpoint h,slope,correction]
  linear_combination D q (q-1) a * e

variable (row : Row c q)
include row

public theorem estimate
    (h : |D q (q-1) row.record.root| ≤ K * |D q (q-1) c|) :
    (row.record.root-c) * deriv (height q) row.record.root ≤
      128*K^2 + correction q row.record.root c := by
  obtain ⟨z,g,_⟩ := distinguished row
  rw [endpoint_identity row.record.hit g]
  apply add_le_add_left
  have d := profile_start row
  have u : 0 ≤ mark q (q-1) c - c := by rw [start g row.pos];exact (sub_pos.mpr (g.right row)).le
  have k := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_abs] at k
  unfold profile at d
  linarith only [mul_le_mul_of_nonneg_right k u,mul_le_mul_of_nonneg_left d (sq_nonneg K)]

public theorem score_bound (p : 1 ≤ K) (h : RadialBound q row.record.root c K)
    (b : correction q row.record.root c ≤ B) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ (2*(128*K^2+B))^2 := by
  obtain ⟨U,j,_,l⟩ := row.record.hit.component c
  refine ⟨U,j,l.trans_le (pow_le_pow_left₀ ?_ ?_ 2)⟩
  · rw [row.record.hit.slope.deriv]
    exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr row.record.leg.lt.le)
      row.record.hit.positive.le)
  linarith only [estimate row (end_bound row p h),b]

end Distances

end
end MandelbrotArea.Rigidity.Segment
