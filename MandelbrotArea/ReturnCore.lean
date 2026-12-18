module

public import MandelbrotArea.ReturnShape
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Location of the two inputs of a doubled return

On the smaller interval, the old return is positive and close to
its critical value. Its square lies to the right of the entire
smaller interval. These comparisons include both endpoints.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

namespace Shape

variable {j : ℕ} {t u : ℝ} (d : Shape j t) (r : Ratio j t)
include d r

omit d in
public lemma short : p (j+1) t ^2 ≤ (42/100)^2 * p j t ^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ r.nn r.bound _

public lemma sub : segment (j+1) t ⊆ segment j t :=
  Icc_subset_Icc_right (pow_le_pow_left₀ r.nn (r.bound.trans
    (by linarith [d.pos])) 2)

public lemma location (l : u ∈ segment (j+1) t) :
    27/40*p j t ≤ G j t u ∧ G j t u ≤ p j t := by
  refine ⟨?_,d.G_anti start (d.sub r l) l.1⟩
  have a := mul_le_mul_of_nonneg_left (l.2.trans (short r)) (d.slope _ start).le
  have b := mul_le_mul_of_nonneg_right (d.m0 r).2 d.pos.le
  linarith [d.tangent (d.sub r l),d.pos]

public lemma inside (l : u ∈ segment (j+1) t) : 0 < G j t u :=
  (mul_pos (by norm_num) d.pos).trans_le (d.location r l).1

public lemma lands (l : u ∈ segment (j+1) t) : G j t u ^2 ∈ segment j t :=
  ⟨sq_nonneg _,pow_le_pow_left₀ (d.inside r l).le (d.location r l).2 2⟩

public lemma separation (l : u ∈ segment (j+1) t) : p (j+1) t ^2 < G j t u ^2 :=
  pow_lt_pow_left₀ (show p (j+1) t < G j t u by
    linarith [r.bound,(d.location r l).1,d.pos]) r.nn (by decide)

public lemma slope_inner (l : u ∈ segment (j+1) t) :
    9/10 ≤ p j t * m j t u ∧ p j t * m j t u ≤ 183/100 := by
  have b := d.sub r l
  refine ⟨?_,(mul_le_mul_of_nonneg_left (d.m_anti start b b.1) d.pos.le).trans (d.m0 r).2⟩
  apply (mul_le_mul_iff_left₀ d.pos).mp
  have a := mul_le_mul_of_nonneg_left (l.2.trans (short r)) (d.slope _ start).le
  have v := mul_le_mul_of_nonneg_right (d.m0 r).1 d.pos.le
  linarith [d.m_lower b,d.pos]

public lemma cancellation (l : u ∈ segment (j+1) t) : 1 ≤ 2*G j t u*m j t u := by
  have a := mul_le_mul_of_nonneg_right (d.location r l).1 (d.slope _ (d.sub r l)).le
  linarith [(d.slope_inner r l).1]

public lemma outer (l : u ∈ segment (j+1) t) :
    G j t u * m j t (G j t u ^ 2) ≤ p j t * m j t (p j t ^ 2) :=
  d.radius_mono ⟨(d.inside r l).le,(d.location r l).2⟩ (right_mem_Icc.mpr d.pos.le)
    (d.location r l).2

public lemma quotient_mono :
    MonotoneOn (fun x ↦ m j t x/G j t x) (segment (j+1) t) := by
  apply rise
  intro x hx
  have l := d.inside r hx
  refine ⟨_,(m_space j t x).fun_div (G_space j t x) l.ne',
    div_nonneg ?_ (sq_nonneg _)⟩
  have q := d.sub r hx
  have z : e j t x * G j t x ≤ m j t x^2 := by
    apply (mul_le_mul_iff_left₀ d.pos).mp
    linarith [mul_le_mul_of_nonneg_right (d.location r hx).2
      (mul_nonneg (d.convex _ q) d.pos.le),d.curve _ q,
      mul_le_mul_of_nonneg_right (d.slope_inner r hx).1 (d.slope _ q).le,d.slope _ q]
  linarith

end Shape

end
end MandelbrotArea.Periods.Doubling
