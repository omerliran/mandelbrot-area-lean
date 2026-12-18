module

public import MandelbrotArea.RimReturnEnergyCoverage
public import MandelbrotArea.RecordRight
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Scaled finite differences on a real inverse branch
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

open Records
variable {l r m : ℕ} {u : ℕ → ℝ}

/-- A real comparison point pulled through the indicated inverse
branches. Endpoints equal to zero are permitted. -/
public structure Chain (q : ℕ) (t : ℝ) (u : ℕ → ℝ) (l r : ℕ) : Prop where
  before : l ≤ r
  stop : r < q
  next : ∀ j, l ≤ j → j < r → u j = u (j+1)^2 + t
  side : ∀ j, l ≤ j → j < r → 0 ≤ mark q (j+1) t * u (j+1)

/-- The displacement multiplied by the signed spatial derivative. -/
@[expose] public def displacement (q : ℕ) (t : ℝ) (u : ℕ → ℝ) (j : ℕ) :=
  D q j t * (u j - mark q j t)

namespace Chain
variable (b : Chain q t u l r) (h : Shadow t q z)
include b h

public theorem step (a : l ≤ j) (e : j < r) :
    displacement q t u j =
      (1 + Records.reverse q t j * displacement q t u (j+1)) * displacement q t u (j+1) ∧
      1/2 ≤ 1 + Records.reverse q t j * displacement q t u (j+1) := by
  have p : j < q-1 := by have := b.stop;omega
  have d := D_ne h (show j < q by omega)
  have m := mark_ne h p
  rw [displacement,displacement,b.next j a e,mark_step h p,Records.reverse,D]
  constructor
  · field_simp
    ring
  rw [show D q j t / (2*mark q (j+1) t*D q j t)^2 *
        (2*mark q (j+1) t*D q j t * (u (j+1)-mark q (j+1) t)) =
        (u (j+1)*mark q (j+1) t/mark q (j+1) t^2-1)/2 by field_simp]
  have v := b.side j a e
  rw [mul_comm] at v
  linarith only [div_nonneg v (sq_nonneg (mark q (j+1) t))]

public theorem ratio (d : displacement q t u l ≠ 0) (a : l ≤ i) (e : i ≤ r) :
    0 < displacement q t u l / displacement q t u i := by
  induction i, a using Nat.le_induction with
  | base => rw [div_self d];exact one_pos
  | succ i v ih =>
    have m := ih (by omega)
    have k := b.step h v (by omega : i < r)
    have g : 0 < 1 + Records.reverse q t i * displacement q t u (i+1) :=
      lt_of_lt_of_le (by norm_num) k.2
    rw [k.1,div_mul_eq_div_div_swap] at m
    exact (div_pos_iff_of_pos_right g).mp m

public lemma regular (d : displacement q t u l ≠ 0) (a : l ≤ i) (e : i ≤ r) :
    displacement q t u i ≠ 0 := by
  intro v
  have k := b.ratio h d a e
  rw [v,div_zero] at k
  exact lt_irrefl _ k

omit b h in
private lemma algebra {a b c x : ℝ} (u : b ≠ 0) (v : c ≠ 0) (e : b = (1+x*c)*c) :
    a / b + a*x = a / c + (a / b)*(x*c)^2 := by
  field_simp
  linear_combination a*(x*c-1)*e

public theorem identity (d : displacement q t u l ≠ 0) (a : l ≤ i) (e : i ≤ r) :
    1 + displacement q t u l * total (Records.reverse q t) l i =
      displacement q t u l / displacement q t u i +
        ∑ j ∈ Finset.Ico l i, displacement q t u l / displacement q t u j *
          (Records.reverse q t j * displacement q t u (j+1))^2 := by
  induction i, a using Nat.le_induction with
  | base => simp [total,d]
  | succ i v ih =>
    have k := (b.step h v (by omega : i < r)).1
    have w := algebra (a := displacement q t u l) (b.regular h d v (by omega))
      (b.regular h d (by omega) e) k
    rw [sumLast v,Finset.sum_Ico_succ_top v]
    linear_combination ih (by omega) + w

public theorem positive (d : displacement q t u l ≠ 0) (a : l ≤ i) (e : i ≤ r) :
    0 < 1 + displacement q t u l * total (Records.reverse q t) l i := by
  rw [b.identity h d a e]
  refine add_pos_of_pos_of_nonneg (b.ratio h d a e) (Finset.sum_nonneg ?_)
  intro j v
  obtain ⟨y,w⟩ := Finset.mem_Ico.mp v
  exact mul_nonneg (b.ratio h d y (w.le.trans e)).le (sq_nonneg _)

end Chain

end Inverse

end
end MandelbrotArea.Rigidity.Segment
