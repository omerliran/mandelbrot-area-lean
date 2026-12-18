module

public import MandelbrotArea.SummableTransversality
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A weighted nonvanishing theorem

The dual transfer argument works on the whole closed unit disk at
each point where the inverse derivative series converges absolutely,
provided the critical value is on the Julia set.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open SummableOrbit

@[expose] public def weightedTerm (c t : ℂ) (n : ℕ) := t^n * (dyn c n)⁻¹

@[expose] public def determinant (c t : ℂ) := ∑' i, weightedTerm c t i

variable {t : ℂ} {b : ℕ → ℂ}

public lemma scaled_transfer (a : c ∈ M) (s : HasSum b 0)
    (v : ∀ i, t * b i = 2*track c i*b (i+1)) (z : ℂ) (h : Esc c z) :
    t * (transform (track c) b z + transform (track c) b (-z)) =
      (2*z)^2 * transform (track c) b (quad c z) := by
  have w : Inside c (track c) := crit_inside a
  have g := SummableOrbit.forward a h
  have u : Esc c (-z) := Esc.back (by simpa [quad] using g)
  have d := s.summable.norm
  have r := (((terms w d h).hasSum.add (terms w d u).hasSum).mul_left t)
  have l := (hasSum_nat_add_iff' 1).mpr
    ((terms w d g).hasSum.sub (s.div_const (quad c z - c)))
  simp only [Finset.sum_range_one,show track c 0 = c from rfl,sub_self,zero_div,sub_zero] at l
  apply r.unique
  refine (l.mul_left ((2*z)^2)).congr_fun ?_
  intro i
  rw [mul_add,← mul_div_assoc,← mul_div_assoc]
  exact SummableOrbit.step (v i) (w.ne h i) (w.ne u i) (w.ne g (i+1)) (w.ne g 0)

public theorem scaled_nonzero (a : c ∈ M) (d : ∀ i, dyn c i ≠ 0)
    (y : c ∈ closure {z | Esc c z}) (p : ‖t‖ ≤ 1) (s : Summable (weightedTerm c t)) :
    determinant c t ≠ 0 := by
  intro e
  have j : HasSum (weightedTerm c t) 0 := by rw [← e]; exact s.hasSum
  have v (i : ℕ) : t * weightedTerm c t i = 2*track c i*weightedTerm c t (i+1) := by
    have u : 2 * critical i c ≠ 0 :=
      left_ne_zero_of_mul (show 2 * critical i c * dyn c i ≠ 0 by rw [← dyn_succ]; exact d _)
    unfold weightedTerm track
    rw [pow_succ',dyn_succ,mul_inv]
    have h := right_ne_zero_of_mul u
    field_simp
  have b : Silent (track c) (weightedTerm c t) := by
    refine ⟨(crit_inside a).norm,s,fun w l h ↦ ?_⟩
    refine vanishing_le a (weighted_charge _ s.norm) (pays (crit_inside a) s.norm) ?_ l h
    intro z k
    rw [← scaled_transfer a j v z k,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) p).trans (norm_add_le _ _)
  have l := b.first a (crit_inside a) y (no_return d)
  simp [weightedTerm,dyn,orbit] at l

end
end MandelbrotArea.Periods.Susceptibility
