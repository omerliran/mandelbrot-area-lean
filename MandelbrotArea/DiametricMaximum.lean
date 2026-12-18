module

public import MandelbrotArea.DiametricSegment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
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
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A scalar maximum for two real visits
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

@[expose] public def polynomial (x : ℝ) := x^3+14*x^2-12*x+1

@[expose] public def quotient (x : ℝ) := (1+x^2)/(1+x)^2

@[expose] public def scalar (x : ℝ) := x^2*(quotient x)^13

public lemma quotient_pos (p : 0 ≤ x) : 0 < quotient x := by
  unfold quotient;positivity

public lemma scalar_deriv (p : 0 ≤ x) :
    HasDerivAt scalar (2*x*(quotient x)^12/(1+x)^3 * polynomial x) x := by
  have k := hasDerivAt_id' x
  have d : HasDerivAt quotient (2*(x-1)/(1+x)^3) x := by
    apply (((k.fun_pow 2).const_add 1).fun_div ((k.const_add 1).fun_pow 2)
      (by dsimp;positivity)).congr_deriv
    push_cast
    field_simp
    ring
  apply ((k.fun_pow 2).mul (d.fun_pow 13)).congr_deriv
  norm_num
  rw [pow_succ (quotient x) 12]
  generalize (quotient x)^12 = Y
  unfold quotient polynomial
  field_simp
  ring

public lemma roots (p : 0 ≤ x) (l : polynomial x = 0) :
    7/10 ≤ x ∨ 935/10000 ≤ x ∧ x ≤ 937/10000 := by
  unfold polynomial at l
  by_cases e : x < 935/10000
  · exfalso
    have d : 0 ≤ (x-935/10000)^2*(x+14+2*(935/10000)) := by positivity
    linarith only [l,d,e]
  by_cases j : x < 7/10
  · refine Or.inr ⟨le_of_not_gt e,le_of_not_gt fun y ↦ ?_⟩
    have z := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (sub_pos.mpr y) (sub_neg.mpr j)) (show 0 < x+14+937/10000+7/10 by positivity)
    linarith only [l,z,j,y]
  exact Or.inl (le_of_not_gt j)

public lemma large (p : 7/10 ≤ x) (l : x ≤ 1) :
    (13/14:ℝ)^28 * 2^13 * scalar x ≤ 1 := by
  have k : 0 ≤ x := by linarith
  have t : quotient x ≤ 53/100 := by
    rw [quotient,div_le_iff₀ (by positivity)]
    nlinarith
  have u : scalar x ≤ 1^2 * (53/100:ℝ)^13 :=
    mul_le_mul (pow_le_pow_left₀ k l _) (pow_le_pow_left₀ (quotient_pos k).le t _)
      (by have := quotient_pos k; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_left u (by norm_num : 0 ≤ (13/14:ℝ)^28*2^13)).trans
    (by norm_num)

public lemma small (p : 935/10000 ≤ x) (l : x ≤ 937/10000) :
    (13/14:ℝ)^28 * 2^13 * scalar x ≤ 1 := by
  have k : 0 ≤ x := by linarith
  have t : quotient x ≤ (1+(937/10000:ℝ)^2)/(1+935/10000)^2 :=
    div_le_div₀ (by norm_num) (add_le_add le_rfl (pow_le_pow_left₀ k l 2))
      (by norm_num) (pow_le_pow_left₀ (by norm_num) (add_le_add le_rfl p) 2)
  have u := mul_le_mul (pow_le_pow_left₀ k l 2) (pow_le_pow_left₀ (quotient_pos k).le t 13)
    (by have := quotient_pos k; positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_left u (by norm_num : 0 ≤ (13/14:ℝ)^28*2^13)).trans
    (by norm_num)

public theorem maximum (p : 0 ≤ x) (l : x ≤ 1) :
    (13/14:ℝ)^28 * 2^13 * scalar x ≤ 1 := by
  have g : ContinuousOn scalar (Icc 0 1) := fun y h ↦
    (scalar_deriv h.1).continuousAt.continuousWithinAt
  obtain ⟨y,⟨v,w⟩,m⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,zero_le_one⟩ g
  apply (mul_le_mul_of_nonneg_left (m (show x ∈ Icc 0 1 from ⟨p,l⟩))
    (by norm_num : 0 ≤ (13/14:ℝ)^28*2^13)).trans
  rcases v.eq_or_lt with rfl|v
  · norm_num [scalar]
  rcases w.eq_or_lt with rfl|w
  · exact large (by norm_num) le_rfl
  have d := (m.isLocalMax (Icc_mem_nhds v w)).deriv_eq_zero
  rw [(scalar_deriv v.le).deriv] at d
  have u := quotient_pos v.le
  have t := (mul_eq_zero.mp d).resolve_left (by positivity)
  rcases roots v.le t with e|⟨a,b⟩
  · exact large e w.le
  exact small a b

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits
