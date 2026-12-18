module

public import MandelbrotArea.RealMultipliers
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sign obstruction to real attracting dynamics

The ratio of visits at twice a period and at the period has a
continuous extension across every center. The extension equals one
at the center, and cannot vanish on the whole real attracting slice.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

@[expose] public def ratio (x : ℝ) (q : ℕ) :=
  1 + ∏ i ∈ Finset.range q, (Q x (i+q) + Q x i)

public lemma continuous_ratio (q : ℕ) : Continuous (fun x ↦ ratio x q) :=
  continuous_const.add (continuous_finsetProd _ fun i _ ↦
    (continuous_Q (i+q)).add (continuous_Q i))

public lemma shift_product (x : ℝ) (i q : ℕ) :
    Q x (i+q) - Q x i =
      (∏ l ∈ Finset.range i, (Q x (l+q) + Q x l)) * Q x q := by
  induction i with
  | zero => simp [Q_zero]
  | succ i ih =>
    rw [Q_shift,ih,Finset.prod_range_succ]
    ring

public lemma twice (x : ℝ) (q : ℕ) :
    Q x (q+q) = ratio x q * Q x q := by
  rw [ratio,add_mul,one_mul,← shift_product]
  ring

public lemma at_zero (p : 0 < q) (e : Q x q = 0) : ratio x q = 1 := by
  rw [ratio,Finset.prod_eq_zero (Finset.mem_range.mpr p),add_zero]
  simp [Q_zero,e]

public lemma zero_cycle (p : 0 < q) (z : Q x q = 0) : Attracts (x:ℂ) 0 q := by
  refine ⟨p,by rw [← coe_Q,z,Complex.ofReal_zero],_,(state _ _ _).2,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  simp [(orbit_from_zero _ _).2]

public lemma ratio_ne (v : (x:ℂ) ∈ test q) : ratio x q ≠ 0 := by
  obtain ⟨p,h⟩ := mem_test.mp v
  intro e
  have a := zero_cycle (Nat.add_pos_left h.pos q)
    (show Q x (q+q) = 0 by rw [twice,e,zero_mul])
  have z : Q x q = 0 :=
    Complex.ofReal_injective (by rw [coe_Q,h.fixes a,Complex.ofReal_zero])
  exact one_ne_zero ((at_zero h.pos z).symm.trans e)

public theorem ratio_pos (v : (x:ℂ) ∈ test q) : 0 < ratio x q := by
  obtain ⟨f,t,e,z,s⟩ := real_path v
  obtain ⟨p,h⟩ := mem_test.mp v
  by_contra! le
  let F := (fun a ↦ -ratio a q) ∘ f
  have g : ContinuousOn F (Icc 0 1) := (continuous_ratio q).neg.comp_continuousOn t
  have b : 0 ∈ Icc (F 0) (F 1) := by simp [F,e,at_zero h.pos z,le]
  obtain ⟨r,hr,d⟩ := intermediate_value_Icc zero_le_one g b
  exact ratio_ne (s r hr) (neg_eq_zero.mp d)

public theorem same_side (v : (x:ℂ) ∈ test q) : 0 ≤ Q x (q*2) * Q x q := by
  rw [Nat.mul_two,twice,mul_assoc,← sq]
  exact mul_nonneg (ratio_pos v).le (sq_nonneg _)

end
end MandelbrotArea.Periods.Renorm.Kneading
