module

public import MandelbrotArea.PushUpper
public import MandelbrotArea.Expansion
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

/-!
# A quantitative alternative for cancellation along the critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

@[expose] public def invDyn (c : ℂ) (i : ℕ) := (dyn c i)⁻¹

public lemma chain (u : ∀ i, dyn c i ≠ 0) (n : ℕ) :
    Orbit c n (fun i ↦ critical i c) (invDyn c) := by
  refine ⟨by simp [invDyn,dyn,orbit],fun i _ ↦ rfl,?_⟩
  intro i _
  have p := u (i+1)
  rw [dyn_succ] at p
  have w := left_ne_zero_of_mul p
  rw [invDyn,invDyn,dyn_succ,mul_inv,← mul_assoc,mul_inv_cancel₀ w,one_mul]

public lemma critical_bound_sum (s : c ∈ M) (u : ∀ i, dyn c i ≠ 0) (n : ℕ) :
    ‖invDyn c n‖^2 ≤ 48 * total n (invDyn c) *
      (2*‖signed n (invDyn c)‖ + ‖invDyn c n‖ * penalty ‖critical n c‖) := by
  have b : ‖c‖ ≤ 2 := critical_bound s 0
  have v := (chain u n).bound b b (critical_bound s n)
  rwa [show critical 0 c = c from rfl,sub_self,norm_zero,
    show penalty 0 = 0 by simp [penalty],add_zero] at v

/-- In the normalization below the dynamic condition number is the
sum of absolute values of all suffix derivatives through time n. -/
@[expose] public def condition (c : ℂ) (n : ℕ) :=
  ‖dyn c n‖ * total n (invDyn c)

public theorem transversality (s : c ∈ M) (u : ∀ i, dyn c i ≠ 0) (n : ℕ) :
    1 ≤ 48 * condition c n *
      (2 * ‖deriv (critical n) c‖ + penalty ‖critical n c‖) := by
  have k := critical_bound_sum s u n
  have v := norm_pos_iff.mpr (u n)
  rw [signed,show (∑ i ∈ Finset.range (n+1), invDyn c i) =
    deriv (critical n) c / dyn c n from (derivative_ratio u n).symm,
    show ‖invDyn c n‖ = ‖dyn c n‖⁻¹ by rw [invDyn,norm_inv],norm_div] at k
  unfold condition
  field_simp at k
  linarith only [k]

public theorem regular_or_large (s : c ∈ M) (u : ∀ i, dyn c i ≠ 0) (n : ℕ) :
    1 ≤ 192 * condition c n * ‖deriv (critical n) c‖ ∨
    1 ≤ 96 * condition c n * penalty ‖critical n c‖ := by
  by_contra! h
  linarith only [h.1,h.2,transversality s u n]

end
end MandelbrotArea.Periods.Pushforward
