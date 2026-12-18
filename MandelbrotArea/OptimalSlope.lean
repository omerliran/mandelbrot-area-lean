module

public import MandelbrotArea.OriginSlope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Sharp global constants for compactly supported real functions

The construction uses one primitive and the same fixed rescaling for
any nonnegative cell masses. Its exact Lipschitz constant is the slope
at the origin.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

variable {p g F : ℝ → ℝ} {S x : ℝ} {d f : ℕ → ℕ}

/-- Tiny real input uses a large, finite, elementary argument.
The only exception to the denominator restrictions is the reciprocal
of the input off the origin. -/
@[expose] public def Tangent (S : ℝ) (p : ℝ → ℝ) :=
  Elementary p ∧ ContDiff ℝ 1 (lift p) ∧ Function.Odd (lift p) ∧
  (∀ x, 1 ≤ |x| → lift p x = 0) ∧ HasDerivAt (lift p) S 0 ∧
  ∀ k : NNReal, LipschitzWith k (lift p) ↔ S ≤ (k:ℝ)

public lemma small_clock (h : 1 ≤ |x|) : clock x ≤ 1/4 := by
  have b : (1:ℝ) ≤ x^2 := by nlinarith [sq_abs x]
  have v := inv_le_one_of_one_le₀ b
  have t := Real.log_le_sub_one_of_pos (show 0 < 1+(x^2)⁻¹ by positivity)
  unfold clock
  linarith

public lemma density_le (v : ∀ n : ℕ, F n = (d n : ℝ))
    (s : HasSum (jump d) S) (u : 0 ≤ x) : density F x ≤ 4*S := by
  have m : jump d ⌊x⌋₊ ≤ S :=
    (s.summable.le_tsum _ (fun _ _ ↦ by unfold jump; positivity)).trans_eq s.tsum_eq
  rw [scale v _ (Nat.floor_le u) (Nat.lt_floor_add_one x).le,mul_comm]
  exact mul_le_mul (by
    unfold weight
    have a : max 0 (1 - 4 * |triangle (x-1/2)|) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (by positivity))
    linarith) m (by unfold jump; positivity) (by norm_num)

namespace EndValue
variable (v : EndValue S p g)
include v

public lemma range {y : ℝ} (u : 0 ≤ y) : 0 ≤ p y ∧ p y ≤ S :=
  ⟨v.2.2.1.symm.trans_le (v.2.2.2.1 (le_refl (0:ℝ)) u u),
    ge_of_tendsto v.2.2.2.2.2 ((eventually_ge_atTop y).mono fun _ b ↦
      v.2.2.2.1 u (u.trans b) b)⟩

public lemma sharp (m : ∀ y, 0 ≤ y → g y ≤ 4*S) (t : ℝ) :
    ‖deriv (lift p) t‖ ≤ S := by
  have u := v.range (y := 0) le_rfl
  have b := u.1.trans u.2
  rw [Real.norm_eq_abs]
  by_cases h : t = 0
  · rw [h,v.origin.deriv,abs_of_nonneg b]
  have a := (clock_pos h).le
  have w := v.range a
  have d : g (clock t)/(4*(1+t^2)) ≤ S := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [m _ a,mul_nonneg b (sq_nonneg t)]
  have s := div_nonneg (v.1.2.1 (clock t)) (show 0 ≤ 4*(1+t^2) by positivity)
  rw [(v.away h).deriv,abs_le]
  constructor <;> linarith

public theorem tangent (m : ∀ y, 0 ≤ y → g y ≤ 4*S)
    (z : ∀ y, 0 ≤ y → y ≤ 1/4 → p y = 0) : Tangent S p := by
  refine ⟨v.2.1,v.smooth,fun x ↦ ?_,fun x h ↦ ?_,v.origin,fun k ↦ ⟨fun l ↦ ?_,fun h ↦ ?_⟩⟩
  · simp [lift,clock]
  · have n : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one h)
    rw [lift,z _ (clock_pos n).le (small_clock h),mul_zero]
  · exact (le_abs_self S).trans (by simpa using v.origin.le_of_lipschitz l)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    apply (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ v.smooth.differentiable (by norm_num) x)
      (fun x _ ↦ (v.sharp m x).trans h) (mem_univ _) (mem_univ _)

end EndValue

public theorem compact_lift (h : MapsRows f) (s : HasSum (jump (extra f)) S) :
    ∃ p, Tangent S p := by
  obtain ⟨B,b,e⟩ := (best_term h).eliminate.realize
  obtain ⟨W,k,v⟩ := (extra_term h).eliminate.realize
  have t := endpoint k b v e s
  refine ⟨_,t.tangent (fun _ ↦ density_le v s) ?_⟩
  intro x l r
  have q := interp_eq (normalized B) 0 l (by linarith)
  have a := interp_nat (normalized B) 0
  rw [Nat.cast_zero] at a
  rw [Nat.cast_zero,zero_add,transition_lo r,mul_zero,add_zero,← a,t.2.2.1] at q
  exact q

end
end MandelbrotArea.ArithmeticTerm
