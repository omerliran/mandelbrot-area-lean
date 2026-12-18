module

public import MandelbrotArea.Factorial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Resolvent of an atomic distribution on the circle

The state at frequency w records a rotated partial sum. The energy balance
below is valid before passing to any limits.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate


public abbrev Phase := {w : ℂ | ‖w‖ = 1}

public structure Distribution where
  weight : Phase → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  finite : Summable weight

@[expose] public def Distribution.mass (D : Distribution) := ∑' w, D.weight w

public lemma Distribution.mass_nonneg (D : Distribution) : 0 ≤ D.mass := tsum_nonneg D.nonneg

@[expose] public def state (f : ℕ → ℂ) (w : Phase) : ℕ → ℂ
  | 0 => 0
  | n+1 => w.val * (state f w n + f n)

public lemma state_norm (f : ℕ → ℂ) (w : Phase) (n : ℕ) :
    ‖state f w n‖ ≤ ∑ i ∈ Finset.range n, ‖f i‖ := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state,norm_mul,w.property,one_mul,Finset.sum_range_succ]
    exact (norm_add_le _ _).trans (add_le_add_left ih _)

@[expose] public def Distribution.mix (D : Distribution) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' w, D.weight w * state f w n

@[expose] public def Distribution.drive (D : Distribution) (C : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  C * f n + 2 * D.mix f n

@[expose] public def Distribution.energy (D : Distribution) (f : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑' w, D.weight w * ‖state f w n‖^2

namespace Distribution

public lemma energy_nonneg (D : Distribution) (f : ℕ → ℂ) (n : ℕ) : 0 ≤ D.energy f n :=
  tsum_nonneg fun w ↦ mul_nonneg (D.nonneg w) (sq_nonneg _)

public lemma bounded (D : Distribution) {h : Phase → ℂ} {K : ℝ} (b : ∀ w, ‖h w‖ ≤ K) :
    Summable (fun w ↦ (D.weight w:ℂ) * h w) :=
  Summable.of_norm_bounded (D.finite.mul_right K) fun w ↦ by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (D.nonneg w)]
    exact mul_le_mul_of_nonneg_left (b w) (D.nonneg w)

public lemma mix_sum (D : Distribution) (f : ℕ → ℂ) (n : ℕ) :
    Summable (fun w ↦ (D.weight w:ℂ) * state f w n) :=
  D.bounded fun w ↦ state_norm f w n

public lemma energy_sum (D : Distribution) (f : ℕ → ℂ) (n : ℕ) :
    Summable (fun w ↦ D.weight w * ‖state f w n‖^2) :=
  (D.finite.mul_right ((∑ i ∈ Finset.range n, ‖f i‖)^2)).of_nonneg_of_le
    (fun w ↦ mul_nonneg (D.nonneg w) (sq_nonneg _))
    (fun w ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (state_norm f w n) 2) (D.nonneg w))

public lemma energy_zero (D : Distribution) (f : ℕ → ℂ) : D.energy f 0 = 0 := by
  simp [energy,state]

public theorem balance (D : Distribution) (C : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    D.energy f (n+1) + (C-D.mass) * ‖f n‖^2 =
      D.energy f n + (D.drive C f n * conj (f n)).re := by
  have h : D.energy f (n+1) = D.energy f n + D.mass * ‖f n‖^2 +
      2 * (D.mix f n * conj (f n)).re := by
    have t := (D.mix_sum f n).mul_right (conj (f n))
    have t' := Summable.of_norm_bounded (f := fun w ↦ ((D.weight w:ℂ) * state f w n * conj (f n)).re)
      t.norm fun w ↦ Complex.abs_re_le_norm
      ((D.weight w:ℂ) * state f w n * conj (f n))
    unfold energy mass mix
    rw [← tsum_mul_right,← tsum_mul_right,Complex.re_tsum t,← tsum_mul_left,
      ← (D.energy_sum f n).tsum_add (D.finite.mul_right _),
      ← ((D.energy_sum f n).add (D.finite.mul_right _)).tsum_add (t'.mul_left _)]
    apply tsum_congr
    intro w
    rw [state,norm_mul,w.property,one_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,mul_assoc,Complex.re_ofReal_mul]
    ring
  rw [h,drive,add_mul,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    mul_assoc (2:ℂ)]
  simp only [Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,
    Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  ring

end Distribution

end
end MandelbrotArea.Periods.Resolvent
