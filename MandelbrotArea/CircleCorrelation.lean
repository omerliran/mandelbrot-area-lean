module

public import MandelbrotArea.CircleDelay
public import MandelbrotArea.CircleRecursion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact autocorrelation

The positive shifts see the same scalar at every lag. We obtain it by
polarizing the finite balance and sending the final time to infinity.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


variable {x y : ℕ → ℝ}

public lemma product_sum (p : Summable (fun i ↦ (x i)^2)) (q : Summable (fun i ↦ (y i)^2)) :
    Summable (fun i ↦ x i * y i) := by
  apply Summable.of_norm_bounded (p.add q)
  intro i
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · nlinarith only [sq_nonneg (x i + y i),sq_nonneg (x i),sq_nonneg (y i)]
  nlinarith only [sq_nonneg (x i - y i),sq_nonneg (x i),sq_nonneg (y i)]

@[expose] public def cross (D : Distribution) (f : ℕ → ℂ) (k n : ℕ) : ℝ :=
  D.energy (echo f k) (n+k) - D.energy f (n+k) - D.energy f n

public lemma Impulse.cross_zero (h : Impulse D C f) (k : ℕ) :
    Tendsto (cross D f k) atTop (𝓝 0) := by
  have t := ((h.echo_zero k).sub
    ((tendsto_add_atTop_iff_nat k).mpr h.dissipates)).sub h.dissipates
  rw [sub_zero,sub_zero] at t
  exact t

public lemma Impulse.later (h : Impulse D C f) {k : ℕ} (p : 0 < k) :
    D.drive C f k = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact h.free m

public lemma Impulse.cross_step (h : Impulse D C (fun i ↦ (x i:ℂ))) (p : 0 < k) (n : ℕ) :
    cross D (fun i ↦ (x i:ℂ)) k (n+1) + 2*(C-D.mass)*(x n*x (n+k)) =
      cross D (fun i ↦ (x i:ℂ)) k n +
        (D.drive C (fun i ↦ (x i:ℂ)) n).re * x (n+k) := by
  let f := fun i ↦ (x i:ℂ)
  have r : D.drive C f (n+k) = 0 := h.later (by omega)
  have a := D.balance C (echo f k) (n+k)
  have b := D.balance C f (n+k)
  have c := D.balance C f n
  rw [drive_echo,r,zero_add,echo_add] at a
  rw [r,zero_mul,Complex.zero_re,add_zero] at b
  simp only [f,← Complex.ofReal_add,Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at a b c
  rw [cross,cross,Nat.succ_add]
  linear_combination a - b - c

public lemma Impulse.cross_prefix (h : Impulse D C (fun i ↦ (x i:ℂ))) (p : 0 < k) (n : ℕ) :
    cross D (fun i ↦ (x i:ℂ)) k (n+1) +
      2*(C-D.mass)*∑ i ∈ Finset.range (n+1), x i*x (i+k) = C*x k := by
  induction n with
  | zero =>
    have e : cross D (fun i ↦ (x i:ℂ)) k 0 = 0 := by
      simp [cross,energy_before,D.energy_zero]
    simpa [h.input,e] using h.cross_step p 0
  | succ n ih =>
    have t := h.cross_step p (n+1)
    rw [h.free,Complex.zero_re,zero_mul,add_zero] at t
    rw [Finset.sum_range_succ,mul_add]
    linarith only [ih,t]

public theorem Impulse.correlation (h : Impulse D C (fun i ↦ (x i:ℂ))) (p : 0 < k) :
    HasSum (fun i ↦ x i * x (i+k)) (C/(2*(C-D.mass)) * x k) := by
  have s := (real_energy h).summable
  have v := product_sum s ((summable_nat_add_iff k).mpr s)
  have q := (h.cross_zero k).add (v.hasSum.tendsto_sum_nat.const_mul (2*(C-D.mass)))
  rw [zero_add] at q
  have e : 2*(C-D.mass) * (∑' i, x i * x (i+k)) = C*x k := by
    apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr q)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (h.cross_prefix p n).symm)
  rw [div_mul_eq_mul_div,← e,mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (sub_pos.mpr h.gap).ne')]
  exact v.hasSum

end
end MandelbrotArea.Periods.Resolvent
