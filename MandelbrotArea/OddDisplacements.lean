module

public import MandelbrotArea.CotangentShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Translating a function along the odd integers

Translations by even integers preserve the sum of an even function
when both halves are added. For an odd function tending to zero,
the two translated halves have difference zero in the limit.
The individual series in this second assertion may diverge.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section


open Finset

@[expose] public def point (k : ℕ) : ℝ := 2*(k:ℝ)+1

@[expose] public def paired (f : ℝ → ℝ) (e : ℝ) (t k : ℕ) : ℝ :=
  f (point k-2*t) + e*f (point k+2*t)

private theorem delta (f : ℝ → ℝ) (e : ℝ) (h : ∀ x, f (-x) = e*f x) (t n : ℕ) :
    ∑ k ∈ range (n+1), paired f e (t+1) k = ∑ k ∈ range n, paired f e t k +
      e * (f (point (n+t)) + f (point (n+t+1))) := by
  simp only [paired,sum_add_distrib,← mul_sum]
  rw [sum_range_succ' (fun k ↦ f (point k-2*((t+1:ℕ):ℝ))) n,
    sum_range_succ _ n]
  have a (k : ℕ) : point (k+1) - 2*((t+1:ℕ):ℝ) = point k - 2*t := by
    simp [point]; ring
  have b (k : ℕ) : point k + 2*((t+1:ℕ):ℝ) = point (k+1) + 2*t := by
    simp [point]; ring
  have c : point 0 - 2*((t+1:ℕ):ℝ) = -(point 0 + 2*t) := by
    simp [point]; ring
  have d (k : ℕ) : point (k+t) = point k+2*t := by simp [point]; ring
  have g := sum_range_succ' (fun k ↦ f (point k+2*t)) n
  rw [sum_range_succ] at g
  simp_rw [a,b,c,h,show n+t+1=n+1+t by omega,d]
  linear_combination -e*g

public theorem both {f : ℝ → ℝ} {e L : ℝ} (h : ∀ x, f (-x) = e*f x)
    (d : Tendsto (fun k ↦ f (point k)) atTop (𝓝 0))
    (b : Tendsto (fun n ↦ ∑ k ∈ range n, paired f e 0 k) atTop (𝓝 L)) (t : ℕ) :
    Tendsto (fun n ↦ ∑ k ∈ range n, paired f e t k) atTop (𝓝 L) := by
  induction t with
  | zero => exact b
  | succ t ih =>
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [delta f e h]
    have l := d.comp (tendsto_add_atTop_nat t)
    have r := l.comp (tendsto_add_atTop_nat 1)
    simpa only [comp_apply,zero_add,mul_zero,add_zero,show ∀ n : ℕ, n+t+1 = n+1+t by
      intro n; omega] using ih.add ((l.add r).const_mul e)

end
end MandelbrotArea.PositiveZeta
