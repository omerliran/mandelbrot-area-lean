module


public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximate eigenvectors of the shift on bounded sequences

A bounded sequence satisfying a linear recurrence up to a null sequence
must decay if the characteristic polynomial has no root on the unit circle.
Only finite iterates of the shift are needed.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.CenterMotion
noncomputable section


variable {a b z w : ℂ} {n i j k : ℕ} {r R : ℝ}

variable {v : ℕ → ℂ} {D : ℝ}

private lemma many_steps (h : Tendsto (fun k ↦ v (k+1) - z * v k) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun k ↦ v (k+n) - z^n * v k) atTop (𝓝 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := ((tendsto_add_atTop_iff_nat n).mpr h).add (ih.const_mul z)
    rw [mul_zero,add_zero] at e
    refine e.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp
    rw [pow_succ,Nat.add_assoc]
    ring

public lemma kill_root (bv : ∀ k, ‖v k‖ ≤ D) (nz : ‖z‖ ≠ 1)
    (h : Tendsto (fun k ↦ v (k+1) - z * v k) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε ep ↦ ?_
  have dp : 0 < D + 1 := by linarith [norm_nonneg (v 0),bv 0]
  rcases nz.lt_or_gt with l|l
  · obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2/(D+1) by positivity) l
    rw [lt_div_iff₀ dp] at hn
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (many_steps h n) (ε/2)
      (by positivity))
    refine eventually_atTop.2 ⟨N+n,fun j hj ↦ ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show n ≤ j by omega)
    have e := hN k (by omega)
    rw [dist_zero_right] at e ⊢
    refine (norm_le_norm_sub_add _ (z^n * v k)).trans_lt ?_
    rw [norm_mul,norm_pow]
    have q := mul_le_mul_of_nonneg_left (show ‖v k‖ ≤ D+1 by linarith [bv k])
      (show 0 ≤ ‖z‖^n by positivity)
    linarith
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((D+1)/ε) l
    rw [div_lt_iff₀ ep] at hn
    filter_upwards [Metric.tendsto_nhds.1 (many_steps h n) 1 one_pos] with k e
    rw [dist_zero_right,norm_sub_rev] at e
    rw [dist_zero_right]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ ‖z‖^n by positivity)
    have q := norm_le_norm_sub_add (z^n * v k) (v (k+n))
    rw [norm_mul,norm_pow] at q
    linarith [bv (k+n)]

end
end MandelbrotArea.Periods.Renorm.CenterMotion
