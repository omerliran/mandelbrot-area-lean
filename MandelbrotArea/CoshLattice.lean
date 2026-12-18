module

public import MandelbrotArea.BlochDisk
public import Mathlib.Analysis.Complex.Trigonometric
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The preimage of the integers under cosh meets every disk
of radius 11. This and the preceding image estimate suffice
for the derivative bound, without uniformization.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

lemma horizontal (x : ℝ) (h : 0 ≤ x) :
    ∃ t ∈ Icc x (x+3), ∃ m : ℤ, Real.cosh t = m := by
  let m := ⌊Real.cosh x⌋ + 1
  have u : 2 ≤ Real.cosh 3 := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp 3,Real.exp_pos (-3)]
  have v : (m:ℝ) ∈ Icc (Real.cosh x) (Real.cosh (x+3)) := by
    simp only [m,mem_Icc, Int.cast_add,Int.cast_one]
    rw [Real.cosh_add]
    refine ⟨(Int.lt_floor_add_one _).le,?_⟩
    have e := Real.one_le_cosh x
    linarith [Int.floor_le (Real.cosh x), mul_le_mul_of_nonneg_left u
      (show 0 ≤ Real.cosh x by linarith),mul_nonneg (Real.sinh_nonneg_iff.mpr h)
        (Real.sinh_nonneg_iff.mpr (by norm_num : (0:ℝ) ≤ 3))]
  obtain ⟨t,ht,k⟩ := intermediate_value_Icc (by linarith : x ≤ x+3)
    Real.continuous_cosh.continuousOn v
  exact ⟨t,ht,m,k⟩

lemma horizontal' (x : ℝ) : ∃ t : ℝ, |t-x| ≤ 3 ∧ ∃ m : ℤ, Real.cosh t = m := by
  obtain ⟨t,⟨a,b⟩,m,k⟩ := horizontal |x| (abs_nonneg _)
  rcases le_total 0 x with g|g
  · rw [abs_of_nonneg g] at a b
    exact ⟨t,abs_le.mpr ⟨by linarith,by linarith⟩,m,k⟩
  · rw [abs_of_nonpos g] at a b
    exact ⟨-t,abs_le.mpr ⟨by linarith,by linarith⟩,m,(Real.cosh_neg _).trans k⟩

lemma vertical (x : ℝ) : ∃ n : ℤ, |n*(2*π)-x| ≤ 8 := by
  have p : 0 < 2*π := by positivity
  let n := ⌊x/(2*π)⌋
  have a : n*(2*π) ≤ x := (le_div_iff₀ p).mp (Int.floor_le _)
  have b : x < ((n:ℝ)+1)*(2*π) := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  exact ⟨n,abs_le.mpr ⟨by linarith [Real.pi_lt_four],by linarith⟩⟩

public lemma lattice (z : ℂ) : ∃ w : ℂ, dist w z ≤ 11 ∧ ∃ m : ℤ, Complex.cosh w = m := by
  obtain ⟨t,a,m,b⟩ := horizontal' z.re
  obtain ⟨n,d⟩ := vertical z.im
  refine ⟨t + n • (2 * (π:ℂ) * Complex.I),?_,m,?_⟩
  · rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [zsmul_eq_mul]
    linarith
  · rw [Complex.cosh_periodic.zsmul n _, ← Complex.ofReal_cosh,b,Complex.ofReal_intCast]

public theorem derivative_bound {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (h : AnalyticOnNhd ℂ f (ball c r)) (y : 0 < r)
    (u : ∀ z ∈ ball c r, ∀ n : ℤ, Complex.cosh (f z) ≠ n) :
    r*‖deriv f c‖ ≤ 1056 := by
  obtain ⟨z,b⟩ := bloch h y
  obtain ⟨w,a,m,d⟩ := lattice z
  by_contra! v
  obtain ⟨x,hx,rfl⟩ := b (show w ∈ ball z _ from mem_ball.mpr (by linarith))
  exact u x hx m d

end
end MandelbrotArea.Schottky
