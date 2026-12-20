module

public import MandelbrotArea.PassageBands
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# An absolute tail bound from successive squarings
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

/-- A bound just on the sequence of squarings beginning at k suffices. -/
public lemma series_bound (m : ℕ) (p : 0 < k)
    (h : ∀ j : ℕ, let r := 2^j*k
                  (r:ℝ)^3 * block r ≤ 1/10^6) :
    ∑ n ∈ Finset.Ico (start k) (start (2^m*k)), ‖(b n:ℂ)‖ ≤
      2/(1000*k:ℝ) - 2/(1000*(2^m*k):ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let r := 2^m*k
    have g : 0 < r := by unfold r;positivity
    have w : k ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
    have q : r ≤ 2*r := by omega
    rw [show 2^(m+1)*k = 2*r by unfold r; ring,
      ← Finset.sum_Ico_consecutive _ (increasing w) (increasing q)]
    apply (add_le_add ih (budget g (h m))).trans
    apply le_of_eq
    unfold r
    push_cast
    rw [pow_succ]
    field_simp
    ring

public lemma all_partial (p : 0 < k)
    (h : ∀ j : ℕ, let r := 2^j*k
                  (r:ℝ)^3 * block r ≤ 1/10^6) (N : ℕ) :
    ∑ n ∈ Finset.Ico (start k) N, ‖(b n:ℂ)‖ ≤ 2/(1000*k:ℝ) := by
  have e : N ≤ 2^N*k := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ p)
  have y : N ≤ start (2^N*k) := by
    unfold start
    exact e.trans (Nat.lt_two_pow_self.le.trans (Nat.le_succ _))
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl y)
    (fun n _ _ ↦ norm_nonneg _)).trans ((series_bound N p h).trans (sub_le_self _ (by positivity)))

public lemma power_cost (v : 0 ≤ r) (w : r ≤ 1) (s : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z^n - ((r:ℂ)*z)^n‖ ≤ 1 ∧ ‖z^n - ((r:ℂ)*z)^n‖ ≤ n*(1-r) := by
  have m := pow_le_one₀ v w (n:=n)
  rw [mul_pow,← one_sub_mul, norm_mul,← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr m),norm_pow]
  have b := mul_le_of_le_one_right (sub_nonneg.mpr m) (pow_le_one₀ (norm_nonneg z) s (n:=n))
  have f := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) n
  rw [add_sub_cancel] at f
  exact ⟨b.trans (sub_le_self _ (pow_nonneg v _)),b.trans (by linarith)⟩

public lemma small (p : 0 < n) : ‖(b n:ℂ)‖ ≤ 1 := by
  have f := weight_sum.sum_le_tsum {n} (fun i _ ↦ weight_nn i)
  have W : (∑' n, weight n) = (π-volume.real M)/π := area_hasSum.tsum_eq
  rw [Finset.sum_singleton,W] at f
  have g : (π-volume.real M)/π ≤ 1 := (div_le_one Real.pi_pos).mpr (sub_le_self _
    measureReal_nonneg)
  have R : 1 ≤ (n:ℝ) := by exact_mod_cast p
  rw [Complex.norm_ratCast]
  have e := f.trans g
  unfold weight at e
  nlinarith [sq_abs (b n:ℝ),mul_le_mul_of_nonneg_right R (sq_nonneg (b n:ℝ))]

end
end MandelbrotArea.Passage
