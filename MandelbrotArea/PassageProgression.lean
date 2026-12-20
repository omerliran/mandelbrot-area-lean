module

public import MandelbrotArea.PassageExceeds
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
# Finite factors on an unbounded family of indices
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}
/-- Arbitrarily far out on each doubling progression of exponents, a full
finite block carries more than the indicated mass. -/
public theorem progression (p : 16 ≤ k) :
    ∃ᶠ j : ℕ in atTop, let v := 2^j*k
                       1/10^6 < (v:ℝ)^3 * block v := by
  apply frequently_atTop.mpr
  intro i
  have q := p.trans (Nat.le_mul_of_pos_left k (by positivity : 0 < 2^i))
  obtain ⟨j,h⟩ := exceeds q
  refine ⟨j+i,by omega,?_⟩
  simp only [pow_add,mul_assoc]
  exact h

public theorem frequent :
    ∃ᶠ k : ℕ in atTop, 1/10^6 < (k:ℝ)^3 * block k := by
  apply frequently_atTop.mpr
  intro i
  obtain ⟨j,h⟩ := exceeds (k:=max i 16) (le_max_right ..)
  exact ⟨_,(le_max_left i 16).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^j)),h⟩

public theorem factor_difference (k : ℕ) :
    (factor (start k):ℝ) - factor (start (2*k)) = block k := by
  rw [factor_eq,factor_eq]
  push_cast
  rw [← Finset.sum_range_add_sum_Ico _ (increasing (show k ≤ 2*k by omega))]
  unfold block weight
  ring

public theorem improve (h : 1/10^6 < (k:ℝ)^3 * block k) :
    volume.real M < π * ((factor (start k):ℝ) - 1/(10^6*(k:ℝ)^3)) := by
  have p : 0 < k := Nat.pos_of_ne_zero (by intro r; rw [r] at h; norm_num at h)
  apply (factor_strict (start (2*k))).trans
  apply mul_lt_mul_of_pos_left _ Real.pi_pos
  rw [lt_sub_comm, factor_difference,show 1/(10^6*(k:ℝ)^3) = 1/10^6/(k:ℝ)^3 by ring,div_lt_iff₀ (by positivity)]
  exact h.trans_eq (mul_comm ..)

public theorem area_upper :
    ∃ᶠ k : ℕ in atTop,
      volume.real M < π * ((factor (start k):ℝ) - 1/(10^6*(k:ℝ)^3)) :=
  frequent.mono (fun _ h ↦ improve h)

end
end MandelbrotArea.Passage
