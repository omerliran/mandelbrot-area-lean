module

public import MandelbrotArea.PushLayerSlope
import Mathlib.Analysis.Complex.Schwarz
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

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A finite depth budget for the escape estimate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Layer

/-- The upper bound A may be the actual sum of the absolute inverse derivatives. -/
@[expose] public def Budget (B A ρ : ℝ) (m : ℕ) : Prop :=
  2^66 * (m:ℝ)^4 * A^4 * ρ ≤ B^5

variable {ρ : ℝ}

public lemma Budget.root (h : Budget B A ρ m) (p : 0 < B) (b : 0 ≤ ρ) :
    2^33*(m:ℝ)^2*A^2*Real.sqrt (ρ/B) ≤ B^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ p]
  unfold Budget at h
  linarith only [h]

public lemma Budget.small (h : Budget B A ρ m) (j : 0 < m) (v : 1 ≤ A)
    (p : 0 < B) (a : B ≤ 2) (b : 0 ≤ ρ) :
    896 * A * ρ ≤ B^2 ∧ 2*ρ ≤ B := by
  have g : (1:ℝ) ≤ m := by exact_mod_cast j
  have t := one_le_pow₀ (n:=4) g
  have d := one_le_pow₀ (n:=3) v
  have z : 0 ≤ A := zero_le_one.trans v
  have e : 896 * A * ρ ≤ B^2 := by
    have x : 1 ≤ (m:ℝ)^4*A^3 := one_le_mul_of_one_le_of_one_le t d
    have y := mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ A*ρ)
    have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le a 3) (sq_nonneg B)
    unfold Budget at h
    linarith only [y,u,h,mul_nonneg z b]
  refine ⟨e,?_⟩
  linarith only [e,mul_le_mul_of_nonneg_right v b,mul_le_mul_of_nonneg_right a p.le,b]

public lemma Budget.transfer (h : Budget B A ρ m) (j : 0 < m)
    (p : 0 < B) (b : 0 ≤ ρ) (d : 0 < R) (v : 4*R*A = B^2)
    (g : π*R^2 ≤ 1024^2*m*L) :
    2048*π*R*m*A*Real.sqrt (ρ/B) ≤ L := by
  have e : 2^31*(m:ℝ)^2*A*Real.sqrt (ρ/B) ≤ R := by
    have y : 0 < A := pos_of_mul_pos_right (v.symm ▸ sq_pos_of_pos p) (by positivity)
    apply le_of_mul_le_mul_right _ y
    linarith only [v,h.root p b]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1024:ℝ)^2*m)
  linarith only [g,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ π*R)]

end Layer

end
end MandelbrotArea.Periods.Pushforward
