module

public import MandelbrotArea.SurgeryCrowdCoverage
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A two-point Koebe comparison along a multiplier radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

public lemma radial_norm (h : 0 ≤ t) (z : ℂ) :
    ‖z*(t:ℂ)‖ = ‖z‖*t := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h]

public lemma radial_disk (h : t ∈ Icc (0:ℝ) 1) (v : ‖z‖ < 1) :
    ‖z*(t:ℂ)‖ < 1 := by
  rw [radial_norm h.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) h.2).trans_lt v

public lemma radial_ratio (h : t ∈ Icc (0:ℝ) 1) (v : ‖z‖ < 1) :
    ‖mobius (z*t) z‖ =
      (‖z‖-‖z*(t:ℂ)‖)/(1-‖z‖*‖z*(t:ℂ)‖) := by
  have l := radial_disk h v
  have q : 0 < 1-‖z‖*‖z*(t:ℂ)‖ := by
    exact sub_pos.mpr ((mul_le_of_le_one_right (norm_nonneg _) l.le).trans_lt v)
  have e : (1:ℂ) - conj (z*t) * z = ↑(1-‖z‖*‖z*(t:ℂ)‖:ℝ) := by
    rw [map_mul,Complex.conj_ofReal,mul_right_comm (conj z),Complex.conj_mul',radial_norm h.1]
    push_cast
    ring
  have d : z*(t:ℂ)-z = -z * ↑(1-t:ℝ) := by push_cast; ring
  rw [mobius_def,norm_div,d,e,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h.2),Real.norm_of_nonneg q.le,radial_norm h.1,
    mul_sub,mul_one]

public lemma stretch_factor (h : t ∈ Icc (0:ℝ) 1) (v : ‖z‖ < 1) :
    Univalent.stretch ‖mobius (z*t) z‖ * (1-‖z‖)^2 ≤ 4*(1-‖z*(t:ℂ)‖)^2 := by
  have l := radial_disk h v
  have a := sub_pos.mpr l
  have b := sub_pos.mpr v
  have q : 0 < 1-‖z‖*‖z*(t:ℂ)‖ :=
    sub_pos.mpr ((mul_le_of_le_one_right (norm_nonneg _) l.le).trans_lt v)
  have w := norm_mobius_lt_one l v
  have y := sub_pos.mpr w
  rw [Univalent.stretch,← mul_pow,show (4:ℝ)=2^2 by norm_num,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ y,radial_ratio h v]
  field_simp
  linarith only [mul_nonneg (mul_nonneg b.le a.le)
    (show 0 ≤ 1-‖z‖ + 2*‖z*(t:ℂ)‖ by positivity)]

end Approach

end
end MandelbrotArea.Periods.Surgery
