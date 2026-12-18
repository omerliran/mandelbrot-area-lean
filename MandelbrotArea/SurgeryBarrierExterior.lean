module

public import MandelbrotArea.SurgeryBarrierMinimum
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
# A sharp radial barrier for one zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

public lemma power (h : 1 < b) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2*(2:ℝ)^n ≤ ε*b^(2^n) := by
  have u := (tendsto_pow_const_div_const_pow_of_one_lt 1 h).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))
  filter_upwards [u.eventually_lt_const (half_pos p)] with n t
  simp only [comp_apply,Nat.cast_pow,Nat.cast_ofNat,pow_one] at t
  have y := one_pos.trans h
  linarith only [(div_lt_iff₀ (by positivity : 0 < b^(2^n))).mp t]

public structure Exterior (S : Set ℂ) (a : ℂ) (r : ℝ) (Q : ℝ → ℂ) : Prop where
  rad : 0 < r
  off : ∀ z ∈ frontier S, 0 < dist z a
  value : ∀ b, 1 < b → dist (Q b) a = r*b
  gap : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ b, 1 < b → ∀ z ∈ closure S,
    0 < dist z (Q b) ∧ ε*dist z a ≤ dist z (Q b)

public theorem Exterior.comparison (h : Exterior S a r Q) (l : 0 < dist c a) :
    Bound S c (fun z ↦ z-a) (dist c a * price (r/dist c a)) := by
  have p := h.rad
  have k := unit (show 0 ≤ r/dist c a by positivity)
  refine ⟨mul_nonneg l.le (zero_le_one.trans k),fun b t ↦ ?_⟩
  obtain ⟨ε,g,m,q⟩ := h.gap
  have y := one_pos.trans t
  filter_upwards [power t g] with n w
  obtain ⟨Z,H⟩ := nodes n (by norm_num : (-1:ℝ) < 0) zero_lt_one
  refine ⟨fun z ↦ (b:ℂ)^(2^n)*shift Z Q z,fun z _ ↦ analyticAt_const.mul (analytic Z Q z),
    fun z v ↦ mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr y.ne'))
      (shift_ne fun u j ↦ dist_pos.mp (q u (H.large u j) z v).1),?_,fun z v ↦ ?_⟩
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg y.le,mul_pow]
    exact mul_le_mul_of_nonneg_left (H.shift_upper p h.value l) (by positivity)
  rw [← dist_eq_norm,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg y.le]
  apply le_of_mul_le_mul_left _ g
  have u := H.shift_lower h.value (h.off _ v) g m (fun b i ↦ (q b i z v.1).2)
  rw [← mul_assoc ε]
  exact u.trans (mul_le_mul_of_nonneg_right w (norm_nonneg _))

end Barrier

end
end MandelbrotArea.Periods.Surgery
