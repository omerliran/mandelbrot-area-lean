module

public import MandelbrotArea.SurgeryFringeChild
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
# A sufficient analytic width at a multiplier mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Fringe

open Visits Crowd Approach NeutralCycle
open scoped Classical ComplexConjugate
variable {G H : ↑components} {D δ T Q : ℝ} {F : ℂ → ℂ}

public lemma exponent (p : 0 < δ) (v : 0 < D) (u : 0 < r) (h : r ≤ 1)
    (b : 8*δ*(1+|Real.log D|) ≤ r) :
    δ ≤ r ∧ ∃ i : ℕ, 8 ≤ 2048*D*(1+r)^i ∧ i*δ ≤ 1/2 := by
  have e : 8*δ ≤ r := (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (abs_nonneg _))).trans b
  let i := ⌊1/(2*δ)⌋₊
  have t : (i:ℝ) ≤ 1/(2*δ) := Nat.floor_le (by positivity)
  have k : 1/(2*δ) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at t
  rw [div_lt_iff₀ (by positivity)] at k
  have m : (1:ℝ)/4 ≤ i*δ := by linarith only [k,h,e]
  refine ⟨by linarith only [e,p],i,?_,by linarith only [t]⟩
  have z : r/2 ≤ Real.log (1+r) := by
    apply le_trans _ (log_lower u.le)
    exact div_le_div_of_nonneg_left u.le (by positivity) (by linarith only [h])
  have g : 1 ≤ D*(1+r)^i := by
    rw [← Real.log_le_log_iff one_pos (by positivity),Real.log_one,
      Real.log_mul v.ne' (by positivity),Real.log_pow]
    apply le_of_mul_le_mul_left _ p
    have a := (neg_le_abs (Real.log D)).trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
    linarith only [b,mul_le_mul_of_nonneg_left a p.le,mul_le_mul_of_nonneg_right m u.le,
      mul_le_mul_of_nonneg_left z (show 0 ≤ (i:ℝ)*δ by positivity)]
  linarith only [g]

public theorem satellite (s : c ∉ attracting) (b : ‖c‖ ≤ 2) (h : Collar G r)
    (v : ‖z‖ < 1) (p : dist (Dirichlet.g G z) c ≤ D) (d : 0 < D)
    (q : 8*(1-‖z‖)*(1+|Real.log D|) ≤ r) (l : 32 ≤ (1-‖z‖)*times n G) :
    ∃ V : ↑components, period V ≤ n ∧
      dist c (central V).val ≤ 331776*D ∧ (1-‖z‖)*times n G < 32*times n V ∧
      ∃ (k : ℕ) (w : ℂ) (F : ℂ → ℂ), Contact G V w k F := by
  obtain ⟨y,i,m,t⟩ := exponent (sub_pos.mpr v) d h.pos h.le q
  exact child s b h v p y m t l

end Fringe

end
end MandelbrotArea.Periods.Surgery
