module

public import MandelbrotArea.SurgeryCircuitInterior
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
# Subexponential loss for prefixes away from every center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

/-- Compare any prefix with the terminal derivative. The only
exponential factor is paid by the last incomplete period. -/
public theorem prefix_bound (V : ↑components) (v : z ∈ Renorm.disk) (j : i ≤ n) :
    min 1 ‖dyn (Dirichlet.g V z) n‖ ≤
      128*(n+1:ℝ)^5*4^(n%period V)*‖dyn (Dirichlet.g V z) i‖ := by
  have m := mem_ball_zero_iff.mp v
  have k := (pow_le_pow_of_le_one (norm_nonneg _) m.le (show i/period V ≤ n/period V from Nat.div_le_div_right j)).trans (cubic_interior V m i)
  have u : (i+1:ℝ)^3 ≤ (n+1:ℝ)^3 := pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_right j 1) _
  apply (cumulative V n v).trans
  have w := k.trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left w (by positivity :
    0 ≤ 128*(n+1:ℝ)^2*4^(n%period V))).trans_eq (by ring)

public lemma exp_power (l : (i:ℝ) ≤ Real.sqrt (n+1)) :
    (32:ℝ)^i ≤ Real.exp (32*Real.sqrt (n+1)) := by
  have y := Real.add_one_le_exp 32
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) (show 32 ≤ Real.exp 32 by linarith) i).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [l]

public lemma span (n : ℕ) (p : 0 < q) (t : Real.sqrt (n+1) ≤ q) :
    ((n/q:ℕ):ℝ) ≤ Real.sqrt (n+1) := by
  have u : ((n/q:ℕ):ℝ) * (q:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n q
  apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ) by exact_mod_cast p)
  have y := mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg (n+1))
  rw [← sq,Real.sq_sqrt (by positivity)] at y
  linarith only [u,y]

end Circuit

end
end MandelbrotArea.Periods.Surgery
