module

public import MandelbrotArea.SurgeryRayProductChord
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
# Logarithmic cost of evaluating a single center factor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RayProduct

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


public lemma twice (p : 0 < d) (q : d ≤ D) :
    d/D ≤ 2 * Real.log (1+d/D) := by
  have j := p.trans_le q
  have f := (div_le_one j).mpr q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_lower (by positivity)) (by norm_num))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ d/D)]

public lemma direct (p : 0 < d) (q : d ≤ D) (l : 0 < t) :
    1+4*t/D ≤ Real.exp (8*t/d * Real.log (1+d/D)) := by
  have j := p.trans_le q
  refine le_trans ?_ (Real.add_one_le_exp _)
  have f := mul_le_mul_of_nonneg_left (twice p q) (by positivity : 0 ≤ 4*t/d)
  rw [show 4*t/d*(d/D) = 4*t/D by field_simp] at f
  simp only [div_eq_mul_inv] at f ⊢
  linarith only [f]

public lemma reciprocal (p : 0 < t) (q : t ≤ d) (j : d ≤ D)
    (f : D ≤ d-t+r) :
    1 ≤ Real.exp (2*Real.log (d/t)*Real.log (1+d/D)) * (r/D) := by
  have k := p.trans_le q
  have b := k.trans_le j
  have h : 0 < r := by linarith only [j,f,p]
  have l := strictConcaveOn_log_Ioi.concaveOn.2 (x:=t/d) (y:=1) (by
    rw [Set.mem_Ioi]; positivity) (show (1:ℝ) ∈ Set.Ioi 0 from one_pos)
    (by positivity : 0 ≤ d/D) (sub_nonneg.mpr ((div_le_one b).mpr j))
    (by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at l
  have z : d / D * (t/d) + (1-d/D) ≤ r/D := by
    rw [show d / D * (t/d) + (1-d/D) = (D-d+t)/D by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith only [f]) b.le
  have y : 0 < d / D * (t/d) + (1-d/D) := add_pos_of_pos_of_nonneg (by positivity)
    (sub_nonneg.mpr ((div_le_one b).mpr j))
  have v := l.trans (Real.log_le_log y z)
  rw [Real.log_div p.ne' k.ne'] at v
  rw [← Real.log_le_log_iff (by norm_num) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_exp,Real.log_one]
  have a := mul_le_mul_of_nonneg_left (twice k j)
    (Real.log_nonneg ((one_le_div p).mpr q))
  rw [Real.log_div k.ne' p.ne'] at a ⊢
  linarith only [v,a]

end RayProduct

end
end MandelbrotArea.Periods.Surgery
