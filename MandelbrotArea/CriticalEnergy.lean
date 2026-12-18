module

public import MandelbrotArea.CriticalPacking
public import MandelbrotArea.Density
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A logarithmic bound for the relative critical derivatives
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n i j k l q : ℕ} {R r B δ L C A t : ℝ}
  {I J : Finset ℕ}

open Expansion Julia Envelope Recurrence Rigidity.Moving

@[expose] public def logWidth (B : ℝ) :=
  Real.log (B^2+4) - Real.log (B^2)

public lemma width_pos (p : 0 < B) : 0 < logWidth B :=
  sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))

namespace Inner
variable (d : Inner c n R δ)
include d

public theorem energy (s : c ∈ M) (p : 0 < B) (b : clearance c n B) :
    ∑ i ∈ Finset.range n, (share c n R δ i / ‖critical i c‖)^2 ≤
      2 * logWidth B := by
  have l (i) (m : i ∈ Finset.range n) := Finset.mem_range.mp m
  have r := (d.radial l).log_bound (sq_pos_of_pos p)
  have y : 0 ≤ ∑ i ∈ Finset.range n, share c n R δ i ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have t := d.total l (by norm_num : (0:ℝ) ≤ 2) (fun i _ ↦ critical_bound s i)
  have k := Real.log_le_log (add_pos_of_pos_of_nonneg (sq_pos_of_pos p) y)
    (show B^2 + ∑ i ∈ Finset.range n, share c n R δ i ^ 2 ≤ B^2+4 by linarith)
  have g : (∑ i ∈ Finset.range n, share c n R δ i ^ 2 / (B^2+‖critical i c‖^2)) ≤
      logWidth B := r.trans (sub_le_sub k le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i m
  have e := b _ (l i m)
  have u := p.trans_le e
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le e 2)
    (sq_nonneg (share c n R δ i))]

public theorem spherical (a : 0 < A) :
    ∑ i ∈ Finset.range n, (share c n R δ i * A / (A^2+‖critical i c‖^2))^2 ≤ 1 := by
  have t := (d.radial (I:=Finset.range n) (fun _ m ↦ Finset.mem_range.mp m)).sphere
    (sq_pos_of_pos a)
  refine le_trans (Finset.sum_le_sum ?_) t
  exact fun i _ ↦ le_of_eq (by rw [div_pow,mul_pow]; ring)

end Inner

end
end MandelbrotArea.Periods.Renorm.Visits
