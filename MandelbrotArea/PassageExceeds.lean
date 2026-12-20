module

public import MandelbrotArea.PassageChange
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
# Geometric progressions carry a coefficient block of inverse cubic size
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

public lemma scale (p : 16 ≤ k) : (1000:ℝ)*k ≤ 4^k := by
  suffices 1000*k ≤ 4^k by exact_mod_cast this
  induction k, p using Nat.le_induction with
  | base => norm_num
  | succ k p ih => rw [pow_succ]; omega

public lemma numerical (p : 16 ≤ k) :
    2/(4^k:ℝ)+2/(1000*k:ℝ)+4/(4^k:ℝ) < 1/(20*((2*k:ℕ):ℝ)) := by
  have a : 0 < k := by omega
  have f := scale p
  refine lt_of_le_of_lt (add_le_add
    (add_le_add_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) f) _)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) f)) ?_
  push_cast
  field_simp
  norm_num

public theorem exceeds (p : 16 ≤ k) :
    ∃ j : ℕ, let v := 2^j*k
             1/10^6 < (v:ℝ)^3 * block v := by
  by_contra! h
  obtain ⟨z,g,s,q⟩ := jump (k:=2*k) (by omega)
  have i : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have a := cut_mem (k:=2*k) (by omega)
  let w := (cut (2*k):ℂ)*z
  have v := remainder (by omega : 0 < k) (fun j ↦ le_of_not_gt (h j)) i s
  have x := (inverse_error g a.1 a.2.le).trans (decrease k)
  apply (numerical p).not_ge
  apply q.trans
  change ‖param z-param w‖ ≤ _
  rw [show param z-param w = (param z-z⁻¹-(param w-w⁻¹)) + (z⁻¹-w⁻¹) by ring]
  exact (norm_add_le _ _).trans (add_le_add v x)

end
end MandelbrotArea.Passage
