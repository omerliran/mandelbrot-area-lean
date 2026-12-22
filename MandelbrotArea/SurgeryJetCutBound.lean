module

public import MandelbrotArea.SurgeryJetCutExtract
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A uniform bound on the logarithmic primitive
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace JetCut
open Real (circleAverage)
open CircuitJet
open RadialSum.LogMean.Variance (monomial)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- The contribution of the first n terms is bounded independently of n. -/
public lemma geometric (p : 0 ≤ s) (q : s < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i:ℝ)+3)*s^i ≤ 3/(1-s)^2 := by
  have b := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖s‖ < 1 by rwa [Real.norm_of_nonneg p])).add
      ((hasSum_geometric_of_lt_one p q).mul_left 3)
  simp only [← add_mul] at b
  apply ((b.summable.sum_le_tsum (Finset.range n) (fun i _ ↦ by positivity)).trans_eq
    b.tsum_eq).trans
  have y : 0 < 1-s := sub_pos.mpr q
  field_simp
  linarith

public theorem primitive_bound (p : 0 ≤ s) (q : s < 1) (v : 0 ≤ L) (m : ‖z‖ ≤ s)
    (b : ∀ i < n, ‖logarithmic f i‖ ≤ ((i:ℝ)+1)*((i:ℝ)+3)*L) :
    ‖primitive f n z‖ ≤ (3/(1-s)^2) * L := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (geometric p q n) v))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i h ↦ ?_
  have u := b i (Finset.mem_range.mp h)
  rw [norm_mul,norm_pow,norm_div,show ‖(i+1:ℂ)‖=(i+1:ℝ) by
    simpa using Complex.norm_natCast (i+1)]
  have a := (pow_le_pow_left₀ (norm_nonneg _) m (i+1)).trans
    (pow_le_pow_of_le_one p q.le (Nat.le_succ i))
  refine (mul_le_mul a (div_le_div_of_nonneg_right u (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp
end JetCut

end
end MandelbrotArea.Periods.Surgery
