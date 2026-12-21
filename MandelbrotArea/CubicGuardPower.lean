module

public import MandelbrotArea.CubicGuardLocal
public import MandelbrotArea.SurgeryTerminalPackingRemainder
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

/-!
# Uniform shielding and the full power envelope at related returns
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test

/-- The radius factor lost in passing to an earlier shielded time
changes the constant in the power law, preserving its exponent. -/
public theorem transfer (d : Carve.Budget C) (b : 65536*limit C ≤ K)
    (s : InfiniteReturns c) (h : Chosen c K q n) (l : k ≤ n)
    (p : 1 ≤ L) (v : ‖critical k c‖ ≤ L*‖critical n c‖)
    (a : ∀ j ≤ k, ‖critical k c‖ ≤ L*‖critical j c‖) :
    Surgery.VariableDisk.Slope c k
      (256 * (16384*L)^((q:ℝ)*OrbitPower.exponent)) ((q:ℝ)*OrbitPower.exponent) := by
  intro j u
  have P := norm_pos_iff.mpr (s.no_center k)
  have Q := norm_pos_iff.mpr (s.no_center j)
  have g := zero_lt_one.trans_le p
  let r := ‖critical j c‖/‖critical k c‖
  have R : 0 < r := by unfold r; positivity
  have t : 1 ≤ L*r := by
    rw [show L*r = L*‖critical j c‖/‖critical k c‖ from (mul_div_assoc ..).symm,
      le_div_iff₀ P,one_mul]
    exact a j u.le
  have J : ‖critical j c‖ ≤ L*r*‖critical n c‖ := by
    have T := mul_le_mul_of_nonneg_left v R.le
    have Y : r*‖critical k c‖ = ‖critical j c‖ := div_mul_cancel₀ _ P.ne'
    linarith only [T,Y]
  have U := reciprocal d b s h (u.le.trans l) t J
  rw [← mul_assoc (16384:ℝ),Real.mul_rpow (by positivity) R.le,
    ← mul_assoc,Real.rpow_def_of_pos R,mul_comm (Real.log r)] at U
  exact U

public theorem shielded (d : Carve.Budget C) (b : 65536*limit C ≤ K) (q : ℕ) :
    ∃ B L A δ : ℝ, 1 ≤ B ∧ 2048 ≤ L ∧ 1 ≤ A ∧ 0 < δ ∧
    ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Chosen c K q n →
      ∃ i ≤ n, ‖critical i c‖ < 2048*‖critical n c‖ ∧
        ‖critical n c‖ ≤ L*‖critical i c‖ ∧
        δ ≤ ‖dyn c (i+1)‖ ∧ ‖dyn c (i+1)‖ ≤ L ∧ Gap.Shielded c i B ∧
        Surgery.VariableDisk.Slope c i A ((q:ℝ)*OrbitPower.exponent) := by
  have k : 1 ≤ K := by unfold limit at b; linarith only [d.1,b]
  obtain ⟨δ,e,D⟩ := floor d b q
  obtain ⟨B,L,Y,M,J⟩ := bounded k e
  obtain ⟨α,a,_,F⟩ := Gap.RigidReturn.Extension.base Y
  let T := max 2048 α⁻¹
  have P : 2048 ≤ T := le_max_left ..
  have W : 1 ≤ T := by linarith only [P]
  have U := Real.one_le_rpow (show (1:ℝ) ≤ 16384*T by linarith only [W])
    (mul_nonneg (Nat.cast_nonneg q) OrbitPower.exponent_pos.le)
  refine ⟨B,L,256*(16384*T)^((q:ℝ)*OrbitPower.exponent),δ,Y,M,
    by linarith only [U],e,?_⟩
  intro c n s h
  obtain ⟨i,l,H,G,o,u,z⟩ := J s h.exit (D s h)
  refine ⟨i,l,H,G,o,u,z,transfer d b s h l W (H.le.trans
    (mul_le_mul_of_nonneg_right P (norm_nonneg _))) ?_⟩
  intro j m
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  rw [le_inv_mul_iff₀ a]
  exact (F s.exceptional_mem.2 z).earlier j m
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
