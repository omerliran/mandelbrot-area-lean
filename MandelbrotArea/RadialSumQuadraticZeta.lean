module

public import MandelbrotArea.RadialSumAngles
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Zeta factors for the angular moments of satellite derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

@[expose] public def zeta (p : ℕ) : ℝ := ∑' n : ℕ, 1/(n:ℝ)^p

public lemma zeta_sum (h : 1 < p) :
    HasSum (fun n : ℕ ↦ 1/(n:ℝ)^p) (zeta p) :=
  (Real.summable_one_div_nat_pow.mpr h).hasSum

public lemma zeta_cast (h : 1 < p) :
    (zeta p : ℂ) = riemannZeta p := by
  simp only [zeta,Complex.ofReal_tsum,zeta_nat_eq_tsum_of_gt_one h,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_natCast]

public lemma zeta_one (h : 1 < p) : 1 ≤ zeta p := by
  have v := (zeta_sum h).summable.le_tsum 1 (fun _ _ ↦ by positivity)
  simpa only [Nat.cast_one,one_pow,div_one,(zeta_sum h).tsum_eq] using v

public lemma zeta_pos (h : 1 < p) : 0 < zeta p := zero_lt_one.trans_le (zeta_one h)

public lemma zeta_mono (h : 1 < p) (e : p ≤ q) : zeta q ≤ zeta p := by
  refine hasSum_le ?_ (zeta_sum (h.trans_le e)) (zeta_sum h)
  intro n
  rcases n.eq_zero_or_pos with rfl|a
  · simp [zero_pow (show p ≠ 0 by omega),zero_pow (show q ≠ 0 by omega)]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast a : 1 ≤ (n:ℝ)) e)

@[expose] public def mass (p : ℕ) := (zeta (p-1) - zeta p)/zeta p
@[expose] public def cosine (p : ℕ) := 1/zeta p-1

public lemma mass_lt (h : 3 ≤ p) : mass p < 1 := by
  have d : zeta 2 = π^2/6 := (zeta_sum (by decide : 1 < 2)).unique hasSum_zeta_two
  have g : zeta (p-1) < 2 := by
    apply lt_of_le_of_lt (zeta_mono (by decide : 1 < 2) (by omega))
    rw [d]
    nlinarith only [Real.pi_lt_d2,Real.pi_pos]
  have y : 1 < p := by omega
  rw [mass,div_lt_iff₀ (zeta_pos y)]
  linarith only [g,zeta_one y]


end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
