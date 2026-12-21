module

public import MandelbrotArea.RadialSumPackedForms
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# Divisor formulas for every exponent and frequency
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

@[expose] public def divisorial (p n : ℕ) : ℝ :=
  if n = 0 then zeta (p-1) else ∑ q ∈ n.divisors, 1/(q:ℝ)^(p-1)

@[expose] public def frequency (p n : ℕ) : ℝ :=
  divisorial p n / zeta p - 1

public lemma named_divisorial (h : 3 ≤ p) (n : ℕ) : Named (divisorial p n:ℂ) := by
  rw [divisorial]
  split
  · exact named_real _ (express_zeta (by omega))
  rw [Complex.ofReal_sum]
  apply named_sum
  intro q m
  have y : 0 < q := Nat.pos_of_mem_divisors m
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast]
  exact named_div named_one (named_pow (named_nat q) _) (pow_ne_zero _ (Nat.cast_ne_zero.mpr y.ne'))

public lemma named_frequency (h : 3 ≤ p) (n : ℕ) : Named (frequency p n:ℂ) := by
  rw [frequency,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one]
  exact named_sub (named_div (named_divisorial h n) (named_real _ (express_zeta (by omega)))
    (Complex.ofReal_ne_zero.mpr (zeta_pos (by omega)).ne')) named_one

public lemma divisorial_sum (h : 3 ≤ p) (n : ℕ) :
    HasSum (fun q : ℕ ↦ if q ∣ n then 1/(q:ℝ)^(p-1) else 0) (divisorial p n) := by
  by_cases b : n = 0
  · simp only [b,dvd_zero,ite_true,divisorial]
    exact zeta_sum (by omega)
  rw [divisorial,ite_eq_right b]
  convert hasSum_sum_of_ne_finset_zero
    (s:=n.divisors) (f:=fun q : ℕ ↦ if q ∣ n then 1/(q:ℝ)^(p-1) else 0)
    (fun q x ↦ ite_eq_right (fun e ↦ x (Nat.mem_divisors.mpr ⟨e,b⟩))) using 1
  exact Finset.sum_congr rfl fun q m ↦ (ite_eq_left (Nat.mem_divisors.mp m).1).symm
  infer_instance

public theorem cosines (h : 3 ≤ p) (n : ℕ) :
    HasSum (fun v : Turn ↦ discount p v * (v.val^n).re) (frequency p n) := by
  have t : HasSum (fun v : Turn ↦ discount p v * (2*slope (v.val^n)))
      ((zeta (p-1)-divisorial p n)/zeta p) := by
    apply power_filter (F:=fun w ↦ 2*slope (w^n)) (by omega)
      (fun w ↦ by unfold slope; positivity)
    refine ((zeta_sum (by omega : 1 < p-1)).sub (divisorial_sum h n)).congr_fun ?_
    intro q
    rcases q.eq_zero_or_pos with rfl|b
    · simp [zero_pow (show p ≠ 0 by omega),zero_pow (show p-1 ≠ 0 by omega)]
    have a : (q:ℝ)^p = (q:ℝ)^(p-1)*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [width_sum b,a]
    split <;> simp
    field_simp
  have a : frequency p n = mass p - ((zeta (p-1)-divisorial p n)/zeta p) := by
    have u := zeta_pos (by omega : 1 < p)
    unfold frequency mass
    field_simp
    ring
  rw [a]
  refine ((discount_sum h).sub t).congr_fun fun v ↦ ?_
  rw [slope_eq (by rw [norm_pow,unit_norm,one_pow])]
  ring

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
