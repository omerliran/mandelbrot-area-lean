module

public import MandelbrotArea.RadialSumReciprocalRanges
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

/-!
# Effective area comparison and a full inverse-frequency error bound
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

public lemma window {N : ℝ} (Q : 0 < q) (h : q < orderOf v.val)
    (d : 16*N ≤ δ*q^2) (a : (j:ℝ) ≤ N) :
    16*(j:ℝ)*ratio v ≤ δ :=
  order_window Q h ((mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 16)).trans d) le_rfl

public theorem low (g : BoundedCollar U δ M) (Q : 0 < q) (d : 16*(n:ℝ) ≤ δ*q^2)
    (F : Finset (Turn × ℕ)) (h : ∀ x ∈ F, q < orderOf x.1.val ∧ 0 < x.2 ∧ x.2 ≤ n) :
    (∑ x ∈ F, |correction U x.1 x.2|) ≤ 736*π*M^2*n^3/(q:ℝ)^4 := by
  have k := two_ranges (D:=fun v j ↦ if j ≤ n then |correction U v j| else 0)
    g Q (show 0 < 4 by decide) (show 0 ≤ 2944*π*M^2*(n:ℝ)^2 by positivity)
    le_rfl (Nat.cast_nonneg n) (by
      intro v a j _ b
      rw [ite_eq_left (Nat.cast_le.mp b)]
      exact (correction_bound g (window Q a d b)).trans (by
        have : 0 ≤ discount 6 v := by unfold discount; positivity
        change _ ≤ _ * discount 6 v
        gcongr)) (by
      intro v j p
      rw [ite_eq_right (not_le.mpr (Nat.cast_lt.mp p)),zero_mul]) F
    (fun x e ↦ ⟨(h _ e).1,(h _ e).2.1⟩)
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun x e ↦ (ite_eq_left (h x e).2.2).symm)))
    (k.trans_eq ?_)
  push_cast
  ring

public theorem weighted (g : BoundedCollar U δ M) (Q : 0 < q) {N : ℝ}
    (u : 0 < N) (d : 16*N ≤ δ*q^2)
    (F : Finset (Turn × ℕ)) (h : ∀ x ∈ F, q < orderOf x.1.val ∧ 0 < x.2) :
    (∑ x ∈ F, |correction U x.1 x.2| / x.2) ≤
      736*π*M^2*N^2/(q:ℝ)^4 + budget U M/N := by
  refine (two_ranges (D:=fun v j ↦ |correction U v j|/j)
    g Q (show 0 < 4 by decide) (show 0 ≤ 2944*π*M^2*N by positivity)
    (show 0 ≤ 1/N by positivity) u.le ?_ ?_ F h).trans_eq ?_
  · intro v a j l b
    rw [div_le_iff₀ (by positivity : 0 < (j:ℝ))]
    refine (correction_bound g (window Q a d b)).trans ?_
    have p : 0 ≤ discount 6 v := by unfold discount; positivity
    change _ ≤ _ * discount 6 v * j
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ 2944*π*M^2*discount 6 v*j
      by positivity)]
  · intro v j b
    rw [one_div,inv_mul_eq_div]
    have p : 0 ≤ modeArea U v j := by rw [Quadratic.mode_eq]; positivity
    have r : 0 ≤ projected U v j := by unfold projected; positivity
    refine div_le_div₀ (add_nonneg p r) ?_ u b.le
    rw [correction]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg p,abs_of_nonneg r])
  push_cast
  ring

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
