module

public import MandelbrotArea.RadialSumAnnulusLogSum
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!
# Auxiliary repelling maps at arbitrarily large orders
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
variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}

public lemma real_height (e : Edge) (m : z ∈ ball (0:ℂ) 1) :
    (height e z).re = Real.log ‖raw e z‖ := by
  have a := Classical.choose_spec (log_exists e)
  have b : ‖raw e 1‖ = 1 := by
    have y := branch_contact e.1 e.2
    rw [raw,y.attachment,y.unit]
  have r : (branchLog e 1).re = 0 := by
    change (Classical.choose (log_exists e) 1).re = 0
    rw [a.2.2.1,Complex.log_re,b,Real.log_one]
  rw [height,Complex.sub_re,r,sub_zero,height_eq e m,Complex.norm_exp,Real.log_exp]

public lemma height_strip (e : Edge) (m : z ∈ ball (0:ℂ) 1) :
    0 < (height e z).re ∧ (height e z).re ≤ period e.1 * Real.log 4 := by
  have a := raw_range e m
  rw [real_height e m,← Real.log_pow]
  exact ⟨Real.log_pos a.1, Real.log_le_log (one_pos.trans a.1) a.2⟩

/-- Linear perturbations of 1 with the right slope for order q*n. -/
@[expose] public def probe (e : Edge) (n : ℕ) (z : ℂ) :=
  1 + height e z / (n:ℂ)^2

public theorem probe_repels (e : Edge) (l : 0 < n) :
    Repels (probe e n) 1 (orderOf e.2.val * n) := by
  have r := height_root e
  have b := e.2.property
  have m : 1 < orderOf e.2.val * n := b.trans_le (Nat.le_mul_of_pos_right _ l)
  refine ⟨norm_one,m,fun z s ↦ analyticAt_const.add ((height_analytic _ _ s).div_const),
    ?_,analyticAt_const.add (r.2.1.div_const),?_,?_⟩
  · intro z h
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    have a := (height_strip e h).1
    rw [probe,Complex.add_re,Complex.one_re,← Complex.ofReal_natCast,
      ← Complex.ofReal_pow,Complex.div_ofReal_re]
    exact lt_add_of_pos_right _ (by positivity)
  · rw [probe,r.1,zero_div,add_zero]
  have p : 0 < orderOf e.2.val := zero_lt_one.trans b
  have d := ((r.2.1.differentiableAt.hasDerivAt.div_const ((n:ℂ)^2)).const_add 1).deriv
  change deriv (probe e n) 1 = _ at d
  rw [d,r.2.2,ratio,discount]
  push_cast
  field_simp
  rw [div_self (mul_ne_zero (Nat.cast_ne_zero.mpr p.ne') (Nat.cast_ne_zero.mpr l.ne'))]

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
