module

public import MandelbrotArea.RadialSumReciprocalNormalized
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
# Preservation of the contact and contraction of the transition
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

public theorem contact_data (U : ↑components) (v : Turn) :
    normalized (U,v) 1 = 0 ∧ HasDerivAt (normalized (U,v)) (-1) 1 := by
  have h := branch_contact U v
  have b := parent_nonzero h
  have y := Complex.ofReal_ne_zero.mpr (ratio_positive v).ne'
  have r : parentBranch U v 1 ≠ 0 := h.attachment.trans_ne b
  constructor
  · simp [normalized,value,h.attachment,mul_inv_cancel₀ b]
  have g := ((hasDerivAt_const (1:ℂ) (1:ℂ)).sub
    ((h.regular.differentiableAt.hasDerivAt.inv r).const_mul v.val)).const_mul (ratio v:ℂ)⁻¹
  refine g.congr_deriv ?_
  rw [h.attachment,tangent_deriv h]
  field_simp
  ring

public theorem compare (U : ↑components) (v : Turn) (h : z ∈ ball (0:ℂ) 1) :
    (1+(ratio v:ℂ)/2*transition v (parentBranch U v) z)*normalized (U,v) z =
      transition v (parentBranch U v) z := by
  have c := branch_contact U v
  have b := (transition_ne c h).2
  have r := norm_pos_iff.mp (zero_lt_one.trans (c.outside z h))
  have y := Complex.ofReal_ne_zero.mpr (ratio_positive v).ne'
  simp only [transition,normalized,value]
  field_simp
  ring

public theorem smaller (U : ↑components) (v : Turn) (h : z ∈ ball (0:ℂ) 1) :
    ‖normalized (U,v) z‖ ≤ ‖transition v (parentBranch U v) z‖ := by
  let T := transition v (parentBranch U v) z
  have a : 0 ≤ T.re := transition_range (branch_contact U v) h
  have t := ratio_positive v
  have j : 1 ≤ ‖1+(ratio v:ℂ)/2*T‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.one_re,div_mul_eq_mul_div,Complex.div_ofNat_re,
      Complex.re_ofReal_mul]
    exact le_add_of_nonneg_right (by positivity)
  have k := mul_le_mul_of_nonneg_right j (norm_nonneg (normalized (U,v) z))
  rw [one_mul,← norm_mul] at k
  exact k.trans_eq (congrArg norm (compare U v h))

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
