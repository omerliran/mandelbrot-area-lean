module

public import MandelbrotArea.RadialSumWeightedSecant
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A unique zero under an explicit area ceiling
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
@[expose] public def testValue (t : ℝ) :=
  (masses 0 0-base)/t + masses 1 t-line t

public theorem rescaled (a : 0 < t) (b : t ≤ 1) :
    masses 0 t-reference t = t*testValue t := by
  rw [areas_step a.le b 0,reference_eq b,testValue,mul_sub,mul_add,mul_div_cancel₀ _ a.ne']
  ring

public theorem value_at_one : testValue 1 = volume.real attracting - constantPart := by
  have v := rescaled zero_lt_one (le_refl 1)
  rw [one_mul,total,one_value] at v
  linarith only [v]

public theorem value_secant (a : 0 < s) (b : s < t) (d : t ≤ 1) :
    (1-s)*testValue t <
      (1-t)*testValue s+(t-s)*(testValue 1+0.001) := by
  have f := strict_secant a.le b.le d
  have g := reciprocal_secant a b.le d base_excess.le
  have h := mul_lt_mul_of_pos_left (margin a.le b.le d) (sub_pos.mpr b)
  have e := line_secant b.le d
  unfold testValue
  rw [div_one]
  linarith only [f,g,h,e]

public theorem remains_negative (u : volume.real attracting ≤ 1.50682)
    (a : 0 < s) (b : s < t) (d : t ≤ 1) (h : change s ≤ 0) : change t < 0 := by
  have k := b.le.trans d
  have e := (same_sign a.le k).1.mp h
  rw [rescaled a k] at e
  have f : testValue s ≤ 0 := by
    apply (mul_le_mul_iff_right₀ a).mp
    rwa [mul_zero]
  have j : testValue 1+0.001 < 0 := by
    rw [value_at_one]
    linarith only [u,Candidate.constant_bounds.1]
  have g : testValue t < 0 := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr (b.trans_le d))).mp
    rw [mul_zero]
    exact (value_secant a b d).trans_le (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr d) f)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b.le) j.le))
  apply (same_sign (a.trans b).le d).2.mpr
  rw [rescaled (a.trans b) d]
  exact mul_neg_of_pos_of_neg (a.trans b) g

public theorem unique_zero (u : volume.real attracting ≤ 1.50682) :
    ∃! t : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ change t = 0 := by
  have h : change 1 < 0 := by
    apply (same_sign zero_le_one le_rfl).2.mpr
    rw [total,one_value]
    linarith only [u,Candidate.constant_bounds.1]
  rw [finish] at h
  obtain ⟨z,i,g⟩ := crossing h
  refine ⟨z,⟨i,g⟩,?_⟩
  rintro t ⟨l,q⟩
  rcases lt_trichotomy t z with m|m|m
  · exact (g.not_lt (remains_negative u l.1 m i.2.le q.le)).elim
  · exact m
  exact (q.not_lt (remains_negative u i.1 m l.2.le g.le)).elim

public theorem either_unique
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ∈
      ({Candidate.radial,Candidate.Parity.oddRadial} : Set ℂ)) :
    ∃! t : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ change t = 0 :=
  unique_zero (le_trans (trial_window h).2 (by norm_num))

public theorem zero_radial (a : 0 ≤ t) (b : t ≤ 1) (e : change t = 0) :
    HasSum (fun z : {z : ℂ | ‖z‖ = 1} ↦ ((t ^ indexAt z.val : ℝ):ℂ) * scaledRadial z.val)
      (-2 * ((3*π/8+reference t : ℝ):ℂ)) := by
  simpa only [reference,e,mul_zero,add_zero] using radial_formula a b

public theorem comparison_iff (a : 0 ≤ t) (b : t ≤ 1) :
    (∑' z : {z : ℂ | ‖z‖ = 1}, ((t ^ indexAt z.val : ℝ):ℂ) * scaledRadial z.val) =
      -2 * ((3*π/8+reference t : ℝ):ℂ) ↔ change t = 0 := by
  rw [(dyadic a b).tsum_eq,mul_right_inj' (by norm_num : (-2:ℂ) ≠ 0),
    Complex.ofReal_inj,add_right_inj,← show outside t = amount (tune 2 t) from rfl,
    ← masses_zero t,← sub_eq_zero,difference a b]
  exact mul_eq_zero_iff_left (div_pos (scale_pos b) (gap_pos b)).ne'

public theorem unique_comparison (u : volume.real attracting ≤ 1.50682) :
    ∃! t : ℝ, t ∈ Ioo (0:ℝ) 1 ∧
      (∑' z : {z : ℂ | ‖z‖ = 1}, ((t ^ indexAt z.val : ℝ):ℂ) * scaledRadial z.val) =
        -2 * ((3*π/8+reference t : ℝ):ℂ) := by
  obtain ⟨t,⟨v,e⟩,w⟩ := unique_zero u
  refine ⟨t,⟨v,(comparison_iff v.1.le v.2.le).mpr e⟩,?_⟩
  rintro s ⟨i,m⟩
  exact w s ⟨i,(comparison_iff i.1.le i.2.le).mp m⟩

end Weighted

end
end MandelbrotArea.Periods.RadialSum
