module

public import MandelbrotArea.RadialSumCutTubeWindow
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A disk integral of the Cauchy transform gives a positive part
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Tube

variable {t h : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X D : α → ℂ}

public lemma multiply (h : 0 ≤ r) (z : ℂ) :
    z * potential r z = (π:ℂ) * (↑(min r ‖z‖):ℂ)^2 := by
  by_cases d : z = 0
  · simp [d,min_eq_right h]
  rw [potential,mul_left_comm z,mul_inv_cancel₀ d,mul_one]

public lemma truncate (h : 0 ≤ r) (z : ℂ) :
    r^2 - (min r ‖z‖)^2 = max (r^2-‖z‖^2) 0 := by
  rcases le_total r ‖z‖ with l|l
  · rw [min_eq_left l,sub_self,max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ h l _))]
  rw [min_eq_right l,max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) l _))]

public theorem kernel_integral (h : 0 ≤ r) (z : ℂ) :
    (∫ b in ball (0:ℂ) r, b * (b-z)⁻¹) = (π:ℂ) * ↑(max (r^2-‖z‖^2) 0) := by
  have d : ∀ᵐ b : ℂ ∂volume, b ≠ z := ae_iff.mpr (by simp)
  have a : (fun b : ℂ ↦ b * (b-z)⁻¹) =ᵐ[volume]
      (fun b ↦ 1-z*(z-b)⁻¹) := by
    filter_upwards [d] with b u
    rw [←neg_sub b z,inv_neg]
    have e := sub_ne_zero.mpr u
    field_simp
    ring
  have i := ((kernel_bound r (le_refl ‖z‖)).1.integrable).const_mul z
  rw [integral_congr_ae (ae_restrict_of_ae a),integral_sub (integrableOn_const (by finiteness)).integrable i,
    setIntegral_const,ball_real h,Complex.real_smul,mul_one,integral_const_mul,
    integral_potential h,multiply h,←truncate h]
  push_cast
  ring

@[expose] public def disk (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :=
  ∫ z in ball (0:ℂ) r, z * f (z+c)

@[expose] public def pole (z b : ℂ) := (b-z)⁻¹

@[expose] public def shell (f : ℂ → ℂ) (t : ℝ) (n : ℕ) :=
  (disk f (center t n) (outer t n (width n)) - disk f (center t n) (outer t n 0)) /
    ((π:ℂ) * width n)

@[expose] public def integral (f : ℂ → ℂ) (t : ℝ) (n : ℕ) :=
  shell f t n - shell f 0 n

public lemma disk_pole (z c : ℂ) (h : 0 ≤ r) :
    disk (pole z) c r = (π:ℂ) * ↑(max (r^2-‖z-c‖^2) 0) := by
  rw [disk,←kernel_integral h]
  refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
  change b * (b+c-z)⁻¹ = b * (b-(z-c))⁻¹
  rw [sub_sub_eq_add_sub]

public lemma disk_outer (z : ℂ) (t : ℝ) (n : ℕ) (e : 0 ≤ h) :
    disk (pole z) (center t n) (outer t n h) = (π:ℂ) * ↑(max (ramp t n z+h) 0) := by
  rw [disk_pole _ _ (show 0 ≤ outer t n h from Real.sqrt_nonneg _),subtract t n z e]

public lemma shell_pole (z : ℂ) (t : ℝ) (n : ℕ) :
    shell (pole z) t n = (step n (ramp t n z):ℂ) := by
  rw [shell,disk_outer _ _ _ (width_pos n).le,disk_outer _ _ _ le_rfl,add_zero,step]
  push_cast
  have d : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [←mul_sub,mul_div_mul_left _ _ d]

public theorem integral_pole (z : ℂ) (t : ℝ) (n : ℕ) :
    integral (pole z) t n = mask t n z := by
  rw [integral,shell_pole,shell_pole,mask,Complex.ofReal_sub]

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
