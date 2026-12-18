module

public import MandelbrotArea.RadialSumRotated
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
# The energy of the sum of two rotated charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open Lauricella

public abbrev Fiber := lp (fun _ : ℕ ↦ ℂ) 2

public lemma fiber_total (x : Fiber) : HasSum (fun i ↦ ‖x i‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (by norm_num) x

public lemma mem_fiber (f : ℕ → ℂ) (h : Summable fun i ↦ ‖f i‖^2) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa using h

@[expose] public def lineEntry (U : ↑components) (a : ℂ) (i : ℕ) :=
  a^(i+1) * (scale i * modes U i)

public lemma line_sum (U : ↑components) (h : Angle a) :
    HasSum (fun i ↦ ‖lineEntry U a i‖^2) (volume.real U.val) := by
  have e := (hasSum_nat_add_iff' 1).mpr (Collar.area_sum U)
  rw [Finset.sum_range_one,show centerTerm (central U) 0 = 0 by simp [centerTerm],sub_zero] at e
  refine e.congr_fun fun i ↦ ?_
  simp only [lineEntry,norm_mul,norm_pow,h.unit,one_pow,one_mul,mul_pow,scale_square,modes_term]
  ring

@[expose] public def line (U : ↑components) (h : Angle a) : Fiber :=
  ⟨lineEntry U a,mem_fiber _ (line_sum U h).summable⟩

public theorem line_norm (U : ↑components) (h : Angle a) :
    ‖line U h‖^2 = volume.real U.val := (fiber_total _).unique (line_sum U h)

public lemma taylor_add (u : AnalyticAt ℂ f 0) (v : AnalyticAt ℂ g 0) (n : ℕ) :
    taylor (f+g) n = taylor f n + taylor g n := by
  rw [taylor,taylor,taylor,iteratedDeriv_add u.contDiffAt v.contDiffAt,add_div]

public lemma rotate_center (U : ↑components) (a : ℂ) :
    AnalyticAt ℂ (rotate U a) 0 :=
  (at_circle U (by simp : ‖a*(0:ℂ)‖ ≤ 1)).comp
    (show AnalyticAt ℂ (fun z ↦ a*z) 0 from analyticAt_const.mul analyticAt_id)

public lemma line_taylor (U : ↑components) (h : Angle a) (i : ℕ) :
    line U h i = scale i * ((i+1:ℂ) * taylor (rotate U a) (i+1)) := by
  have e : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (restrict U hz).symm)
  change lineEntry U a i = _
  rw [lineEntry,modes_link,coefficient,e.iteratedDeriv_eq,rotate_taylor,taylor]
  ring

public lemma energy_of_entry (i : ℕ) (z : ℂ) :
    ‖scale i * ((i+1:ℂ)*z)‖^2 = π*(i+1:ℝ)*‖z‖^2 := by
  rw [norm_mul,mul_pow,scale_square,norm_mul,mul_pow,
    show ‖(i+1:ℂ)‖ = (i+1:ℝ) by simpa using Complex.norm_natCast (i+1)]
  field_simp

public theorem combined (U V : ↑components) (h : Angle a) (g : Angle b) :
    HasSum (energy (rotate U a + rotate V b)) (‖line U h + line V g‖^2) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,show energy _ 0 = 0 by simp [energy],sub_zero]
  refine (fiber_total _).congr_fun fun i ↦ ?_
  rw [energy,Nat.cast_add,Nat.cast_one,lp.coeFn_add,Pi.add_apply,line_taylor,line_taylor,
    ← mul_add,← mul_add,← taylor_add (rotate_center U a) (rotate_center V b),energy_of_entry]

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
