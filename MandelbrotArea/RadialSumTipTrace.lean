module

public import MandelbrotArea.RadialSumLags
public import MandelbrotArea.RecoverZeros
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
# A holomorphic test of every multiplier chart at every multiple of its period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Tip

open RadialSum.Affine Spectrum Susceptibility

public lemma length_eq (U : ↑components) : duration (central U).val = period U := by
  rw [cycle,index,central_spec,Nat.sub_add_cancel (period_pos U)]

public lemma inject_central : Injective central := (show LeftInverse componentOf central
  from central_spec).injective

public theorem root_image (n : ℕ) :
    (families (n+1)).image central = Susceptibility.roots n := by
  ext a
  rw [Finset.mem_image,root_iff]
  constructor
  · rintro ⟨U,h,rfl⟩
    rw [length_eq]
    exact (families_iff (Nat.succ_pos n)).mp h
  · refine fun h ↦ ⟨componentOf a, (families_iff (Nat.succ_pos n)).mpr ?_,center_identity a⟩
    rwa [← length_eq,center_identity]

public theorem families_card (n : ℕ) : (families (n+1)).card = 2^n := by
  rw [← Finset.card_image_of_injective _ inject_central,root_image,Recovery.roots_card]

public lemma near_center (U : ↑components) :
    (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
  mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
    (fun _ hz ↦ (restrict U hz).symm)

public lemma germ (U : ↑components) : AnalyticAt ℂ (extended U) 0 :=
  ((inverseBranch (central U)).analytic 0 (mem_ball_self one_pos)).congr (near_center U)

public theorem trace_zero (h : i < n) :
    ∑ U ∈ families (n+1), (period U : ℂ) *
      coeff (fun z ↦ (extended U z)^i * deriv (extended U) z)
        ((n+1)/period U - 1) = 0 := by
  have t := moments h.le
  rw [ite_eq_right h.ne,assemble (f := fun z ↦ z^i) (fun _ _ ↦ analyticAt_id.pow i),
    ← root_image,Finset.sum_image inject_central.injOn] at t
  refine (Finset.sum_congr rfl fun U _ ↦ ?_).trans t
  rw [Susceptibility.kernel,length_eq]
  congr 1
  refine coeff_congr ?_ _
  filter_upwards [near_center U,(near_center U).deriv] with z e d
  simp only [e,d]

@[expose] public def probe (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  f z ^ n * (f z + 2) * deriv f z

public lemma probe_germ (h : AnalyticAt ℂ f 0) (n : ℕ) :
    AnalyticAt ℂ (probe n f) 0 :=
  ((h.fun_pow n).fun_mul (h.fun_add analyticAt_const)).fun_mul h.deriv

public lemma probe_coeff (h : AnalyticAt ℂ f 0) (n i : ℕ) :
    coeff (probe n f) i =
    coeff (fun z ↦ f z ^ (n+1) * deriv f z) i +
      2 * coeff (fun z ↦ f z ^ n * deriv f z) i := by
  have e : probe n f = fun z ↦ f z ^ (n+1) * deriv f z + 2 * (f z ^ n * deriv f z) :=
    funext fun z ↦ by rw [probe,pow_succ]; ring
  rw [e,coeff_add ((h.fun_pow _).fun_mul h.deriv) (analyticAt_const.fun_mul ((h.fun_pow _).fun_mul h.deriv)),
    Reversion.scale ((h.fun_pow _).fun_mul h.deriv)]

@[expose] public def channel (n : ℕ) (U : ↑components) :=
  (period U : ℂ) * coeff (probe n (extended U)) ((n+3)/period U - 1) /
    ((n+3:ℂ)*4^(n+1))

public theorem channel_zero (n : ℕ) :
    ∑ U ∈ families (n+3), channel n U = 0 := by
  simp only [channel,probe_coeff (germ _),mul_add,mul_left_comm (period _ : ℂ) 2,
    ← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [trace_zero (show n+1 < n+2 by omega),trace_zero (show n < n+2 by omega)]
  simp

end Tip

end
end MandelbrotArea.Periods.RadialSum
