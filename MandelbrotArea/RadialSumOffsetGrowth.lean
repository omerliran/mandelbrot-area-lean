module

public import MandelbrotArea.RadialSumOffsetInitial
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
# A uniform exterior disk for all rational row functions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

open Project (Label)

public lemma branch_bound (u : ↑centers) (i k : ℕ) :
    ‖coeff (fun z ↦ (inverseBranch u).g z ^ i) k‖ ≤ 2^i := by
  obtain ⟨p,v,rfl⟩ := Project.asNode u
  let V := v.val
  have y : (fun z ↦ (inverseBranch (central V)).g z ^ i) =ᶠ[𝓝 0] fun z ↦ (extended V z)^i :=
    (Tip.near_center V).pow_const i
  rw [coeff_congr y]
  have h : AnalyticOnNhd ℂ (fun z ↦ (extended V z)^i) (closedBall 0 1) :=
    fun _ e ↦ (at_circle V (mem_closedBall_zero_iff.mp e)).fun_pow _
  have d : DiffContOnCl ℂ (fun z ↦ (extended V z)^i) (ball 0 1) :=
    (h.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one d
    (fun z e ↦ (norm_pow (extended V z) i).le.trans
      (pow_le_pow_left₀ (norm_nonneg _) (Spectrum.disk_bound V (mem_sphere_zero_iff_norm.mp e)) _))
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
  exact b.trans_eq (by ring)

public theorem channel_bound (n j : ℕ) :
    ‖channel n j‖ ≤ 2^(n+1)*2^j := by
  rw [Project.channel,trace_moments,div_mul_eq_mul_div,
    div_right_comm,mul_div_cancel_left₀ _ (number n),norm_div,← Nat.cast_succ,Complex.norm_natCast]
  refine (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos j)).trans ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ ↦ branch_bound u _ _).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Recovery.roots_card,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

@[expose] public def radius := 4*‖Split.weight‖

public lemma positive : 0 < radius := by
  have e := norm_pos_iff.mpr Split.nonzero.1
  unfold radius
  positivity

public lemma weight_eq : ‖1-Split.weight‖ = ‖Split.weight‖ := by
  rw [← Split.reflection,Complex.norm_conj]

public lemma radius_sq : radius^2 = 32 := by
  have e : Split.weight*(1-Split.weight)=2 := by linear_combination -Split.relation
  have t := congrArg norm e
  rw [norm_mul,weight_eq,Complex.norm_ofNat] at t
  rw [radius,mul_pow,sq ‖Split.weight‖,t]
  norm_num

public lemma site_bound (t : Label) : ‖Project.site t‖ ≤ radius := by
  have e (u : ↑centers) : ‖u.val‖ ≤ 2 :=
    critical_bound (component_sub (componentOf u) (center_mem u)) 0
  rw [Project.site,Split.project]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,weight_eq,radius]
  exact (add_le_add (mul_le_mul_of_nonneg_left (e _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (e _) (norm_nonneg _))).trans_eq (by ring)

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
