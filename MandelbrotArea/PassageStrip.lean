module

public import MandelbrotArea.RadialSumLogDisk
public import MandelbrotArea.PointwiseSplit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Ray.Multibrot.Area

/-!
# Exterior passage between the main cardioid and the period-two disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

/-- The common boundary point of the main cardioid and the period-two disk. -/
@[expose] public def tip : ℂ := -3/4

public lemma contact : tip ∈ frontier M := by
  have p : tip ∈ closure bulb := by
    rw [bulb,closure_ball _ (by norm_num),mem_closedBall,dist_eq_norm,
      show tip-(-1) = 1/4 by unfold tip;ring]
    norm_num
  refine ⟨closure_mono bulb_subset p,?_⟩
  intro h
  obtain ⟨r,t,u⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨x,e,j⟩ := mem_closure_iff_nhds.mp p _ (ball_mem_nhds _ t)
  have f : x ∈ layer 2 := by rwa [layer_two]
  obtain ⟨b,v⟩ := ReturnRatio.belongs (show x ∈ attracting from mem_iUnion.mpr ⟨2,f.1⟩)
  have k := ReturnRatio.component_disk b u ⟨x,e,v⟩ (mem_ball_self t)
  have Y := period_spec _ k
  have E : period (componentOf b) = 2 :=
    by_contra fun w ↦ disjoint_left.mp (layer_disjoint w) (period_spec _ v) f
  rw [E,layer_two,bulb,mem_ball,dist_eq_norm,show tip-(-1) = 1/4 by unfold tip;ring] at Y
  norm_num at Y

public lemma contact_in : tip ∈ M := by
  rw [M_eq_multibrot]
  apply isCompact_multibrot.isClosed.closure_subset
  rw [← M_eq_multibrot]
  exact contact.1

public lemma strip (h : c ∉ M) : |((c-tip)⁻¹).re| ≤ 2 := by
  have u : c-tip ≠ 0 := sub_ne_zero.mpr fun k ↦ h (k.symm ▸ contact_in)
  let v := (c-tip)⁻¹
  have t : (c-tip)*v = 1 := mul_inv_cancel₀ u
  have e := RadialSum.LogMean.disk_constraint (c:=c) (fun k ↦ h (cardioid_subset k))
  have b : 1/4 ≤ ‖c-(-1)‖ := le_of_not_gt fun i ↦ h (bulb_subset (mem_ball.mpr (by rwa [dist_eq_norm])))
  have m : ‖v‖ ≤ ‖4+v‖ := by
    rw [show 4+v=4*(c-(-1))*v by unfold tip at t;linear_combination -4*t,
      norm_mul,norm_mul,Complex.norm_ofNat]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  have j : ‖4-6*v‖ ≤ ‖8-6*v‖ := by
    rw [show 4-6*v=(4*c-3)*v by unfold tip at t;linear_combination -4*t,
      show 8-6*v=(8*c)*v by unfold tip at t;linear_combination -8*t,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right e (norm_nonneg _)
  have f := pow_le_pow_left₀ (norm_nonneg _) m 2
  have g := pow_le_pow_left₀ (norm_nonneg _) j 2
  simp only [Complex.sq_norm] at f g
  norm_num [Complex.normSq_apply] at f g
  change |v.re| ≤ 2
  rw [abs_le]
  constructor <;> linarith only [f,g]

end
end MandelbrotArea.Passage
