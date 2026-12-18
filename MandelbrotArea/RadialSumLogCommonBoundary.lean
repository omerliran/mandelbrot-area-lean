module

public import MandelbrotArea.RadialSumLogCommonAbsolute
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
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Taylor sums of inverse powers at genuine boundary multipliers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

public lemma boundary_ne (h : 1 < period U) (l : ‖w‖ ≤ 1) :
    extended U w ≠ 0 := by
  have v : w ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr l
  have a := (at_circle U l).continuousAt
  have d : ContinuousAt (fun z ↦ ‖4*extended U z-3‖) w :=
    ((continuousAt_const.mul a).sub continuousAt_const).norm
  have g : ContinuousAt (fun z ↦ ‖8*extended U z‖) w :=
    (continuousAt_const.mul a).norm
  have k : ‖4*extended U w-3‖ ≤ ‖8*extended U w‖ := by
    by_contra! e
    have s : ∀ᶠ z in 𝓝 w, ‖8 * extended U z‖ < ‖4*extended U z-3‖ :=
      g.tendsto.eventually_lt d.tendsto e
    obtain ⟨z,i,t⟩ := ((mem_closure_iff_frequently.mp v).and_eventually s).exists
    exact t.not_ge (disk_constraint (not_cardioid h (mem_ball_zero_iff.mp i)))
  intro e; norm_num [e] at k

public theorem power_series (j : ℕ) (h : 1 < period U) (l : ‖w‖ ≤ 1) :
    HasSum (fun k ↦ coeff (value j U) k * w^k) (value j U w) := by
  have v : AnalyticOnNhd ℂ (value j U) (closedBall 0 1) := by
    intro c e
    have b := mem_closedBall_zero_iff.mp e
    exact ((at_circle U b).fun_inv (boundary_ne h b)).fun_pow _
  obtain ⟨δ,t,b⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ (value j U)) (fun c e ↦ v c e)
  rw [thickening_closedBall t zero_le_one] at b
  have g : AnalyticOnNhd ℂ (value j U) (ball 0 (δ+1)) := fun _ e ↦ b e
  refine (Complex.hasSum_taylorSeries_on_ball g.differentiableOn
    (mem_ball_zero_iff.mpr (l.trans_lt (lt_add_of_pos_left _ t)))).congr_fun fun i ↦ ?_
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

@[expose] public def change (j p : ℕ) (w : ℂ) :=
  if 1 < p then ∑ U ∈ Collar.block p, (value j U w - value j U 0) else 0

public theorem block_series (j : ℕ) (h : 1 < p) (l : ‖w‖ ≤ 1) :
    HasSum (fun k ↦ row j p (k+1) * w^(k+1)) (change j p w) := by
  rw [change,ite_eq_left h]
  have y (U : ↑components) (e : U ∈ Collar.block p) :
      HasSum (fun k ↦ coeff (value j U) (k+1) * w^(k+1)) (value j U w-value j U 0) := by
    have r := (hasSum_nat_add_iff' 1).mpr
      (power_series j (show 1 < period U by rw [Collar.mem_block.mp e]; exact h) l)
    simpa only [Finset.sum_range_one,Reversion.zero,pow_zero,mul_one] using r
  exact (hasSum_sum y).congr_fun fun k ↦ by rw [row,Finset.sum_mul]

public lemma period_group (j p : ℕ) (l : ‖z‖ ≤ 1) :
    HasSum (fun m ↦ sample j (z ^ ·) m p) (change j p (z^p)) := by
  by_cases t : 1 < p
  · have u : 0 < p := by omega
    let f := fun k : ℕ ↦ p*(k+1)
    have v : Injective f := by
      intro i k d
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left u d)
    apply (v.hasSum_iff _).mp
    · have e : ‖z^p‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l
      refine (block_series j t e).congr_fun fun k ↦ ?_
      have a : p ∈ (p*(k+1)).divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨t.ne',Nat.mem_divisors.mpr
          ⟨dvd_mul_right _ _,(Nat.mul_pos u (Nat.succ_pos k)).ne'⟩⟩
      simp only [comp_apply,f,sample,ite_eq_left a,Nat.mul_div_cancel_left _ u,pow_mul]
    intro m b
    apply ite_eq_right
    intro h
    obtain ⟨⟨r,rfl⟩,s⟩ := Nat.mem_divisors.mp (Finset.mem_erase.mp h).2
    obtain _|r := r
    · exact s (Nat.mul_zero _)
    exact b ⟨r,rfl⟩
  rw [change,ite_eq_right t]
  refine hasSum_zero.congr_fun fun m ↦ ?_
  apply ite_eq_right
  intro h
  obtain ⟨b,c⟩ := Finset.mem_erase.mp h
  have := divisor_pos c
  omega

public theorem simultaneous (j : ℕ) (l : ‖z‖ ≤ 1) :
    Summable (fun p ↦ change j p (z^p)) ∧
      HasSum (fun m ↦ aggregate j m m * z^m) (∑' p, change j p (z^p)) := by
  have y := absolute j (r:=(z ^ ·)) fun n ↦ (norm_pow z n).trans_le
    (pow_le_one₀ (norm_nonneg _) l)
  have a := y.hasSum.prod_fiberwise (row_sample j (z ^ ·))
  have d := y.prod_symm.hasSum.prod_fiberwise (fun p ↦ period_group j p l)
  have b : ∑' p, change j p (z^p) = ∑' i, uncurry (sample j (z ^ ·)) i :=
    d.tsum_eq.trans (Equiv.tsum_eq (Equiv.prodComm _ _) _)
  exact ⟨d.summable,b.symm ▸ a⟩

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
