module

public import MandelbrotArea.RadialSumLogLens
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
# Projecting a bounded holomorphic test onto its row means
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

namespace Test

open scoped Classical

@[expose] public def Admissible (F : ℂ → ℂ) : Prop :=
  ∀ U : ↑components, 1 < period U → Schur (fun w ↦ F (extended U w))

variable {F : ℂ → ℂ}

@[expose] public def rate (F : ℂ → ℂ) (U : ↑components) (w : ℂ) :=
  F (extended U w) * deriv (extended U) w

@[expose] public def entry (F : ℂ → ℂ) (U : ↑components) (i : ℕ) :=
  coeff (rate F U) i / (i+1:ℂ)

@[expose] public def channel (F : ℂ → ℂ) (n : ℕ) (U : ↑components) :=
  entry F U (n / period U - 1)

public theorem piece_bound (b : Admissible F) (h : 1 < period U) (n : ℕ) :
    ∑ i ∈ Finset.range n, π * ‖entry F U i‖^2 ≤ volume.real U.val := by
  have x (i : ℕ) : π * ‖entry F U i‖^2 = weight i * ‖coeff (rate F U) i‖^2 := by
    rw [entry,weight,norm_div,show ‖(i+1:ℂ)‖ = (i+1:ℝ) by
      simpa using Complex.norm_natCast (i+1),div_pow]
    ring
  simp_rw [x]
  apply (Schur.contract weight weight_anti (fun i ↦ by unfold weight; positivity)
    (b U h) (analyticChart U (by simp : ‖(0:ℂ)‖ < 1)).deriv n).trans
  have e := (hasSum_nat_add_iff' 1).mpr (Collar.area_sum U)
  rw [Finset.sum_range_one,show centerTerm (central U) 0 = 0 by simp [centerTerm],sub_zero] at e
  rw [← e.tsum_eq]
  apply le_trans _ (e.summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ by
    unfold centerTerm; positivity))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Affine.modes_term,weight,div_mul_eq_mul_div]
  change π * ‖Affine.modes U i‖^2 / (i+1:ℝ)^2 ≤ _
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) i])

@[expose] public def energy (F : ℂ → ℂ) (U : ↑components) (n : ℕ) :=
  if U ∈ row n then π * ‖channel F n U‖^2 else 0

public lemma nonneg (F : ℂ → ℂ) (U : ↑components) (n : ℕ) : 0 ≤ energy F U n := by
  unfold energy
  split_ifs <;> positivity

public lemma column (b : Admissible F) (U : ↑components) :
    Summable (energy F U) ∧ (∑' n, energy F U n) ≤ Tip.amount U := by
  by_cases h : 2 < period U
  · have e := piece_bound b (by omega : 1 < period U)
    have s := summable_of_sum_range_le (fun _ ↦ by positivity) e
    have j : Function.Injective (fun k : ℕ ↦ period U * (k+1)) := by
      intro i m d
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (period_pos U) d)
    have t : HasSum (energy F U) (∑' i, π * ‖entry F U i‖^2) := by
      apply (j.hasSum_iff ?_).mp
      · refine s.hasSum.congr_fun fun i ↦ ?_
        have v := period_pos U
        have u := (row_iff (U:=U)).mpr ⟨h,dvd_mul_right (period U) (i+1),
          Nat.mul_pos v (Nat.succ_pos i)⟩
        rw [comp_apply,energy,ite_eq_left u,channel,Nat.mul_div_cancel_left _ v,
          Nat.add_sub_cancel]
      intro n y
      apply ite_eq_right
      intro d
      obtain ⟨_,l,r⟩ := row_iff.mp d
      have u := Nat.div_pos (Nat.le_of_dvd r l) (period_pos U)
      exact y ⟨n / period U - 1,by dsimp; rw [Nat.sub_add_cancel u,Nat.mul_div_cancel' l]⟩
    refine ⟨t.summable,?_⟩
    rw [t.tsum_eq,Tip.amount,ite_eq_left (show 3 ≤ period U by omega)]
    exact Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) e
  have u : energy F U = fun _ ↦ 0 := by
    funext n
    exact ite_eq_right fun v ↦ h (row_iff.mp v).1
  simp [u,Tip.amount,show ¬ 3 ≤ period U by omega]

public theorem total (b : Admissible F) : Summable (uncurry (energy F)) := by
  apply (summable_prod_of_nonneg (fun x ↦ nonneg F x.1 x.2)).mpr
  exact ⟨fun U ↦ (column b U).1,Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg (fun _ ↦ nonneg _ _ _)) (fun U ↦ (column b U).2)
    Tip.amounts.summable⟩

@[expose] public def leftover (F : ℂ → ℂ) (U : ↑components) :=
  Tip.amount U - ∑' n, energy F U n

public theorem leftover_nonneg (b : Admissible F) (U : ↑components) : 0 ≤ leftover F U :=
  sub_nonneg.mpr (column b U).2

public theorem chart_part (b : Admissible F) : HasSum (leftover F)
    (volume.real attracting - 7*π/16 - ∑' x, uncurry (energy F) x) := by
  rw [(total b).tsum_prod]
  exact Tip.amounts.sub (total b).prod.hasSum

end Test

namespace Test

variable {F : ℂ → ℂ} {m : ℕ → ℝ}

@[expose] public def HasMean (F : ℂ → ℂ) (m : ℕ → ℝ) : Prop :=
  ∀ n, ∑ U ∈ row n, channel F n U = ((row n).card:ℂ) * m n

@[expose] public def mass (m : ℕ → ℝ) (n : ℕ) := ((row n).card:ℝ) * m n ^ 2

@[expose] public def variation (F : ℂ → ℂ) (m : ℕ → ℝ) (n : ℕ) :=
  ∑ U ∈ row n, ‖channel F n U - (m n : ℂ)‖^2

public lemma variation_nonneg (F : ℂ → ℂ) (m : ℕ → ℝ) (n : ℕ) :
    0 ≤ variation F m n := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public theorem row_variance (b : HasMean F m) (n : ℕ) :
    ∑ U ∈ row n, ‖channel F n U‖^2 = mass m n + variation F m n := by
  have e := congrArg Complex.re (b n)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,mul_zero,sub_zero] at e
  have t (x : ℂ) : ‖x - (m n:ℂ)‖^2 = ‖x‖^2 + m n ^ 2 - 2*x.re * m n := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [mass,variation,t,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,e]
  ring

public theorem finite_row (b : HasMean F m) (n : ℕ) :
    HasSum (fun U ↦ energy F U n) (π * (mass m n + variation F m n)) := by
  classical
  rw [← row_variance b,Finset.mul_sum]
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:=row n)
    (f:=fun U ↦ energy F U n) (fun U h ↦ ite_eq_right h) using 1
  exact Finset.sum_congr rfl fun U h ↦ (ite_eq_left h).symm

public theorem variances (a : Admissible F) (b : HasMean F m) (d : HasSum (mass m) x) :
    HasSum (fun n ↦ π * variation F m n)
      ((∑' y, uncurry (energy F) y) - π * x) := by
  have t : HasSum (fun n ↦ π * (mass m n + variation F m n))
      (∑' y, uncurry (energy F) y) := by
    rw [(total a).tsum_prod]
    simp only [Function.uncurry]
    rw [← (total a).tsum_comm]
    exact (total a).prod_symm.prod.hasSum.congr_fun fun n ↦ (finite_row b n).tsum_eq.symm
  exact (t.sub (d.mul_left π)).congr_fun fun _ ↦ by ring

public theorem area_parts (a : Admissible F) (b : HasMean F m) (d : HasSum (mass m) x) :
    volume.real attracting =
      7*π/16 + π * x + (∑' n, π * variation F m n) + ∑' U, leftover F U := by
  rw [(chart_part a).tsum_eq,(variances a b d).tsum_eq]
  ring

end Test

end LogMean

end
end MandelbrotArea.Periods.RadialSum
