module

public import MandelbrotArea.RadialSumMovingArea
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
# Sharp expansion for periodic multipliers outside the circle of radius two
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Exterior

open Susceptibility
open Lauricella (K)

/-- An orbit outside the radius B+1 escapes at parameter norm B(B+1). -/
public lemma periodic_small (b : 1 < B) (h : ‖c‖ = B*(B+1)) (t : 0 < n)
    (v : IsPeriodicPt (quad c) n z) : ‖z‖ ≤ B+1 := by
  by_contra! a
  have step (w : ℂ) (e : B+1 < ‖w‖) : ‖w‖ < ‖quad c w‖ := by
    have d := norm_sub_norm_le (w^2) (-c)
    rw [norm_pow,norm_neg,sub_neg_eq_add,h] at d
    change ‖w‖ < ‖w^2+c‖
    refine lt_of_lt_of_le ?_ d
    nlinarith [mul_pos (sub_pos.mpr e) (show 0 < ‖w‖+B from by linarith)]
  have u (m : ℕ) : ‖z‖ < ‖(quad c)^[m+1] z‖ := by
    induction m with
    | zero => exact step z a
    | succ m ih => rw [iterate_succ_apply']; exact ih.trans (step _ (a.trans ih))
  have d := u (n-1)
  rw [Nat.sub_add_cancel t,v.eq] at d
  exact d.false

@[expose] public def density (B : ℝ) (z : ℂ) := 2*B^2*(B+1)-‖z‖^2

public theorem density_step (b : 1 < B) (h : ‖c‖ = B*(B+1)) (z : ℂ) :
    B^2 * density B (quad c z) + (B^2-1)*(‖z‖^2-B^2)^2 ≤ ‖z‖^2 * density B z := by
  have t : (‖z‖^2 - B*(B+1))^2 ≤ ‖quad c z‖^2 := by
    have d := abs_norm_sub_norm_le (z^2) (-c)
    rw [norm_pow,norm_neg,sub_neg_eq_add,h] at d
    exact sq_le_sq.mpr (d.trans (le_abs_self _))
  unfold density
  linear_combination B^2*t

public lemma density_iterate (b : 1 < B) (h : ‖c‖ = B*(B+1)) (z : ℂ) (n : ℕ) :
    ((2*B)^n)^2 * density B (Periods.point c z n) ≤ ‖mulAt c z n‖^2 * density B z := by
  induction n with
  | zero => simp [mulAt,Periods.point,orbit]
  | succ n ih =>
    let w := Periods.point c z n
    have a : B^2 * density B (quad c w) ≤ ‖w‖^2 * density B w :=
      (le_add_of_nonneg_right (mul_nonneg (by nlinarith : 0 ≤ B^2-1)
        (sq_nonneg (‖w‖^2-B^2)))).trans (density_step b h w)
    rw [pow_succ ((2:ℝ)*B),point_step,mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    change (((2*B)^n * (2*B))^2 * density B (quad c w)) ≤
      (2*‖w‖*‖mulAt c z n‖)^2 * density B z
    change ((2*B)^n)^2 * density B w ≤ _ at ih
    linear_combination 4*((2*B)^n)^2*a + 4*‖w‖^2*ih

public theorem multiplier (b : 1 < B) (h : ‖c‖ = B*(B+1)) (t : 0 < n)
    (v : IsPeriodicPt (quad c) n z) : (2*B)^n ≤ ‖mulAt c z n‖ := by
  have l := periodic_small b h t v
  have r : 0 < density B z := by
    unfold density
    have d : ‖z‖^2 ≤ (B+1)^2 := by gcongr
    have u : B+1 < 2*B^2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right u (show 0 < B+1 by linarith)]
  have y := density_iterate b h z n
  rw [show Periods.point c z n = z from v.eq] at y
  exact le_of_sq_le_sq (le_of_mul_le_mul_right y r) (norm_nonneg _)

public theorem powers (b : 1 < B) (h : ‖c‖ = B*(B+1)) (t : 0 < n) (k : ℕ) :
    ‖powerTrace n k c‖ ≤ 2^n * ((2*B)^n)⁻¹^k :=
  power_bound t (by have : 0 < B := by linarith
                    positivity)
    (fun _ e ↦ multiplier b h t ((fixed_iff t).mp e)) k

public theorem repelling (b : 1 < B) (h : ‖c‖ = B*(B+1)) : Repelling c := by
  intro n t z e
  have v : IsPeriodicPt (quad c) n z := (state c z n).1.symm.trans e
  exact (one_lt_pow₀ (show 1 < 2*B by linarith) t.ne').trans_le (multiplier b h t v)

public theorem exact_bound (b : 1 < B) (h : ‖c‖ = B*(B+1)) (t : 0 < p) (k : ℕ) :
    ‖exactPower p k c‖ ≤ 2^p * ((2*B)^p)⁻¹^k := by
  refine (norm_sum_le _ _).trans ?_
  have y : 0 < (2*B)^p := pow_pos (by linarith) _
  calc
    _ ≤ ∑ _z ∈ exactPoints c p, ((2*B)^p)⁻¹^k := by
      apply Finset.sum_le_sum
      intro z l
      rw [norm_pow,norm_inv]
      have a := multiplier b h t ((fixed_iff t).mp (exact_fixed l))
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ y a) _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have d : (exactPoints c p).card ≤ 2^p :=
        (Finset.card_le_card (show exactPoints c p ⊆ fixed c p from
          fun _ e ↦ exact_fixed e)).trans (card_max c t)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast d) (by positivity)

public theorem sharp (b : 1 < B) (n : ℕ) :
    let c := (-(B*(B+1):ℝ) : ℂ)
    let z := (-(B:ℝ) : ℂ)
    ‖c‖ = B*(B+1) ∧ quad c z = z ∧ ‖mulAt c z n‖ = (2*B)^n := by
  have a : 0 < B := by linarith
  dsimp only
  have t : quad (-(B*(B+1):ℝ) : ℂ) (-(B:ℝ) : ℂ) = (-(B:ℝ) : ℂ) := by
    unfold quad
    push_cast
    ring
  refine ⟨?_,t,?_⟩
  · rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  induction n with
  | zero => simp [mulAt,orbit]
  | succ n ih =>
    rw [mulAt_step,Periods.point,iterate_fixed t,norm_mul,norm_mul,ih,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos a,show ‖(2:ℂ)‖ = 2 by norm_num,pow_succ']

end TracePair.Exterior

end
end MandelbrotArea.Periods.RadialSum
