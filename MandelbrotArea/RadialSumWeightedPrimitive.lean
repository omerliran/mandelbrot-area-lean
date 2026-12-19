module

public import MandelbrotArea.RadialSumWeightedBase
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
# Changing between all orders and primitive orders with a multiplicative weight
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
@[expose] public def totals (χ : ℕ → ℝ) (F : ℂ → ℝ) (q : ℕ) :=
  χ q * ((∑ w ∈ nontrivial q, F w)/(q:ℝ)^4)

public theorem primitive (h : Admissible χ) {F : ℂ → ℝ}
    (v : ∀ x, 0 ≤ F x) (y : HasSum (totals χ F) α) :
    HasSum (fun w : Turn ↦ rotation χ w * F w.val) (α / series χ 4) := by
  let G := fun u : ℕ × Turn ↦ packet χ F u.1 u.2
  have r (q : ℕ) : HasSum (fun w ↦ G (q,w)) (totals χ F q) :=
    (restricted_rows F q).mul_left _
  have e (q : ℕ) : ∑' w : Turn, G (q,w) = totals χ F q := (r q).tsum_eq
  have b : 0 ≤ G := by
    intro u
    change 0 ≤ χ _ * Affine.charge F _ _
    apply mul_nonneg (h.nonneg _)
    unfold Affine.charge
    exact div_nonneg (by split <;> first | exact le_refl (0:ℝ) | exact v _) (by positivity)
  have s : Summable G := by
    apply (summable_prod_of_nonneg b).mpr
    refine ⟨fun q ↦ (r q).summable,?_⟩
    simp_rw [e]
    exact y.summable
  have m : HasSum (fun a : Turn × ℕ ↦ G a.swap) α := by
    have l := s.prod_symm.hasSum
    have w : (∑' a : Turn × ℕ, G a.swap) = ∑' a, G a := (Equiv.prodComm _ _).tsum_eq G
    rw [w,s.tsum_prod] at l
    simp_rw [e] at l
    rw [y.tsum_eq] at l
    exact l
  have l := m.prod_fiberwise (g:=fun w ↦ series χ 4 * (rotation χ w * F w.val)) (column h F)
  have k := one_pos.trans_le (series_one h fourth_value)
  exact (l.div_const _).congr_fun fun w ↦ (mul_div_cancel_left₀ _ k.ne').symm

@[expose] public def cost (χ : ℕ → ℝ) := (series χ 3-series χ 4)/series χ 4
@[expose] public def slopeCost (χ : ℕ → ℝ) := ((series χ 3-1)/2)/series χ 4

public theorem contacts (h : Admissible χ) :
    HasSum (rotation χ) (cost χ) := by
  have H : HasSum (totals χ (fun _ ↦ 1)) (series χ 3-series χ 4) := by
    refine ((sum_dir h third_value).sub (sum_dir h fourth_value)).congr_fun fun q ↦ ?_
    rcases q.eq_zero_or_pos with rfl|p
    · simp [totals,dir]
    have e := sum_turns p (fun _ ↦ 1)
    rw [Finset.sum_const (s:=Finset.range q),Finset.card_range,nsmul_eq_mul,mul_one] at e
    have u : ((∑ _w ∈ nontrivial q, (1:ℝ))) = q - 1 := by linarith
    rw [totals,u,dir,dir]
    field_simp
  simpa only [mul_one,cost] using primitive h (fun _ ↦ zero_le_one) H

public theorem slopes (h : Admissible χ) :
    HasSum (fun w : Turn ↦ rotation χ w * Affine.slope w.val) (slopeCost χ) := by
  apply primitive h (fun z ↦ by unfold Affine.slope; positivity)
  refine (((sum_dir h third_value).sub (hasSum_ite_eq (1:ℕ) (1:ℝ))).div_const 2).congr_fun
    fun q ↦ ?_
  rcases q.eq_zero_or_pos with rfl|p
  · simp [totals,dir]
  rcases eq_or_lt_of_le (show 1 ≤ q from p) with k|k
  · subst q
    have t := sum_turns one_pos Affine.slope
    rw [Finset.sum_range_one,pow_zero] at t
    norm_num [totals,dir,h.one]
    linarith
  rw [totals,slope_sum k,dir,ite_eq_right k.ne',sub_zero]
  field_simp

end Weighted

end
end MandelbrotArea.Periods.RadialSum
