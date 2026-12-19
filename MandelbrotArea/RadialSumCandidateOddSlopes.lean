module

public import MandelbrotArea.RadialSumCandidateOddProfile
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
# Total first-chart contribution at odd attachment orders
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

open scoped Classical

@[expose] public def oddBase := ((7/8*apery-1)/2)/(15/16*fourth)

private def fee (q : ℕ) (w : Turn) :=
  if 2 ∣ q then 0 else Affine.charge Affine.slope q w

private def rowFee (q : ℕ) :=
  ((if 2 ∣ q then 0 else 1/(q:ℝ)^3) - (if q = 1 then 1 else 0))/2

private lemma row_fee (q : ℕ) : HasSum (fee q) (rowFee q) := by
  by_cases v : 2 ∣ q
  · have b : q ≠ 1 := by omega
    have u : fee q = fun _ ↦ 0 := funext fun _ ↦ ite_eq_left v
    rw [u,show rowFee q = 0 by simp [rowFee,v,b]]
    exact hasSum_zero
  have h : 0 < q := by omega
  have e : rowFee q = (∑ w ∈ nontrivial q, Affine.slope w)/(q:ℝ)^4 := by
    rcases eq_or_lt_of_le (show 1 ≤ q from h) with k|k
    · subst q
      have t := sum_turns one_pos Affine.slope
      rw [Finset.sum_range_one,pow_zero] at t
      norm_num [rowFee]
      linarith
    rw [rowFee,ite_eq_right v,ite_eq_right k.ne',sub_zero,slope_sum k]
    field_simp
  rw [e]
  exact (restricted_rows Affine.slope q).congr_fun fun _ ↦ ite_eq_right v

private lemma col_fee (w : Turn) : HasSum (fun q ↦ fee q w)
    ((15/16*fourth) * (turn 2 w * Affine.slope w.val)) := by
  let d := orderOf w.val
  have t : 0 < d := zero_lt_one.trans w.property
  have a : Injective (fun n : ℕ ↦ d*n) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left t e
  have b (q : ℕ) (h : q ∉ range (fun n : ℕ ↦ d*n)) : fee q w = 0 := by
    rcases q.eq_zero_or_pos with rfl|e
    · simp [fee]
    have v : w.val ∉ nontrivial q := fun y ↦
      let ⟨k,z⟩ := (power e).mp y |>.2
      h ⟨k,z.symm⟩
    simp [fee,Affine.charge,v]
  apply (a.hasSum_iff b).mp
  have e := without Nat.prime_two 4 fourth_value
  rw [show factorAt 4 2 = 15/16 by norm_num [factorAt]] at e
  refine (e.mul_right _).congr_fun fun k ↦ ?_
  rcases k.eq_zero_or_pos with rfl|e
  · simp [fee]
  have v : w.val ∈ nontrivial (d*k) :=
    (power (Nat.mul_pos t e)).mpr ⟨w.property,dvd_mul_right _ _⟩
  simp only [Function.comp_apply,fee,Affine.charge,v,ite_true,Nat.prime_two.dvd_mul,turn,
    Affine.weight,d,Nat.cast_mul,mul_pow]
  by_cases s : 2 ∣ orderOf w.val <;> by_cases u : 2 ∣ k <;> simp [s,u]
  ring

public theorem odd_slopes :
    HasSum (fun w ↦ turn 2 w * Affine.slope w.val) oddBase := by
  let G := fun u : ℕ × Turn ↦ fee u.1 u.2
  have d := without Nat.prime_two 3 third_value
  rw [show factorAt 3 2 = 7/8 by norm_num [factorAt]] at d
  have h : HasSum rowFee ((7/8*apery-1)/2) :=
    (d.sub (hasSum_ite_eq (1:ℕ) (1:ℝ))).div_const 2
  have e (q : ℕ) : ∑' w : Turn, G (q,w) = rowFee q := (row_fee q).tsum_eq
  have b : 0 ≤ G := by
    intro u
    change 0 ≤ fee u.1 u.2
    unfold fee Affine.charge Affine.slope
    split <;> positivity
  have s : Summable G := by
    apply (summable_prod_of_nonneg b).mpr
    refine ⟨fun q ↦ (row_fee q).summable,?_⟩
    simp_rw [e]
    exact h.summable
  have r : HasSum (fun a : Turn × ℕ ↦ G a.swap) ((7/8*apery-1)/2) := by
    have l := s.prod_symm.hasSum
    have v : (∑' a : Turn × ℕ, G a.swap) = ∑' a, G a := (Equiv.prodComm _ _).tsum_eq G
    rw [v,s.tsum_prod] at l
    simp_rw [e] at l
    rw [h.tsum_eq] at l
    exact l
  have l := r.prod_fiberwise
    (g:=fun w ↦ (15/16*fourth) * (turn 2 w * Affine.slope w.val)) col_fee
  have k : 0 < 15/16*fourth := mul_pos (by norm_num) Affine.positive
  exact (l.div_const _).congr_fun fun w ↦ (mul_div_cancel_left₀ _ k.ne').symm

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
