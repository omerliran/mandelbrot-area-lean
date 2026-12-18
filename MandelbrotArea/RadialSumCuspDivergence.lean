module

public import MandelbrotArea.RadialSumCuspMarkov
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
# Divergence from prime multiples in the principal contribution
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def bill (q j m : ℕ) := amount q j * energy q j m

public lemma bill_nonneg (q j m : ℕ) : 0 ≤ bill q j m :=
  mul_nonneg (amount_nonneg _ _) (energy_nonneg _ _ _)

public lemma bill_zero (q : ℕ) (h : m < j) : bill q j m = 0 := by
  simp [bill,energy,coin,binom,h.not_ge]

public lemma bill_first (q m : ℕ) : bill q 0 m = 0 := by simp [bill,energy]

@[expose] public def load (q m : ℕ) := ∑ j ∈ Finset.range (m+1), bill q j m

public lemma load_nonneg (q m : ℕ) : 0 ≤ load q m :=
  Finset.sum_nonneg fun _ _ ↦ bill_nonneg _ _ _

public lemma load_sum (q m : ℕ) : HasSum (fun j ↦ bill q j m) (load q m) :=
  hasSum_sum_of_ne_finset_zero fun _ h ↦ bill_zero q
    (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr h)))

set_option maxHeartbeats 600000 in
public lemma rows (h : Summable (load q)) :
    (∀ j, Summable (bill q j)) ∧ Summable (fun j ↦ ∑' m, bill q j m) := by
  have a : Summable (fun p : ℕ × ℕ ↦ bill q p.2 p.1) := by
    rw [summable_prod_of_nonneg (fun _ ↦ bill_nonneg _ _ _)]
    exact ⟨fun m ↦ (load_sum q m).summable,h.congr (fun m ↦ (load_sum q m).tsum_eq.symm)⟩
  have b := a.comp_injective (i:=fun p : ℕ × ℕ ↦ p.swap) (by
    intro p r e
    simpa only [Prod.swap_swap] using congrArg Prod.swap e)
  have g : Summable (fun p : ℕ × ℕ ↦ bill q p.1 p.2) := b
  exact (summable_prod_of_nonneg (f:=fun p : ℕ × ℕ ↦ bill q p.1 p.2)
    (fun _ ↦ bill_nonneg _ _ _)).mp g

public lemma row_lower (t : q.Prime) (p : Nat.Primes) (h : Summable (bill q (q*p)))
    {L : ℕ} (u : 0 < L) (b : 2*mean q ≤ L) :
    1/(p:ℝ) ≤ (8*L*(q:ℝ)^2 / Rotation.weight q) * ∑' m, bill q (q*p) m := by
  have i := Nat.mul_pos t.pos p.property.pos
  have e := energy_lower t i u b
  have a := amount_prime t.pos p.property
  have y := Rotation.weight_pos q
  have z := t.pos
  have j := p.property.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.sum_le_tsum (Finset.range (L*(q*p))) (fun _ _ ↦ bill_nonneg _ _ _)) (by positivity))
  simp only [bill,←Finset.mul_sum]
  have c := mul_le_mul a e (by norm_num) (amount_nonneg _ _)
  rw [Nat.cast_mul,Nat.cast_mul] at c
  field_simp at c ⊢
  linarith only [c]

public theorem divergence (t : q.Prime) : ¬ Summable (load q) := by
  intro h
  obtain ⟨a,y⟩ := rows h
  obtain ⟨L,b⟩ := exists_nat_gt (max (2*mean q) 0)
  have d := lt_of_le_of_lt (le_max_left _ _) b
  have u : 0 < L := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) b)
  have i : Injective (fun p : Nat.Primes ↦ q*(p:ℕ)) :=
    fun _ _ e ↦ Subtype.ext (Nat.eq_of_mul_eq_mul_left t.pos e)
  exact Nat.Primes.not_summable_one_div (Summable.of_nonneg_of_le (fun p ↦ by positivity)
    (fun p ↦ row_lower t p (a _) u d.le) ((y.comp_injective i).mul_left _))

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
