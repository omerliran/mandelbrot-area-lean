module

public import MandelbrotArea.RadialSumCandidateOddSplit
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
# Multiplicative weights on periods and attachment orders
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
public structure Admissible (χ : ℕ → ℝ) : Prop where
  one : χ 1 = 1
  nonneg : ∀ p, 0 ≤ χ p
  bound : ∀ p, χ p ≤ 1
  mul : ∀ p q, 0 < p → 0 < q → χ (p*q) = χ p * χ q

@[expose] public def dir (χ : ℕ → ℝ) (k p : ℕ) := χ p/(p:ℝ)^k

@[expose] public def series (χ : ℕ → ℝ) (k : ℕ) := ∑' n, dir χ k n

public lemma sum_dir (h : Admissible χ) (a : HasSum (fun n : ℕ ↦ 1/(n:ℝ)^k) α) :
    HasSum (dir χ k) (series χ k) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ a.summable
  · exact fun n ↦ div_nonneg (h.nonneg n) (by positivity)
  exact fun n ↦ div_le_div_of_nonneg_right (h.bound n) (by positivity)

public lemma series_one (h : Admissible χ) (a : HasSum (fun n : ℕ ↦ 1/(n:ℝ)^k) α) :
    1 ≤ series χ k := by
  have g := (sum_dir h a).summable
  have b : ∀ n, 0 ≤ dir χ k n := fun n ↦ div_nonneg (h.nonneg n) (by positivity)
  have z := g.le_tsum (1:ℕ) (fun n _ ↦ b n)
  simpa only [series,dir,h.one,Nat.cast_one,one_pow,div_one] using z

@[expose] public def rotation (χ : ℕ → ℝ) (w : Turn) :=
  χ (orderOf w.val) * Affine.weight w

@[expose] public def packet (χ : ℕ → ℝ) (F : ℂ → ℝ) (q : ℕ) (w : Turn) :=
  χ q * Affine.charge F q w.val

public lemma column (h : Admissible χ) (F : ℂ → ℝ) (w : Turn) :
    HasSum (fun q ↦ packet χ F q w) (series χ 4 * (rotation χ w * F w.val)) := by
  let d := orderOf w.val
  have t : 0 < d := zero_lt_one.trans w.property
  have a : Injective (fun n : ℕ ↦ d*n) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left t e
  have b (q : ℕ) (y : q ∉ range (fun n : ℕ ↦ d*n)) : packet χ F q w = 0 := by
    rcases q.eq_zero_or_pos with rfl|e
    · simp [packet,Affine.charge]
    have v : w.val ∉ nontrivial q := fun f ↦
      let ⟨k,z⟩ := (power e).mp f |>.2
      y ⟨k,z.symm⟩
    simp [packet,Affine.charge,v]
  apply (a.hasSum_iff b).mp
  refine ((sum_dir h fourth_value).mul_right _).congr_fun fun k ↦ ?_
  rcases k.eq_zero_or_pos with rfl|e
  · simp [dir,packet,Affine.charge]
  have v : w.val ∈ nontrivial (d*k) :=
    (power (Nat.mul_pos t e)).mpr ⟨w.property,dvd_mul_right _ _⟩
  simp only [Function.comp_apply,packet,Affine.charge,v,ite_true,h.mul d k t e,
    Affine.weight,rotation,dir,d,Nat.cast_mul,mul_pow]
  ring

end Weighted

end
end MandelbrotArea.Periods.RadialSum
