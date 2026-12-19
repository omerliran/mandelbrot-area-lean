module

public import MandelbrotArea.RadialSumWeightedBalance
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
# Varying a single prime in every contact and parent period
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
@[expose] public def tune (p : ℕ) (t : ℝ) (n : ℕ) := t ^ padicValNat p n

public lemma allowed (P : Nat.Prime p) (a : 0 ≤ t) (b : t ≤ 1) :
    Admissible (tune p t) := by
  have : Fact p.Prime := ⟨P⟩
  refine ⟨?_,fun _ ↦ pow_nonneg a _,fun _ ↦ pow_le_one₀ a b,?_⟩
  · rw [tune,padicValNat.eq_zero_of_not_dvd P.not_dvd_one,pow_zero]
  intro n m i j
  rw [tune,tune,tune,padicValNat.mul i.ne' j.ne',pow_add]

public theorem modified (P : Nat.Prime p) (a : 0 ≤ t) (b : t ≤ 1) (u : 0 < k)
    (g : HasSum (fun n : ℕ ↦ 1/(n:ℝ)^k) α) :
    series (tune p t) k = ((p:ℝ)^k-1)/((p:ℝ)^k-t) * α := by
  have H := sum_dir (allowed P a b) g
  have F := Candidate.Parity.without P k g
  let D := series (tune p t) k
  let A := fun n ↦ if p ∣ n then dir (tune p t) k n else 0
  have m : Injective (fun n ↦ p*n) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left P.pos e
  have E : HasSum A (t/(p:ℝ)^k * D) := by
    apply (m.hasSum_iff (f:=A) ?_).mp
    · refine (H.mul_left _).congr_fun fun i ↦ ?_
      rcases i.eq_zero_or_pos with rfl|e
      · simp [A,dir,u.ne']
      rw [Function.comp_apply,show A (p*i) = _ from ite_eq_left (dvd_mul_right p i),dir,
        (allowed P a b).mul _ _ P.pos e,tune,padicValNat.self P.one_lt,pow_one,
        Nat.cast_mul,mul_pow,dir]
      ring
    exact fun n y ↦ ite_eq_right (fun v ↦ let ⟨i,l⟩ := v; y ⟨i,l.symm⟩)
  have L : D = Candidate.Parity.factorAt k p * α + t/(p:ℝ)^k * D := by
    apply H.unique
    refine (F.add E).congr_fun fun n ↦ ?_
    by_cases i : p ∣ n
    · simp [A,i]
    simp [A,i,dir,tune,padicValNat.eq_zero_of_not_dvd i]
  have p₀ : 1 < (p:ℝ) := by exact_mod_cast P.one_lt
  have s₀ := one_lt_pow₀ p₀ u.ne'
  have p₁ := sub_pos.mpr (b.trans_lt s₀)
  change D = _
  unfold Candidate.Parity.factorAt at L
  field_simp at L ⊢
  linarith only [L]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
