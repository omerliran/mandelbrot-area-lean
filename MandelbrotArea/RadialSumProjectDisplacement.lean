module

public import MandelbrotArea.RadialSumProjectMultiplicity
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
# The exact length of an ordered pair in the correlation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open Split (project)

variable {u v : ↑centers}

@[expose] public def translated (a : ℂ) (s : ListSpace) (j : ℕ) := (delta a ^ j) s 0

public lemma translate_shift (a : ℂ) (s : ListSpace) :
    shift (translated a s) = translated a (delta a s) := by
  funext j
  change (delta a ^ (j+1)) s 0 = _
  rw [pow_succ,Module.End.mul_apply]
  rfl

public theorem translate_mix (a b : ℂ) (s t : ListSpace) (k : ℕ) :
    translated (project a b) (mix s t) k = mix (translated a s) (translated b t) k := by
  induction k generalizing s t with
  | zero => rw [at_zero]; simp only [translated,pow_zero,Module.End.one_apply,at_zero]
  | succ k ih =>
    rw [next_mix,translate_shift,translate_shift,← ih,← ih]
    unfold translated
    rw [pow_succ,Module.End.mul_apply,transport,map_add,map_smul,map_smul,
      Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]

public lemma after (h : u ∈ Susceptibility.roots n) (t : rank n u < i) :
    translated u.val (localTrace n u.val) i = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show rank n u+1 ≤ i by omega)
  rw [translated,add_comm,pow_add,Module.End.mul_apply,dies h,map_zero]
  rfl

public theorem last (h : u ∈ Susceptibility.roots n) (t : v ∈ Susceptibility.roots n) :
    (delta (project u.val v.val) ^ (rank n u + rank n v))
      (mix (localTrace n u.val) (localTrace n v.val)) 0 ≠ 0 := by
  rw [← translated,translate_mix,mix,Finset.sum_eq_single_of_mem (rank n u)
    (Finset.mem_range.mpr (by omega)),Nat.add_sub_cancel_left]
  · have d : (((rank n u + rank n v).choose (rank n u)):ℂ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right (rank n u) (rank n v))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero d
      (pow_ne_zero _ Split.nonzero.1)) (pow_ne_zero _ Split.nonzero.2)) (survives h)) (survives t)
  intro i _ e
  rcases lt_or_gt_of_ne e with q|q
  · rw [after t (show rank n v < rank n u + rank n v - i by omega),mul_zero]
  rw [after h q,mul_zero,zero_mul]

public theorem next_zero (h : u ∈ Susceptibility.roots n) (t : v ∈ Susceptibility.roots n) :
    (delta (project u.val v.val) ^ (rank n u + rank n v + 1))
      (mix (localTrace n u.val) (localTrace n v.val)) = 0 :=
  transport_power (dies h) (dies t) (by omega)

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
