module

public import MandelbrotArea.RadialSumCandidateGridCore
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
# The error of one rounded multiplication
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

variable {h : ℕ}

@[expose] public def G.val (p : G) (h : ℕ) : ℂ :=
  ⟨(p.x:ℝ)/L h,(p.y:ℝ)/L h⟩

@[expose] public def radius (h : ℕ) : ℝ := 1/(J h:ℝ)

public lemma pos (h : ℕ) : 0 < (L h:ℝ) := by unfold L J pad; positivity
public lemma size (h : ℕ) : 0 < (J h:ℝ) := by unfold J; positivity
public lemma small (h : ℕ) : 0 < radius h := one_div_pos.mpr (size h)

public lemma G.norm_sq (p : G) (h : ℕ) :
    ‖p.val h‖^2 = p.sq/(L h:ℝ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [val,sq]
  push_cast
  rw [Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,sq_abs,sq_abs]
  ring

public lemma G.sum (p q : G) (h : ℕ) :
    (p.add q).val h = p.val h + q.val h := by
  apply Complex.ext <;> simp [val,add,add_div]

public lemma G.twice (p : G) (h : ℕ) : p.double.val h = 2*p.val h := by
  apply Complex.ext <;> norm_num [val,double,Complex.mul_re,Complex.mul_im] <;> ring

public lemma unit_val (h : ℕ) : (unit h).val h = 1 := by
  apply Complex.ext <;> simp [G.val,unit,(pos h).ne']

private lemma rem (x : ℤ) (h : ℕ) :
    |(x:ℝ)/(L h:ℝ)^2 - ((x/L h : ℤ):ℝ)/L h| ≤ 1/(L h:ℝ) := by
  have u := pos h
  have v : 0 < (L h:ℤ) := by exact_mod_cast u
  have a : 0 ≤ ((x%L h:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg x v.ne'
  have b : ((x%L h:ℤ):ℝ) < (L h:ℝ) := by exact_mod_cast Int.emod_lt_of_pos x v
  have c : ((x%L h:ℤ):ℝ) + L h * ((x/L h:ℤ):ℝ) = x := by
    exact_mod_cast Int.emod_add_mul_ediv x (L h)
  have d : (x:ℝ)/(L h:ℝ)^2 - ((x/L h : ℤ):ℝ)/L h = ((x%L h:ℤ):ℝ)/(L h:ℝ)^2 := by
    field_simp
    linarith
  rw [d,abs_of_nonneg (by positivity)]
  field_simp
  exact b.le

set_option maxHeartbeats 1200000 in
public lemma G.round (p q : G) (h : ℕ) :
    ‖p.val h*q.val h - (p.mul h q).val h‖ ≤ radius h ^ 2 / 2 := by
  have a := rem (p.x*q.x-p.y*q.y) h
  have b := rem (p.x*q.y+p.y*q.x) h
  push_cast at a b
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [val,mul,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  rw [show (p.x:ℝ)/L h*(q.x/L h)-(p.y:ℝ)/L h*(q.y/L h) =
    ((p.x:ℝ)*q.x-p.y*q.y)/(L h:ℝ)^2 by ring,
    show (p.x:ℝ)/L h*(q.y/L h)+(p.y:ℝ)/L h*(q.x/L h) =
    ((p.x:ℝ)*q.y+p.y*q.x)/(L h:ℝ)^2 by ring]
  refine (add_le_add a b).trans ?_
  rw [radius,L]
  push_cast
  have v := size h
  norm_num [pad]
  field_simp
  norm_num

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
