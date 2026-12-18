module

public import MandelbrotArea.RadialSumMixed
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
# Every transported chart row is a finite linear combination of rotations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open Lauricella
open scoped Classical

public inductive Generated : Fiber → Prop
  | zero : Generated 0
  | basic (U : ↑components) {a : ℂ} (h : Angle a) : Generated (line U h)
  | sub {x y : Fiber} : Generated x → Generated y → Generated (x-y)
  | mul {x : Fiber} (r : ℝ) : (r:ℂ) ∈ K → Generated x → Generated (r • x)

public theorem Generated.finite_inner {x y : Fiber} (h : Generated x) (g : Generated y) :
    (inner ℝ x y : ℂ) ∈ constants := by
  induction h with
  | zero => simp
  | basic U p =>
    induction g with
    | zero => simp
    | basic V q => exact mixed_constant U V p q
    | sub _ _ i j =>
      rw [inner_sub_right,Complex.ofReal_sub]
      exact constants.sub_mem i j
    | mul r a _ i =>
      rw [real_inner_smul_right,Complex.ofReal_mul]
      exact constants.mul_mem (of_alg a) i
  | sub _ _ i j =>
    rw [inner_sub_left,Complex.ofReal_sub]
    exact constants.sub_mem i j
  | mul r a _ i =>
    rw [real_inner_smul_left,Complex.ofReal_mul]
    exact constants.mul_mem (of_alg a) i

@[expose] public def Represented (x : Space) : Prop :=
  ∀ (U : ↑components) (a : ℂ), Angle a →
    ∃ y : Fiber, Generated y ∧ ∀ i : ℕ, y i = a^(i+1)*x (U,i)

public theorem represented : Represented charts := by
  intro U a h
  by_cases t : U = first
  · refine ⟨0,.zero,fun i ↦ ?_⟩
    change 0 = a^(i+1)*data (U,i)
    simp [data,t]
  refine ⟨line U h,.basic U h,fun i ↦ ?_⟩
  change lineEntry U a i = a^(i+1)*data (U,i)
  simp [lineEntry,data,t]

public theorem Represented.sub {x y : Space} (h : Represented x) (g : Represented y) :
    Represented (x-y) := by
  intro U a p
  obtain ⟨u,k,e⟩ := h U a p
  obtain ⟨v,l,d⟩ := g U a p
  refine ⟨u-v,.sub k l,fun i ↦ ?_⟩
  rw [lp.coeFn_sub,lp.coeFn_sub,Pi.sub_apply,Pi.sub_apply,e,d,mul_sub]

public theorem Represented.step {x : Space} (h : Represented x) :
    Represented (shift x) := by
  intro U a p
  by_cases e : U ∈ range target
  · obtain ⟨⟨V,w⟩,rfl⟩ := e
    obtain ⟨u,b,t⟩ := h V (a*w.val) (p.mul (Angle.of_turn w))
    let r : ℝ := -1 / (orderOf w.val:ℝ)^2
    have j : (r:ℂ) ∈ K := by
      unfold r
      push_cast
      exact K.div_mem (K.neg_mem K.one_mem) (K.toSubalgebra.pow_mem (K.natCast_mem _) _)
    refine ⟨r • u,.mul r j b,fun i ↦ ?_⟩
    change (r:ℂ) * u i = a^(i+1)*spread x (child ((V,i),w))
    rw [t,spread_edge]
    simp only [gain,mul_pow,r]
    push_cast
    ring
  refine ⟨0,.zero,fun i ↦ ?_⟩
  have v : (U,i) ∉ range child := by
    rintro ⟨⟨⟨V,k⟩,w⟩,t⟩
    exact e ⟨(V,w),congrArg Prod.fst t⟩
  change 0 = a^(i+1)*spread x (U,i)
  rw [spread_zero _ _ v,mul_zero]

public theorem Represented.iterate {x : Space} (h : Represented x) (n : ℕ) :
    Represented (shift^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact ih.step

public theorem represented_impulse : Represented impulse := represented.sub represented.step

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
