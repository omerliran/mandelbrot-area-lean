module

public import MandelbrotArea.RadialSumPairInverse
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
# Simultaneous Taylor arithmetic over the rational period algebra
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Arithmetic

open Polynomial

public abbrev Row := ℕ → ℚ[X] × ℚ[X]

@[expose] public def conv (p : ℕ) (f g : ℕ → ℚ[X]) (k : ℕ) :=
  (∑ i ∈ Finset.range (k+1), f i * g (k-i)) % exactPoly p

@[expose] public def step (p : ℕ) (x : Row) : ℕ → Row
  | 0 => fun k ↦ ((x k).2,if k = 0 then 1 else 0)
  | n+1 => fun k ↦
    let z := fun i ↦ (step p x n i).1
    let m := fun i ↦ (step p x n i).2
    (conv p z z k + (x k).1, 2*conv p z m k)

@[expose] public def solve (p k : ℕ) (x : Row) : ℚ[X] × ℚ[X] :=
  let v := step p x (p-1+1) (k+1)
  let m := (((if k+1 = 1 then 1 else 0) - v.2) * recip p (2*slope (p-1))) % exactPoly p
  (((m-v.1)*recip p (velocity (p-1))) % exactPoly p,m)

@[expose] public def build (p : ℕ) : ℕ → Row
  | 0 => fun i ↦ if i = 0 then (X % exactPoly p,0) else 0
  | k+1 => fun i ↦
    let x := build p k
    if i = k+1 then solve p k x else x i

@[expose] public def jet (p k : ℕ) := (build p k k).1

@[expose] public def read (u : Node p) (x : Row) : Jet.Row := fun i ↦
  (aeval (coordinate u) (x i).1,aeval (coordinate u) (x i).2)

public lemma read_conv (u : Node p) (f g : ℕ → ℚ[X]) (k : ℕ) :
    aeval (coordinate u) (conv p f g k) =
      Jet.conv (fun i ↦ aeval (coordinate u) (f i)) (fun i ↦ aeval (coordinate u) (g i)) k := by
  simp only [conv,Jet.conv,eval_mod,map_sum,map_mul]

public theorem read_step (u : Node p) (x : Row) (n : ℕ) :
    read u (step p x n) = Jet.step (read u x) n := by
  induction n with
  | zero =>
    funext i
    simp only [step,Jet.step,read]
    split_ifs <;> simp
  | succ n ih =>
    funext i
    simp only [step,Jet.step,← ih,read,map_add,read_conv,map_mul,map_ofNat]

public theorem read_build (u : Node p) (k : ℕ) :
    read u (build p k) = Jet.build (coordinate u) (p-1) k := by
  induction k with
  | zero =>
    funext i
    simp only [build,Jet.build,read]
    split_ifs <;> simp [eval_mod]
  | succ k ih =>
    funext i
    simp only [build,Jet.build,← ih,read]
    by_cases t : i = k+1
    · simp only [t,ite_true,solve,Jet.solve,← read_step,read,eval_mod,map_mul,map_sub,
        speed_inv,tangent_inv,div_eq_mul_inv]
      split_ifs <;> simp
    simp only [ite_eq_right t]

public theorem jet_eval (u : Node p) (k : ℕ) :
    aeval (coordinate u) (jet p k) = column k u := by
  have h := congrArg (fun y : Jet.Row ↦ (y k).1) (read_build u k)
  change aeval (coordinate u) (jet p k) = Jet.value (coordinate u) (p-1) k at h
  rw [h,← mark_time u]
  exact Jet.value_eq _ _

public theorem power_trace (p k j : ℕ) :
    (residue p (jet p k ^ j) : ℂ) = ∑ u : Node p, column k u ^ j := by
  simp only [trace,map_pow,jet_eval]

end Arithmetic

end TracePair

end
end MandelbrotArea.Periods.RadialSum
