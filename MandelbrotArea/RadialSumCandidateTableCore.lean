module

public import MandelbrotArea.RadialSumCandidateFourTest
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
# Integer coefficient arithmetic and evaluation on products of disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four.Table

open MandelbrotArea.Periods.RadialSum.Candidate.Grid

/-- The operations needed for exact polynomial evaluation. -/
public class Ops (α : Type) where
  nil : α
  plus : α → α → α
  times : α → α → α
  weight : α → ℕ

public instance : Ops G where
  nil := ⟨0,0⟩
  plus := G.add
  times p q := ⟨p.x*q.x-p.y*q.y,p.x*q.y+p.y*q.x⟩
  weight p := p.x.natAbs+p.y.natAbs

open Ops
variable {α : Type} [Ops α]

@[expose] public def zip : List α → List α → List α
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys => plus x y :: zip xs ys

@[expose] public def conv : List α → List α → List α
  | [],_ => []
  | x::xs,ys => zip (ys.map (times x)) (nil :: conv xs ys)

public instance : Ops (List α) where
  nil := []
  plus := zip
  times := conv
  weight xs := (xs.map Ops.weight).sum

@[expose] public def number (p : G) : ℂ := ⟨p.x,p.y⟩

@[expose] public def eval (E : α → ℂ) (z : ℂ) : List α → ℂ
  | [] => 0
  | x::xs => E x + z*eval E z xs

public structure Valid (E : α → ℂ) : Prop where
  nil_eq : E nil = 0
  add_eq : ∀ x y, E (plus x y) = E x + E y
  mul_eq : ∀ x y, E (times x y) = E x * E y
  bound : ∀ x, ‖E x‖ ≤ Ops.weight x

public theorem integer : Valid number := by
  constructor
  · apply Complex.ext <;> simp [number,show (nil:G) = ⟨0,0⟩ from rfl]
  · intro x y
    apply Complex.ext <;> simp [number,show plus x y = x.add y from rfl,G.add]
  · intro x y
    have h : times x y = (⟨x.x*y.x-x.y*y.y,x.x*y.y+x.y*y.x⟩ : G) := rfl
    apply Complex.ext <;> simp [number,h,Complex.mul_re,Complex.mul_im]
  · intro x
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |(x.x:ℝ)|+|(x.y:ℝ)| ≤ ((x.x.natAbs+x.y.natAbs:ℕ):ℝ)
    simp

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
