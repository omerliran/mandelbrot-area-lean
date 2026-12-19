module

public import MandelbrotArea.RadialSumCandidateTableEquation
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
# A computable bound for selecting all six roots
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
open Ops

variable {α : Type} [Ops α] {E : α → ℂ} {xs ys : List α} {p q : G}

@[expose] public def neg (p : G) : G := ⟨-p.x,-p.y⟩

public lemma neg_eq (p : G) : number (neg p) = -number p := by
  apply Complex.ext <;> simp [number,neg]

public lemma norm_number (p : G) : ‖number p‖^2 = (p.sq:ℝ) := by
  rw [Complex.sq_norm]
  simp [number,G.sq,Complex.normSq_apply,pow_two,← abs_mul_abs_self]

@[expose] public def linear (A : Bi) : G :=
  (A[1]?.getD [])[0]?.getD ⟨0,0⟩

@[expose] public def remEq (A : Bi) : Bi := Ops.plus A [[],[neg (linear A)]]

public structure Tube where
  poly : List G
  center : G
  width : ℕ
  bound : ℕ

namespace Tube
variable (a : Tube)

@[expose] public def moved : List G := Ops.plus a.poly [neg a.center]
@[expose] public def check (d : ℕ) : Bool :=
  let P := form a.poly d a.width
  decide (4*(Ops.weight (remEq P))^2 < (linear P).sq) &&
  decide (a.width ≤ a.bound) &&
  decide (Ops.weight (conv a.moved (adj a.moved)) ≤ (a.bound-a.width)^2)

public lemma first (u : a.check d = true) :
    let P := form a.poly d a.width
    2*(Ops.weight (remEq P):ℝ) < ‖number (linear P)‖ := by
  dsimp only
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at u
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_number,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact_mod_cast u.1.1

public lemma inside (u : a.check d = true) (p : ‖z‖ ≤ 1) :
    ‖eval number z a.poly - number a.center‖ ≤ (a.bound:ℝ)-a.width := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at u
  have e : eval number z a.moved = eval number z a.poly - number a.center := by
    change eval number z (zip _ _) = _
    rw [integer.sum,eval,eval,neg_eq]
    ring
  rw [← e]
  refine disk _ p (sub_nonneg.mpr (by exact_mod_cast u.1.2)) ?_
  rw [← Nat.cast_sub u.1.2]
  exact_mod_cast u.2

end Tube

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
