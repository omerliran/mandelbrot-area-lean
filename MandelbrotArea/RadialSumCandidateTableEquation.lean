module

public import MandelbrotArea.RadialSumCandidateTableCircle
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
# The period-four equation on a polynomial tube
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

local infixl:65 " ⊕₀ " => Ops.plus
local infixl:70 " ⊗₀ " => Ops.times

/-- Homogenize the sextic in its parameter variable only. The arguments
of `k` are the signed coefficient and the exponent of the denominator. -/
@[expose] public def ringEq (k : ℤ → ℕ → α) (P Z : α) :=
  let u := P ⊗₀ P
  let v := u ⊗₀ P
  let w := u ⊗₀ u
  let y := Z ⊗₀ Z
  k 4096 0 ⊗₀ (v ⊗₀ v ⊕₀ k 3 1 ⊗₀ w ⊗₀ P ⊕₀ k 3 2 ⊗₀ w ⊕₀ k 3 3 ⊗₀ v
    ⊕₀ k 2 4 ⊗₀ u ⊕₀ k 1 6)
    ⊕₀ k 256 0 ⊗₀ Z ⊗₀ (k 1 2 ⊗₀ w ⊕₀ k 1 3 ⊗₀ v ⊕₀ k (-1) 4 ⊗₀ u ⊕₀ k (-3) 6)
    ⊕₀ k 16 0 ⊗₀ y ⊗₀ (k 3 6 ⊕₀ k (-1) 4 ⊗₀ u)
    ⊕₀ k (-1) 6 ⊗₀ y ⊗₀ Z

public lemma equation_eval (h : Valid E) {k : ℤ → ℕ → α}
    (t : ∀ i j, E (k i j) = i * c^j) (e : c ≠ 0) (P Z : α) :
    E (ringEq k P Z) = 4096*c^6*eqn (E P/c) (E Z) := by
  simp only [ringEq,h.add_eq,h.mul_eq,t,eqn]
  push_cast
  field_simp
  ring

public abbrev Bi := List (List G)

@[expose] public def scale (d : ℕ) (a : ℤ) (j : ℕ) : Bi := [[⟨a*d^j,0⟩]]
@[expose] public def argZ : Bi := [[⟨0,0⟩,⟨1,0⟩]]
@[expose] public def lift (H : List G) (r : ℕ) : Bi := [H,[⟨r,0⟩]]

@[expose] public def form (H : List G) (d r : ℕ) :=
  ringEq (scale d) (lift H r) argZ

public lemma scale_eval (d : ℕ) (a : ℤ) (j : ℕ) :
    eval (eval number z) w (scale d a j) = (a:ℂ)*d^j := by
  simp only [scale,eval,mul_zero,add_zero]
  have t (i : ℤ) : number ⟨i,0⟩ = (i:ℂ) := by apply Complex.ext <;> simp [number]
  rw [t]
  push_cast
  rfl

public lemma form_eval (p : ‖z‖ ≤ 1) (q : ‖w‖ ≤ 1) (H : List G) (b : 0 < d) (r : ℕ) :
    eval (eval number z) w (form H d r) =
      4096*(d:ℂ)^6*eqn ((eval number z H+(r:ℂ)*w)/d) z := by
  rw [form,equation_eval ((integer.disk p).disk q) (scale_eval d) (by exact_mod_cast b.ne')]
  have t (i : ℕ) : number ⟨i,0⟩ = (i:ℂ) := by apply Complex.ext <;> simp [number]
  have u : number ⟨0,0⟩ = 0 := by simpa using t 0
  have v : number ⟨1,0⟩ = 1 := by simpa using t 1
  simp only [lift,argZ,eval,mul_zero,add_zero,u,v,t,zero_mul,mul_one,zero_add,mul_comm w]

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
