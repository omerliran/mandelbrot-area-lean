module

public import MandelbrotArea.RadialSumCandidateGridFiltered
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
# Natural-number arithmetic for long critical orbits

Translate each Gaussian coordinate by twice the squared grid denominator.
A positive result of the truncated subtraction test guarantees that
the subsequent division agrees with Euclidean division in the integers.
The offset is used only for the arithmetic, never for the dynamical estimates.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid.Blocks

namespace Fast

local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div

@[expose] public def mag (w x : ℕ) := (x ⊟ w) ⊞ (w ⊟ x)

@[expose] public def realStep (l w c x y d e : ℕ) :=
  (x ⊠ d ⊞ w ⊠ (y ⊞ e) ⊞ c ⊠ l ⊟ (y ⊠ e ⊞ w ⊠ (x ⊞ d))) ⊘ l

@[expose] public def imagStep (l w c x y d e : ℕ) :=
  (x ⊠ e ⊞ y ⊠ d ⊞ 2 ⊠ w ⊠ w ⊞ c ⊠ l ⊟ w ⊠ (x ⊞ y ⊞ d ⊞ e)) ⊘ l

@[expose] public def amplifier (x y : ℕ) :=
  x ⊞ y ⊞ x ⊞ (y ⊟ x)

@[expose] public def decode (w x y : ℕ) : G :=
  ⟨(x:ℤ)-w,(y:ℤ)-w⟩

@[expose] public def recover (w x y d e k m u v t : ℕ) : Adaptive.Frame :=
  ⟨⟨decode w x y, decode w d e, decode w k m⟩,u,v,t⟩

@[expose] public def walk (h r l b w cx cy : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,x,y,d,e,k,m,u,v,t => (recover w x y d e k m u v t).ready h r
  | n+1,x,y,d,e,k,m,u,v,t =>
    let a := mag w x
    let f := mag w y
    let z := 1024 ⊠ (amplifier a f) ⊘ l ⊞ 2
    let j := (mag w d ⊞ mag w e ⊞ mag w k ⊞ mag w m) ⊘ l ⊞ 1
    let x' := realStep l w cx x y x y
    let y' := imagStep l w cy x y x y
    let d' := 2 ⊠ realStep l w b x y d e ⊞ l
    let e' := 2 ⊠ imagStep l w b x y d e
    let k' := 2 ⊠ realStep l w b x y k m
    let m' := 2 ⊠ imagStep l w b x y k m
    Nat.ble (2097152 ⊠ u) (J h) && Nat.ble b (H ⊠ (a ⊠ a ⊞ f ⊠ f)) &&
      Nat.ble 1 x' && Nat.ble 1 y' && Nat.ble (l ⊞ 1) d' &&
      Nat.ble 1 e' && Nat.ble 1 k' && Nat.ble 1 m' &&
      walk h r l b w cx cy n x' y' d' e' k' m'
        (z ⊠ u ⊘ 1024 ⊞ 3) (z ⊠ v ⊘ 1024 ⊞ 2 ⊠ u ⊠ j ⊞ 2)
        (z ⊠ t ⊘ 1024 ⊞ u ⊠ u ⊞ 3)

@[expose] public def run (h : ℕ) (p : Seed) :=
  let l := L h
  let b := l ⊠ l
  let w := 2 ⊠ b
  let cx := (p.c.x+w).toNat
  let cy := (p.c.y+w).toNat
  decide (-(w:ℤ) ≤ p.c.x) && decide (-(w:ℤ) ≤ p.c.y) &&
    walk h p.t l b w cx cy p.n cx cy (l ⊞ w) w (l ⊞ w) w 1 0 0

end Fast

end Candidate.Grid.Blocks

end
end MandelbrotArea.Periods.RadialSum
