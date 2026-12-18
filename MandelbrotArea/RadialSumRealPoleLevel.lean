module

public import MandelbrotArea.RadialSumOffsetEndpoint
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
# At a fixed real pole, every return has explicit order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.RealPole

open Susceptibility
open Lauricella (K)

open Polynomial
open scoped Classical

@[expose] public def indexAt (p k : ℕ) := p*(k+1)-1

public lemma positive (u : Node p) : 0 < p := by
  have h := period_pos u.val
  rwa [Collar.mem_block.mp u.property] at h

public lemma time (d : 0 < p) (k : ℕ) : indexAt p k + 1 = p*(k+1) :=
  Nat.sub_add_cancel (Nat.mul_pos d (Nat.succ_pos _))

public lemma divides (d : 0 < p) (k : ℕ) : p ∣ indexAt p k + 1 := by
  rw [time d]
  exact dvd_mul_right _ _

public lemma rank (u : Node p) (k : ℕ) : Project.rank (indexAt p k) (central u.val) = k := by
  rw [Project.rank,time (positive u),Project.order,Nat.mul_div_cancel_left _ (positive u),
    Nat.add_sub_cancel]

public lemma label (u : Node p) (k : ℕ) : Project.tag u ∈ Project.pairs (indexAt p k) :=
  Finset.mem_product.mpr ⟨Project.root (divides (positive u) _) u,
    Project.root (divides (positive u) _) (Split.flip p u)⟩

public lemma length (u : Node p) (k : ℕ) : Project.length (indexAt p k) (Project.tag u) = 2*k+1 := by
  simp only [Project.length,Project.tag,rank,two_mul]

public lemma slope (u : Node p) :
    deriv (inverseBranch (central u.val)).g 0 = column 1 u := by
  rw [← Reversion.zero (deriv (inverseBranch (central u.val)).g),Reversion.diff]
  simp only [Nat.cast_zero,zero_add,one_mul]
  rfl

public lemma nonzero (u : Node p) : column 1 u ≠ 0 :=
  (slope u) ▸ right_ne_zero_of_mul_eq_one (inverseBranch (central u.val)).derivative

@[expose] public def term (u : Node p) (k : ℕ) :=
  Project.translated (central u.val).val
    (Project.localTrace (indexAt p k) (central u.val).val)

public theorem highest (u : Node p) (k : ℕ) :
    term u k k = (column 1 u)^(k+1)/(k+1:ℂ) := by
  have e := Project.top (Project.root (divides (positive u) k) u)
  rw [rank,Project.order,slope,← Nat.cast_add_one,time (positive u),Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,mul_div_mul_left _ _ (show (p:ℂ) ≠ 0 by
      exact_mod_cast (positive u).ne')] at e
  exact e

public lemma vanishes (u : Node p) (l : k < i) : term u k i = 0 :=
  Project.after (Project.root (divides (positive u) k) u) (by rw [rank]; exact l)

end TracePair.RealPole

end
end MandelbrotArea.Periods.RadialSum
