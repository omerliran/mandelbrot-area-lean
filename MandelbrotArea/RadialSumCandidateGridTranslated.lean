module

public import MandelbrotArea.RadialSumCandidateGridFast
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
# Validation of translated products and integer division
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

variable {l w x y d e c f b : ℕ}

private lemma shifted {s t : ℕ} {A : ℤ} (hl : 0 < l) (g : 1 ≤ (s-t)/l)
    (a : (s:ℤ)-t = A+(c:ℤ)*l) : (((s-t)/l:ℕ):ℤ) = A/(l:ℤ)+c := by
  have p : t ≤ s := by
    by_contra! v
    rw [Nat.sub_eq_zero_of_le v.le,Nat.zero_div] at g
    omega
  rw [Int.natCast_ediv,Int.natCast_sub p,a,Int.add_mul_ediv_right _ _ (by omega)]

public lemma real_value (hl : 0 < l) (g : 1 ≤ realStep l w c x y d e) :
    (realStep l w c x y d e : ℤ) =
      (((x:ℤ)-w)*((d:ℤ)-w)-((y:ℤ)-w)*((e:ℤ)-w))/(l:ℤ)+c := by
  change (((x*d+w*(y+e)+c*l-(y*e+w*(x+d)))/l : ℕ) : ℤ) = _
  refine shifted hl ?_ ?_
  · exact g
  push_cast
  ring

public lemma imag_value (hl : 0 < l) (g : 1 ≤ imagStep l w c x y d e) :
    (imagStep l w c x y d e : ℤ) =
      (((x:ℤ)-w)*((e:ℤ)-w)+((y:ℤ)-w)*((d:ℤ)-w))/(l:ℤ)+c := by
  change (((x*e+y*d+2*w*w+c*l-w*(x+y+d+e))/l : ℕ) : ℤ) = _
  refine shifted hl ?_ ?_
  · exact g
  push_cast
  ring

public lemma square_add {h : ℕ} (p : 1 ≤ realStep (L h) w c x y x y)
    (q : 1 ≤ imagStep (L h) w f x y x y) :
    decode w (realStep (L h) w c x y x y) (imagStep (L h) w f x y x y) =
      ((decode w x y).mul h (decode w x y)).add (decode w c f) := by
  have u : 0 < L h := by unfold L pad J; positivity
  simp only [decode,G.add,G.mul,real_value u p,imag_value u q]
  congr 1 <;> ring

public lemma scale_add {h : ℕ} (r : w = 2*b)
    (p : L h+1 ≤ 2*realStep (L h) w b x y d e+L h)
    (q : 1 ≤ 2*imagStep (L h) w b x y d e) :
    decode w (2*realStep (L h) w b x y d e+L h) (2*imagStep (L h) w b x y d e) =
      ((decode w x y).mul h (decode w d e)).double.add (unit h) := by
  have u : 0 < L h := by unfold L pad J; positivity
  have a := real_value (c:=b) (w:=w) (x:=x) (y:=y) (d:=d) (e:=e) u (by omega)
  have i := imag_value (c:=b) (w:=w) (x:=x) (y:=y) (d:=d) (e:=e) u (by omega)
  simp only [decode,G.add,G.mul,G.double,unit,Int.natCast_add,Int.natCast_mul,
    Nat.cast_ofNat,a,i]
  congr 1 <;> omega

public lemma scale {h : ℕ} (r : w = 2*b)
    (p : 1 ≤ 2*realStep (L h) w b x y d e)
    (q : 1 ≤ 2*imagStep (L h) w b x y d e) :
    decode w (2*realStep (L h) w b x y d e) (2*imagStep (L h) w b x y d e) =
      ((decode w x y).mul h (decode w d e)).double := by
  have u : 0 < L h := by unfold L pad J; positivity
  have a := real_value (c:=b) (w:=w) (x:=x) (y:=y) (d:=d) (e:=e) u (by omega)
  have i := imag_value (c:=b) (w:=w) (x:=x) (y:=y) (d:=d) (e:=e) u (by omega)
  simp only [decode,G.mul,G.double,Int.natCast_mul,Nat.cast_ofNat,a,i]
  congr 1 <;> omega

end Fast

end Candidate.Grid.Blocks

end
end MandelbrotArea.Periods.RadialSum
