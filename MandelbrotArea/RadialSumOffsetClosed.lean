module

public import MandelbrotArea.RadialSumOffsetRationalOn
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
# Closure of rational generating functions under shifts and index weights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

open Laurent (RationalOn)
open Polynomial

public abbrev Seq := ℕ → ℚ

@[expose] public def Represents (s : Seq) (f : ℂ → ℂ) :=
  AnalyticOnNhd ℂ f disc ∧ ∀ n, coeff f n = (s n:ℂ)

@[expose] public def Closed (s : Seq) :=
  ∃ f : ℂ → ℂ, Represents s f ∧ RationalOn domain (fun u ↦ f (arg u))

variable {s t : Seq}

public theorem Represents.sum (h : Represents s f) (l : z ∈ disc) :
    HasSum (fun n ↦ (s n:ℂ)*z^n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball h.1.differentiableOn l).congr_fun fun i ↦ ?_
  rw [← h.2]
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

namespace Closed

public lemma congr (h : Closed s) (e : ∀ n, s n = t n) : Closed t :=
  funext e ▸ h

public lemma add (h : Closed s) (e : Closed t) : Closed (fun n ↦ s n + t n) := by
  obtain ⟨f,a,d⟩ := h
  obtain ⟨g,b,l⟩ := e
  refine ⟨fun z ↦ f z + g z,⟨fun _ p ↦ (a.1 _ p).fun_add (b.1 _ p),fun n ↦ ?_⟩,d.add l⟩
  rw [coeff_add (a.1 _ at_zero) (b.1 _ at_zero),a.2,b.2,Rat.cast_add]

public lemma scale (h : Closed s) (c : ℚ) : Closed (fun n ↦ c * s n) := by
  obtain ⟨f,a,d⟩ := h
  refine ⟨fun z ↦ (c:ℂ)*f z,⟨fun _ p ↦ analyticAt_const.fun_mul (a.1 _ p),fun n ↦ ?_⟩,
    (rational_const c).mul d⟩
  rw [Reversion.scale (a.1 _ at_zero),a.2,Rat.cast_mul]

public lemma shifted (h : Closed s) : Closed (fun n ↦ s (n+1)) := by
  obtain ⟨f,a,d⟩ := h
  refine ⟨dslope f 0,⟨fun _ p ↦ (a.1 _ p).dslope,fun n ↦ ?_⟩,?_⟩
  · rw [Reversion.divided (a.1 _ at_zero),a.2]
  apply transfer ((d.sub (rational_const (s 0))).div rational_arg (fun _ p ↦ arg_ne p))
  intro z p
  rw [dslope_of_ne _ (arg_ne p),slope_def_field,sub_zero,← a.2,Reversion.zero]

public lemma shift (h : Closed s) (i : ℕ) : Closed (fun n ↦ s (n+i)) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    exact ih.shifted.congr fun n ↦ by rw [show n+1+i=n+i.succ by omega]

public lemma euler (h : Closed s) : Closed (fun n ↦ n * s n) := by
  obtain ⟨f,a,d⟩ := h
  refine ⟨fun z ↦ z * deriv f z,⟨fun _ p ↦ analyticAt_id.fun_mul (a.1 _ p).deriv,
    fun n ↦ ?_⟩,euler_rational a.1 d⟩
  cases n with
  | zero => rw [Reversion.zero]; simp
  | succ n =>
    rw [Reversion.shift (a.1 _ at_zero).deriv,Reversion.diff,a.2]
    push_cast
    rfl

public theorem polynomial (h : Closed s) (P : ℚ[X]) :
    Closed (fun n ↦ P.eval (n:ℚ)*s n) := by
  induction P using Polynomial.induction_on with
  | C c => simpa only [eval_C] using h.scale c
  | add P Q i j => simpa only [eval_add,add_mul] using i.add j
  | monomial n c ih =>
    exact ih.euler.congr fun i ↦ by simp only [pow_succ,eval_mul,eval_X]; ring

end Closed

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
