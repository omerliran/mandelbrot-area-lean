module

public import MandelbrotArea.RadialSumLogGapBinary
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
# Character support by total binary degree on the nonzero periodic points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Gap

open Polynomial

@[expose] public def phases (n : ℕ) := nthRootsFinset (modulus n) (1:ℂ)

public lemma power_eq (t : 0 < n) (e : z ∈ phases n) : z^(modulus n) = 1 :=
  (mem_nthRootsFinset (modulus_pos t) _).mp e

public lemma phase_ne (t : 0 < n) (e : z ∈ phases n) : z ≠ 0 := by
  intro h
  have u := power_eq t e
  rw [h,zero_pow (modulus_pos t).ne'] at u
  exact zero_ne_one u

public theorem character {L : List ℕ} (t : 0 < L.length) (b : L.length < n) :
    ∑ z ∈ phases n, z^(bits L) = 0 := by
  have y := t.trans b
  have p := modulus_pos y
  have h := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero (gap t b))
  refine (Finset.sum_congr (s₂:=phases n) (g:=fun z ↦ z^(bits L % modulus n)) rfl ?_).trans
    (nthRoots_pow_sum p h (Nat.mod_lt _ p))
  intro z u
  calc
    z^(bits L) = z^(bits L % modulus n + modulus n * (bits L / modulus n)) :=
      congrArg (z^·) (Nat.mod_add_div _ _).symm
    _ = _ := by rw [pow_add,pow_mul,power_eq y u,one_pow,mul_one]

/-- Dual definition of the linear span of characters whose exponents
are sums of q powers of two. -/
@[expose] public def Grade (n q : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℂ → ℂ,
    (∀ L : List ℕ, L.length = q → ∑ z ∈ phases n, z^(bits L) * d z = 0) →
      ∑ z ∈ phases n, f z * d z = 0

namespace Grade

public lemma congr (h : Grade n q f) (e : ∀ z ∈ phases n, f z = g z) : Grade n q g := by
  intro d t
  exact (Finset.sum_congr rfl fun z u ↦ by rw [← e z u]).trans (h d t)

public lemma zero (n q : ℕ) : Grade n q (fun _ ↦ 0) := by
  intro d _
  simp

public lemma add (h : Grade n q f) (b : Grade n q g) :
    Grade n q (fun z ↦ f z + g z) := by
  intro d t
  simp only [add_mul,Finset.sum_add_distrib,h d t,b d t,add_zero]

public lemma sub (h : Grade n q f) (b : Grade n q g) :
    Grade n q (fun z ↦ f z - g z) := by
  intro d t
  simp only [sub_mul,Finset.sum_sub_distrib,h d t,b d t,sub_zero]

public lemma scale (h : Grade n q f) (a : ℂ) :
    Grade n q (fun z ↦ a * f z) := by
  intro d t
  simp only [mul_assoc,← Finset.mul_sum,h d t,mul_zero]

public lemma constant (n : ℕ) (a : ℂ) : Grade n 0 (fun _ ↦ a) := by
  intro d t
  have b := t [] rfl
  simp only [bits,List.map_nil,List.sum_nil,pow_zero,one_mul] at b
  rw [← Finset.mul_sum,b,mul_zero]

public lemma bit (n i : ℕ) : Grade n 1 (fun z ↦ z^(2^i)) := by
  intro d t
  simpa only [bits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using t [i] rfl

public lemma mul (a : Grade n i f) (b : Grade n j g) :
    Grade n (i+j) (fun z ↦ f z*g z) := by
  intro d t
  simp only [mul_assoc]
  apply a
  intro L e
  have u := b (fun z ↦ z^(bits L)*d z) (by
    intro M h
    have r := t (M++L) (by rw [List.length_append,e,h,add_comm])
    simpa only [bits,List.map_append,List.sum_append,pow_add,mul_assoc] using r)
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _).trans u

public lemma sum (s : Finset ℕ) {A : ℕ → ℂ → ℂ} (h : ∀ i ∈ s, Grade n q (A i)) :
    Grade n q (fun z ↦ ∑ i ∈ s, A i z) := by
  intro d t
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i u ↦ h _ u d t

public theorem vanishes (h : Grade n q f) (a : 0 < q) (b : q < n) :
    ∑ z ∈ phases n, f z = 0 := by
  have t := h (fun _ ↦ 1) (by
    rintro L rfl
    simpa only [mul_one] using character a b)
  simpa only [mul_one] using t

end Grade

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
