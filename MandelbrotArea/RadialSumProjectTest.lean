module

public import MandelbrotArea.RadialSumProjectHermite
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
# Correlating the critical moments at infinity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open scoped Classical

@[expose] public def channel (n : ℕ) (j : ℕ) :=
  coeff (reflected (n+1)) (j+1)/(n+1:ℂ)

@[expose] public def allPairs (n : ℕ) := mix (channel n) (channel n)

public lemma split (n : ℕ) :
    channel n = ∑ a ∈ Susceptibility.roots n, localTrace n a.val := by
  funext j
  rw [channel,all_tests,tests_supported (f:=fun x ↦ x^j)
    (fun _ _ ↦ analyticAt_id.fun_pow _),Finset.sum_div,Finset.sum_apply]
  rfl

public lemma local_value {u : ↑centers} (h : u ∈ Susceptibility.roots n) :
    localTrace n u.val 0 = coefficient u ((n+1)/duration u) := by
  have e := power_kernel h 0
  simp only [Nat.cast_zero,zero_add,one_mul,pow_one] at e
  rw [localTrace,tested_root u h (f:=fun x ↦ x^0) (analyticAt_id.fun_pow _)]
  change kernel n u (fun x ↦ x^0) / (n+1:ℂ) = _
  rw [e,mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
  rfl

public lemma mix_left {ι : Type} (s : Finset ι) (F : ι → ListSpace) (t : ListSpace) :
    mix (∑ i ∈ s, F i) t = ∑ i ∈ s, mix (F i) t := by
  funext j
  simp only [mix,Finset.sum_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

public lemma mix_right {ι : Type} (s : Finset ι) (F : ι → ListSpace) (t : ListSpace) :
    mix t (∑ i ∈ s, F i) = ∑ i ∈ s, mix t (F i) := by
  funext j
  simp only [mix,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

public theorem split_pairs (n : ℕ) :
    allPairs n = ∑ a ∈ Susceptibility.roots n, ∑ b ∈ Susceptibility.roots n,
      mix (localTrace n a.val) (localTrace n b.val) := by
  rw [allPairs,split,mix_left]
  exact Finset.sum_congr rfl fun _ _ ↦ mix_right _ _ _

@[expose] public def spectrum (n : ℕ) :=
  (Susceptibility.roots n ×ˢ Susceptibility.roots n).image
    (fun t ↦ Split.project t.1.val t.2.val)

public lemma included {u v : ↑centers} (h : u ∈ Susceptibility.roots n)
    (t : v ∈ Susceptibility.roots n) : Split.project u.val v.val ∈ spectrum n :=
  Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨h,t⟩,rfl⟩

@[expose] public def isolate (n : ℕ) (x : ℂ) :=
  hermite (2*n+1) (Lagrange.basis (spectrum n) id x)

public theorem isolate_away {u v : ↑centers} (h : u ∈ Susceptibility.roots n)
    (t : v ∈ Susceptibility.roots n) (d : z ≠ Split.project u.val v.val) :
    Polynomial.aeval shift (isolate n z) (mix (localTrace n u.val) (localTrace n v.val)) = 0 :=
  off (pair_order n _ _) (Lagrange.eval_basis_of_ne (v:=id) d (included h t))

public theorem isolate_self {u v : ↑centers} (h : u ∈ Susceptibility.roots n)
    (t : v ∈ Susceptibility.roots n) :
    Polynomial.aeval shift (isolate n (Split.project u.val v.val))
      (mix (localTrace n u.val) (localTrace n v.val)) =
      mix (localTrace n u.val) (localTrace n v.val) :=
  selected (pair_order n _ _) (Lagrange.eval_basis_self injective_id.injOn (included h t))

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
