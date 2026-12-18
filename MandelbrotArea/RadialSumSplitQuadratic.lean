module

public import MandelbrotArea.RadialSumSplitOdd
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
# A fixed quadratic projection separates every ordered pair of centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Split

open Susceptibility
open Lauricella (K)

@[expose] public def weight : ℂ := (1 + ↑(Real.sqrt 7) * Complex.I)/2

public lemma reflection : conj weight = 1-weight := by
  rw [weight,map_div₀,map_add,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  ring

public lemma relation : weight^2-weight+2 = 0 := by
  have h : (↑(Real.sqrt 7) * Complex.I)^2 = -(7:ℂ) := by
    rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.I_sq]
    norm_num
  unfold weight
  linear_combination h/4

public lemma nonzero : weight ≠ 0 ∧ 1-weight ≠ 0 := by
  have h : weight*(1-weight) = 2 := by linear_combination -relation
  have d : weight*(1-weight) ≠ 0 := h.symm ▸ two_ne_zero
  exact ⟨left_ne_zero_of_mul d,right_ne_zero_of_mul d⟩

public lemma common (h : a ∈ centers) (e : b ∈ centers) :
    ∃ n, critical n a = 0 ∧ critical n b = 0 := by
  have t (c : ℂ) (m : ℕ) : (quad c)^[m+1] 0 = critical m c := by
    rw [iterate_succ_apply,critical_eq,quad]
    simp
  obtain ⟨p,u⟩ := h
  obtain ⟨q,v⟩ := e
  have l : 0 < (p+1)*(q+1) := by positivity
  have y : IsFixedPt ((quad a)^[p+1]) 0 := (t a p).trans u
  have z : IsFixedPt ((quad b)^[q+1]) 0 := (t b q).trans v
  refine ⟨(p+1)*(q+1)-1,?_⟩
  rw [← t,← t,Nat.sub_add_cancel l,iterate_mul,mul_comm (p+1),iterate_mul]
  exact ⟨y.iterate _,z.iterate _⟩

@[expose] public def project (a b : ℂ) := weight*a+(1-weight)*b

public lemma reflect (a b : ℂ) : conj (project a b) = project (conj b) (conj a) := by
  rw [project,project,map_add,map_mul,map_mul,map_sub,map_one,reflection]
  ring

public theorem distinguish (ha : a ∈ centers) (hb : b ∈ centers)
    (hc : c ∈ centers) (hz : z ∈ centers) (e : project a b = project c z) :
    a = c ∧ b = z := by
  unfold project at e
  have u : weight*(a-c) = (1-weight)*(z-b) := by linear_combination e
  by_cases q : a = c
  · rw [q,sub_self,mul_zero] at u
    exact ⟨q,(sub_eq_zero.mp ((mul_eq_zero.mp u.symm).resolve_left nonzero.2)).symm⟩
  have d : z ≠ b := fun l ↦ (mul_ne_zero nonzero.1 (sub_ne_zero.mpr q)) (by rw [u,l,sub_self,mul_zero])
  obtain ⟨i,p,r⟩ := common ha hc
  obtain ⟨j,s,t⟩ := common hz hb
  refine (impossible (separated p r q) (separated s t d)
    ((center_integral p).sub (center_integral r)) ((center_integral s).sub (center_integral t))
    ?_).elim
  linear_combination ((1-weight)*(a-c)-weight*(z-b))*u + ((a-c)+(z-b))^2*relation

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
