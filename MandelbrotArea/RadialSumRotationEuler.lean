module

public import MandelbrotArea.RadialSumRotationPrime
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
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The mass of the identity rotation from two Euler products
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

public lemma geometric {v : ℝ} (t : 0 < k) (a : HasSum (fun n : ℕ ↦ 1/(n:ℝ)^k) v) :
    HasProd (fun r : Nat.Primes ↦ (1-1/(r:ℝ)^k)⁻¹) v := by
  have b := EulerProduct.eulerProduct_hasProd (f:=fun n : ℕ ↦ 1/(n:ℝ)^k) (by simp)
    (fun _ ↦ by rw [Nat.cast_mul,mul_pow,one_div,one_div,one_div,mul_inv])
    a.summable.norm (by simp [t.ne'])
  rw [a.tsum_eq] at b
  refine b.congr_fun fun r ↦ ?_
  have d : 1 < (r:ℝ)^k := one_lt_pow₀ (by exact_mod_cast r.property.one_lt) t.ne'
  have y : ‖1/(r:ℝ)^k‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity),one_div]
    exact inv_lt_one_of_one_lt₀ d
  rw [← (hasSum_geometric_of_norm_lt_one y).tsum_eq]
  exact tsum_congr fun e ↦ by rw [Nat.cast_pow,div_pow,one_pow,pow_right_comm]

public lemma prime_product (t : 0 < p) :
    HasProd (fun r : Nat.Primes ↦ if (r:ℕ) ∣ p then localFactor r else 1) (weight p) := by
  let f (q : ℕ) := if q ∣ p then localFactor q else 1
  change HasProd (f ∘ Subtype.val (p:=fun q : ℕ ↦ q ∈ {r | r.Prime})) (weight p)
  rw [hasProd_subtype_iff_mulIndicator]
  convert hasProd_prod_of_ne_finset_one (L:=SummationFilter.unconditional _)
    (f:={r | r.Prime}.mulIndicator f) (s:=p.primeFactors) ?_ using 1
  · refine Finset.prod_congr rfl fun q e ↦ ?_
    obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp e
    simp only [Set.mulIndicator_of_mem (show q ∈ {i : ℕ | i.Prime} from h),f,ite_eq_left d]
  intro r e
  by_cases b : r.Prime
  · have d : ¬r ∣ p := fun h ↦ e (Nat.mem_primeFactors.mpr ⟨b,h,t.ne'⟩)
    simp only [Set.mulIndicator_of_mem (show r ∈ {i : ℕ | i.Prime} from b),f,ite_eq_right d]
  exact Set.mulIndicator_of_notMem b _

public lemma factor_product (t : 0 < p) :
    HasProd (fun r : Nat.Primes ↦ localFactor r) (weight p * ∑' d, localSeries p d) := by
  have h := EulerProduct.eulerProduct_hasProd (series_one p) (series_mul p)
    (series_norm p) (series_zero p)
  refine ((prime_product t).mul h).congr_fun fun r ↦ ?_
  rw [local_sum _ r.property]
  split <;> simp

public theorem factor_total (t : 0 < p) :
    weight p * (∑' d, localSeries p d) = π^2/15 := by
  have x := (factor_product t).mul (geometric (by decide) hasSum_zeta_two)
  have h : weight p * (∑' d, localSeries p d) * (π^2/6) = π^4/90 := by
    refine x.unique ((geometric (by decide) hasSum_zeta_four).congr_fun fun r ↦ ?_)
    rw [localFactor,← mul_inv,show (1+1/(r:ℝ)^2)*(1-1/(r:ℝ)^2)=1-1/(r:ℝ)^4 by ring]
  rw [← mul_right_cancel_iff_of_pos (by positivity : 0 < π^2/6),h]
  ring

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
