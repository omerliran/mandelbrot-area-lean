module

public import MandelbrotArea.RadialSumPairDistinct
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
# Computing the pairing moments with no algebraic numbers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Arithmetic

open Polynomial

open scoped Classical
variable {I : Type} [Fintype I]

@[expose] public def occupancy (a : Fin j → Fin n) (i : Fin n) :=
  Fintype.card {l // a l = i}

public theorem gather (a : Fin j → Fin n) (v : Fin n → ℂ) :
    (∏ i, v i ^ occupancy a i) = ∏ l, v (a l) := by
  rw [← Fintype.prod_fiberwise a (fun l ↦ v (a l))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have e (t : {l // a l = i}) : v (a t.val) = v i := by rw [t.property]
  simp only [e,Finset.prod_const,Finset.card_univ,occupancy]

@[expose] public def reorder (u : Fin n ≃ I) : Equiv.Perm I ≃ (Fin n ↪ I) :=
  (Equiv.embeddingEquivOfFinite I).symm.trans (u.symm.embeddingCongr (Equiv.refl I))

public lemma reorder_apply (u : Fin n ≃ I) (σ : Equiv.Perm I) (i : Fin n) :
    reorder u σ i = σ (u i) := rfl

public theorem relabel (v : I → ℂ) (u : Fin n ≃ I) (a : Fin j → Fin n) :
    (∑ e : Fin n ↪ I, product v (occupancy a) e) = symmetric v (u ∘ a) := by
  rw [← Equiv.sum_comp (reorder u) (product v (occupancy a)),symmetric]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [product,reorder_apply,sample,comp_apply]
  exact gather a (fun i ↦ v (σ (u i)))

@[expose] public def orbitMoment (r : ℕ → ℚ) (n j : ℕ) :=
  ∑ a : Fin j → Fin n, (distinct r n (occupancy a))^2

public theorem compute {r : ℕ → ℚ} (v : I → ℂ) (a : ∀ k, (r k : ℂ) = ∑ i, v i ^ k)
    (b : n = Fintype.card I) (j : ℕ) :
    (orbitMoment r n j : ℂ) = powers v j := by
  let u := (Fintype.equivFinOfCardEq b.symm).symm
  rw [orbitMoment,Rat.cast_sum,expand,
    ← Equiv.sum_comp ((Equiv.refl (Fin j)).arrowCongr u) (fun x ↦ symmetric v x ^ 2)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Rat.cast_pow,eliminate v a,relabel v u]
  rfl

@[expose] public def localData (p k j : ℕ) :=
  (k:ℚ)^j * orbitMoment (fun d ↦ residue p (jet p k ^ d)) (count p) j

public theorem localData_eq (p k j : ℕ) :
    (localData p k j : ℂ) = ∑ h : Coupling p, ((k:ℂ) * pairing (chart p k) h) ^ j := by
  rw [localData,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    compute (column k) (power_trace p k) (count_eq p)]
  simp only [chart_eq,mul_pow,← Finset.mul_sum]
  exact congrArg ((k:ℂ)^j * ·) (powers_sum _ _).symm

public theorem localData_unpaired (n j : ℕ) :
    localData (atPeriod n) (atOrder n) j = localMoment n j := by
  apply Rat.cast_injective (α:=ℂ)
  rw [localData_eq,local_eq]
  rfl

/-- All inputs now involve rational data and finite index arithmetic. -/
@[expose] public def moments : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n+1, j => ∑ d ∈ Finset.range (j+1),
      localData (atPeriod n) (atOrder n) d * moments n (j-d) * (j.choose d:ℚ)

public theorem moments_eq (n j : ℕ) : moments n j = joint n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [moments,joint,localData_unpaired,ih]

public theorem moments_pos (n j : ℕ) : 0 < moments n j := by
  rw [moments_eq]
  exact joint_pos _ _

@[expose] public def ratio (j : ℕ) := moments (j+1) (j+1) / moments (j+1) j - 1

public theorem ratio_eq (j : ℕ) : ratio j = quotient j := by
  rw [ratio,moments_eq,moments_eq,quotient]

public theorem area_ratio :
    Tendsto (fun j ↦ (ratio j:ℝ)) atTop (𝓝 (volume.real attracting / π)) := by
  simp only [ratio_eq]
  exact area_quotient

public theorem radial_ratio :
    Tendsto (fun j ↦ -2*(π:ℂ)*(ratio j:ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  simp only [ratio_eq]
  exact radial_quotient

end Arithmetic

end TracePair

end
end MandelbrotArea.Periods.RadialSum
