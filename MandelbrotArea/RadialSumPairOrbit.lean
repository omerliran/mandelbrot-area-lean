module

public import MandelbrotArea.RadialSumPairField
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
# Positive rational moments of holomorphic pairings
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

open scoped Classical
variable {I R : Type} [Fintype I] [CommSemiring R]

/-- Both factors use the same holomorphic list. -/
@[expose] public def pairing (v : I → R) (s : Equiv.Perm I × Equiv.Perm I) :=
  ∑ i, v (s.1 i) * v (s.2 i)

@[expose] public def powers (v : I → R) (j : ℕ) :=
  ∑ s, pairing v s ^ j

@[expose] public def sample (v : I → R) (a : Fin j → I) (σ : Equiv.Perm I) :=
  ∏ l, v (σ (a l))

@[expose] public def symmetric (v : I → R) (a : Fin j → I) := ∑ σ, sample v a σ

public lemma shifted (v : I → R) (a : Fin j → I) (u : Equiv.Perm I) :
    (∑ σ : Equiv.Perm I, ∏ l, v (u (σ (a l)))) = symmetric v a := by
  exact Equiv.sum_comp (Equiv.mulLeft u) (sample v a)

public theorem symmetric_rational (a : Fin j → Node p) (k : ℕ) :
    ∃ q : ℚ, symmetric (column k) a = q := by
  let u := symmetric (value k) a
  have e (σ : Place) : σ u = symmetric (column k) a := by
    simp only [u,symmetric,sample,map_sum,map_prod,map_value]
    exact shifted (column k) a (action σ p)
  rw [← e basePlace]
  exact rational u (fun σ ↦ (e σ).trans (e _).symm)

public theorem expand (v : I → R) (j : ℕ) :
    powers v j = ∑ a : Fin j → I, symmetric v a ^ 2 := by
  have e (s : Equiv.Perm I × Equiv.Perm I) :
      pairing v s ^ j = ∑ a : Fin j → I, sample v a s.1 * sample v a s.2 := by
    have h := Fintype.prod_sum (κ:=fun _ : Fin j ↦ I)
      (fun _ i ↦ v (s.1 i) * v (s.2 i))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Finset.prod_mul_distrib,pairing,sample] using h
  simp only [powers,e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [symmetric,sq,Fintype.sum_prod_type,Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_sum Finset.univ (sample v a) (sample v a σ)).symm

public theorem nonnegative_rational (p k j : ℕ) :
    ∃ q : ℚ, 0 ≤ q ∧ powers (column (p:=p) k) j = q := by
  choose y h using fun a : Fin j → Node p ↦ symmetric_rational a k
  refine ⟨∑ a, (y a)^2,Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _),?_⟩
  rw [expand]
  simp only [h,Rat.cast_sum,Rat.cast_pow]

@[expose] public def size (v : I → ℂ) := ∑ i, ‖v i‖^2

public lemma size_nonneg (v : I → ℂ) : 0 ≤ size v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public theorem pairing_le (v : I → ℂ) (s : Equiv.Perm I × Equiv.Perm I) :
    ‖pairing v s‖ ≤ size v := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (‖v (s.1 i)‖^2 + ‖v (s.2 i)‖^2)/2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul]
      nlinarith [sq_nonneg (‖v (s.1 i)‖-‖v (s.2 i)‖)]
    _ = size v := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,
        Equiv.sum_comp s.1 (fun i ↦ ‖v i‖^2),Equiv.sum_comp s.2 (fun i ↦ ‖v i‖^2),size]
      ring

public theorem extremum (p : ℕ) :
    ∃ s : Equiv.Perm (Node p) × Equiv.Perm (Node p),
      ∀ k, pairing (column k) s = (size (column (p:=p) k) : ℂ) := by
  obtain ⟨τ,h⟩ := conjugate p
  refine ⟨(Equiv.refl _,τ),fun k ↦ ?_⟩
  rw [pairing,size,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.refl_apply,h,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end TracePair

end
end MandelbrotArea.Periods.RadialSum
