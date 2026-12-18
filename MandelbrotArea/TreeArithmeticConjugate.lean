module

public import MandelbrotArea.TreeArithmeticIntegral
public import MandelbrotArea.CriticalNeighbor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An escaping conjugate preserves every vanishing coefficient
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

namespace Arithmetic

variable {K : Type} [Field K] (x : K)

@[expose] public def mark : ℕ → K
  | 0 => x
  | n+1 => mark n ^ 2 + x

@[expose] public def slope : ℕ → K
  | 0 => 1
  | n+1 => 2 * mark x n * slope n

public lemma map_mark (φ : K →+* ℂ) (i : ℕ) : φ (mark x i) = critical i (φ x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [mark,map_add,map_pow,ih]; rfl

public lemma map_slope (φ : K →+* ℂ) (i : ℕ) : φ (slope x i) = dyn (φ x) i := by
  induction i with
  | zero => exact map_one _
  | succ i ih => rw [slope,map_mul,map_mul,map_ofNat,map_mark,ih,dyn_succ]

public lemma mass_lifts (i : ℕ) : ∃ y : K, ∀ φ : K →+* ℂ, φ y = treeMass i (φ x) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _|i
    · exact ⟨1,fun φ ↦ by rw [map_one,mass_zero]⟩
    choose! y u using ih
    refine ⟨-∑ j ∈ Finset.range (i+1), y j * (slope x (i+1-j))⁻¹,fun φ ↦ ?_⟩
    rw [map_neg,map_sum,tree_rec]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j e ↦ ?_)
    rw [map_mul,u j (Finset.mem_range.mp e),map_inv₀,map_slope,reciprocal]

public lemma zero_iff (φ ψ : K →+* ℂ) (i : ℕ) :
    treeMass i (φ x) = 0 ↔ treeMass i (ψ x) = 0 := by
  obtain ⟨u,t⟩ := mass_lifts x i
  rw [← t φ,← t ψ,map_eq_zero_iff φ φ.injective,map_eq_zero_iff ψ ψ.injective]

public theorem some_escape [NumberField K] (φ : K →+* ℂ) (s : InfiniteReturns (φ x))
    (d : IsIntegral ℤ (φ x)) : ∃ ψ : K →+* ℂ, ψ x ∉ M := by
  by_contra! all
  have j : Injective (mark x) := by
    intro i k e
    have l := congrArg φ e
    rw [map_mark,map_mark] at l
    exact le_antisymm (le_of_not_gt (fun h ↦ Visits.different s h l.symm))
      (le_of_not_gt (fun h ↦ Visits.different s h l))
  have b : IsIntegral ℤ x := (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).mp d
  refine (Set.infinite_range_of_injective j)
    ((NumberField.Embeddings.finite_of_norm_le K ℂ 2).subset ?_)
  rintro _ ⟨n,rfl⟩
  refine ⟨?_,fun ψ ↦ by rw [map_mark]; exact critical_bound (all ψ) _⟩
  induction n with
  | zero => exact b
  | succ n ih => exact (ih.pow 2).add b

open IntermediateField

public theorem conjugate (s : InfiniteReturns c) (h : treeMass i c = 0) :
    ∃ z : ℂ, z ∉ M ∧ ∀ n, treeMass n c = 0 ↔ treeMass n z = 0 := by
  have d := mass_integral (c:=c) (fun j k ↦ avoids s (j+1)
    (candidate_iff.mpr ⟨j,Nat.lt_succ_self _,k⟩)) h
  have t : IsIntegral ℚ c := d.tower_top
  let _ := IntermediateField.adjoin.finiteDimensional t
  let _ : NumberField ℚ⟮c⟯ := NumberField.mk
  let y := AdjoinSimple.gen ℚ c
  let φ := (ℚ⟮c⟯).val.toRingHom
  obtain ⟨ψ,v⟩ := some_escape y φ s d
  exact ⟨ψ y,v,zero_iff y φ ψ⟩

end Arithmetic

end
end MandelbrotArea.Periods.Susceptibility
