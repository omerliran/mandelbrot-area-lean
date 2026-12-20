module

public import MandelbrotArea.TileGrowthSpread
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Counting positions in complete blocks
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- Within each block of q consecutive indices, a position in S
projects to R and forces the whole block to be in T. -/
public lemma blocks (R S T : Finset ℕ) (p : 0 < q) (d : q ∣ n)
    (h : ∀ i ∈ S, i < n ∧ i%q ∈ R)
    (f : ∀ i ∈ S, ∀ j < n, i ≤ j+q → j ≤ i+q → j ∈ T) :
    S.card*q ≤ R.card*T.card := by
  let u := fun a : ℕ × ℕ ↦ (a.1%q, q*(a.1/q)+a.2)
  have A : MapsTo u ↑(S ×ˢ Finset.range q) ↑(R ×ˢ T) := by
    rintro ⟨i,j⟩ W
    obtain ⟨a,b⟩ := Finset.mem_product.mp W
    have r : j < q := Finset.mem_range.mp b
    have M := Nat.lt_mul_div_succ i p
    rw [Nat.mul_add,Nat.mul_one] at M
    have Z := Nat.mul_div_le i q
    refine Finset.mem_product.mpr ⟨(h i a).2,f i a (q*(i/q)+j) ?_ (by omega) (by omega)⟩
    obtain ⟨k,rfl⟩ := d
    have G := (h i a).1
    rw [mul_comm q k] at G
    have U₀ := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul p).mpr G))
    rw [Nat.mul_succ] at U₀
    omega
  have B₀ : InjOn u ↑(S ×ˢ Finset.range q) := by
    rintro ⟨i,x⟩ H ⟨j,y⟩ G E
    have X : x < q := Finset.mem_range.mp (Finset.mem_product.mp H).2
    have Y : y < q := Finset.mem_range.mp (Finset.mem_product.mp G).2
    simp only [u,Prod.mk.injEq] at E
    have C := congrArg (fun z ↦ z%q) E.2
    have D := congrArg (fun z ↦ z/q) E.2
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt X,Nat.mod_eq_of_lt Y] at C
    simp only [Nat.mul_add_div p,Nat.div_eq_of_lt X,Nat.div_eq_of_lt Y,add_zero] at D
    have K := Nat.div_add_mod i q
    rw [D,E.1,Nat.div_add_mod] at K
    simp only [Prod.mk.injEq]
    exact ⟨K.symm,C⟩
  simpa only [Finset.card_product,Finset.card_range] using
    Finset.card_le_card_of_injOn u A B₀

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
