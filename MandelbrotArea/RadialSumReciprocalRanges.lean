module

public import MandelbrotArea.RadialSumReciprocalBounds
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

/-!
# Splitting a double sum at a real frequency
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}

/-- Sum an early-mode estimate and pay for all higher modes using
the total mass only. No condition is imposed on the maximum frequency. -/
public theorem two_ranges {D : Turn → ℕ → ℝ} {b y N : ℝ}
    (g : BoundedCollar U δ M) (Q : 0 < q) (K : 0 < k)
    (b₀ : 0 ≤ b) (y₀ : 0 ≤ y) (N₀ : 0 ≤ N)
    (small : ∀ v : Turn, q < orderOf v.val → ∀ j : ℕ, 0 < j → (j:ℝ) ≤ N →
      D v j ≤ b * discount (k+2) v)
    (large : ∀ v : Turn, ∀ j : ℕ, N < (j:ℝ) →
      D v j ≤ y*(modeArea U v j + projected U v j))
    (F : Finset (Turn × ℕ)) (p : ∀ x ∈ F, q < orderOf x.1.val ∧ 0 < x.2) :
    (∑ x ∈ F, D x.1 x.2) ≤ b*N*(1/((k:ℝ)*q^k)) + y*budget U M := by
  let S := F.image Prod.fst
  let J := F.filter (fun x ↦ (x.2:ℝ) ≤ N)
  have s (v : Turn) (h : v ∈ S) : q < orderOf v.val := by
    obtain ⟨x,e,rfl⟩ := Finset.mem_image.mp h
    exact (p x e).1
  have t : J ⊆ S ×ˢ Finset.Icc 1 ⌊N⌋₊ := by
    intro x h
    obtain ⟨e,f⟩ := Finset.mem_filter.mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ e,
      Finset.mem_Icc.mpr ⟨(p x e).2,Nat.le_floor f⟩⟩
  have u : (∑ x ∈ J, D x.1 x.2) ≤ b*N*(1/((k:ℝ)*q^k)) := by
    refine (Finset.sum_le_sum (fun x h ↦ small x.1 (p x (Finset.mem_filter.mp h).1).1
      x.2 (p x (Finset.mem_filter.mp h).1).2 (Finset.mem_filter.mp h).2)).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg t (fun _ _ _ ↦
      by unfold discount; positivity)).trans ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← Finset.mul_sum,← mul_assoc]
    rw [mul_comm (⌊N⌋₊:ℝ) b]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le N₀) b₀)
      (denominator_tail K Q S s) (Finset.sum_nonneg fun _ _ ↦ by unfold discount; positivity)
      (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun x : Turn × ℕ ↦ (x.2:ℝ) ≤ N)]
  refine add_le_add u ?_
  refine (Finset.sum_le_sum (fun x h ↦ large _ _ (lt_of_not_ge (Finset.mem_filter.mp h).2))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mass_total g _) y₀

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
