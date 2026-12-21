module

public import MandelbrotArea.RadialSumWindowPoint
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

import Mathlib.Analysis.Complex.Poisson
/-!
# Conservation after summing over every component at a fixed projection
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


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

namespace Windows
variable {F G : Finset ℕ} {u v₀ : ℕ → ℂ} {D₀ : Finset (ℕ × ℕ)}

public lemma parent_sum (a : Scale s) (e : 1 < s) (F : Finset ℕ) :
    Summable (actualPart s F) :=
  Summable.of_nonneg_of_le (fun _ ↦ positive _ _) (cut_total a e F)
    (component_total.summable.mul_left (cap s))

public lemma base_sum (F : Finset ℕ) :
    Summable (fun U ↦ cost (cut F U)) :=
  Summable.of_nonneg_of_le (fun _ ↦ cost_nn _) (cut_le F) component_total.summable

public theorem inherited_sum_cut (a : Scale s) (e : 1 < s) (F : Finset ℕ) :
    HasSum (inheritedPart s F) ((∑' U, actualPart s F U)-∑' U, cost (cut F U)) := by
  have P (U : ↑components) : HasSum (fun v ↦ inheritedPart s F (U,v))
      (actualPart s F U-cost (cut F U)) :=
    balance a e (f:=cut F U) (admissible F (modes U))
  have G := (parent_sum a e F).hasSum.sub (base_sum F).hasSum
  have S : Summable (inheritedPart s F) := by
    apply (summable_prod_of_nonneg (f:=inheritedPart s F) (fun _ ↦ positive _ _)).mpr
    exact ⟨fun U ↦ (P U).summable,G.summable.congr fun U ↦ (P U).tsum_eq.symm⟩
  apply S.hasSum_iff.mpr
  rw [S.tsum_prod]
  exact (G.congr_fun (fun U ↦ (P U).tsum_eq)).tsum_eq

public theorem assigned_sum (a : Scale s) (e : 1 < s) (F : Finset ℕ) :
    HasSum (assigned s F) ((∑' U, actualPart s F U)-∑' U, cost (cut F U)) :=
  (Affine.distinct.hasSum_iff (f:=assigned s F)
    (fun _ h ↦ Function.extend_apply' _ _ _ h)).mp
    ((inherited_sum_cut a e F).congr_fun (fun x ↦ Affine.distinct.extend_apply (inheritedPart s F) (fun _ ↦ 0) x))

public lemma assigned_nn (s : ℝ) (F : Finset ℕ) (U : ↑components) :
    0 ≤ assigned s F U := by
  by_cases h : U ∈ range target
  · obtain ⟨e,rfl⟩ := h
    rw [assigned,Affine.distinct.extend_apply]
    exact positive _ _
  rw [assigned,Function.extend_apply' _ _ _ h]

public lemma prediction_nn (s : ℝ) (U : ↑components) :
    0 ≤ prediction s U := by
  by_cases h : U ∈ range target
  · obtain ⟨e,rfl⟩ := h
    rw [at_child]
    exact positive _ _
  rw [at_primitive _ h]

/-- Conservation of the projected energy for each finite set, after
summing the signed changes over all components. -/
public theorem conserve (a : Scale s) (e : 1 < s) (F : Finset ℕ) :
    HasSum (fun U ↦ actualPart s F U-assigned s F U) (∑' U, cost (cut F U)) := by
  have G := (parent_sum a e F).hasSum.sub (assigned_sum a e F)
  rwa [sub_sub_cancel] at G
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
