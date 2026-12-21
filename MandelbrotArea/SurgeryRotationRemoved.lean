module

public import MandelbrotArea.SurgeryRotationCoefficients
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Deleting any fixed number of final entries has negligible cost
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


@[expose] public def removed (c : ℂ) (n i : ℕ) :=
  (partialSum c (n+1-i) - partialSum c (n+1)) / (Renorm.weights c n : ℂ)

public lemma removed_bound (c : ℂ) (n i : ℕ) :
    ‖removed c n i‖ ≤ 1 := by
  have j := Nat.sub_le (n+1) i
  have p := Renorm.weights_pos c n
  rw [removed,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_le_iff₀ p,one_mul,partialSum,partialSum,← Finset.sum_range_add_sum_Ico _ j,
    sub_add_cancel_left,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_inv]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ l ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp l).2) (fun _ _ _ ↦ by positivity)

public lemma removed_zero (s : InfiniteReturns c) (i : ℕ) :
    Tendsto (fun n ↦ removed c n i) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p ↦ ?_
  let δ := ε/((i:ℝ)+1)
  have q : 0 < δ := by unfold δ; positivity
  filter_upwards [single s q] with n g
  have j := Nat.sub_le (n+1) i
  have y := Renorm.weights_pos c n
  rw [dist_zero_right,removed,norm_div,Complex.norm_real,Real.norm_of_nonneg y.le,
    div_lt_iff₀ y,partialSum,partialSum,← Finset.sum_range_add_sum_Ico _ j,
    sub_add_cancel_left,norm_neg]
  apply (norm_sum_le _ _).trans_lt
  simp only [norm_inv]
  have e : (i:ℝ)*δ < ε := by
    rw [show δ = ε/((i:ℝ)+1) from rfl,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  refine (Finset.sum_le_card_nsmul _ _ (δ*Renorm.weights c n)
    (fun l v ↦ g l (Nat.le_of_lt_succ (Finset.mem_Ico.mp v).2))).trans_lt ?_
  rw [Nat.card_Ico,nsmul_eq_mul,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ y
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show n+1-(n+1-i) ≤ i by omega)) q.le).trans_lt e
end Phase

end
end MandelbrotArea.Periods.Susceptibility
