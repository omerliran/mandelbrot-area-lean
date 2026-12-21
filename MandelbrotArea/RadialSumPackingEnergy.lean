module

public import MandelbrotArea.RadialSumPackingShells
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# A logarithmic bound on the squared displacements
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

variable {ι : Type} {I : Finset ι} {X : ι → ℂ} {ρ : ι → ℝ}

/-- A logarithmic estimate independent of the number of disks. -/
public theorem relative (q : 0 < R) (v : 1 ≤ D)
    (u : ∀ i ∈ I, 0 < ρ i ∧ ρ i ≤ dist (X i) p ∧ dist (X i) p ≤ R)
    (d : (I : Set ι).PairwiseDisjoint (fun i ↦ ball (X i) (ρ i)))
    (b : ∀ i ∈ I, R ≤ D*dist (X i) p) :
    ∑ i ∈ I, (ρ i/dist (X i) p)^2 ≤ 16*(Real.log D/Real.log 2+2) := by
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let N := ⌈Real.log D/Real.log 2⌉₊
  have k : D ≤ 2^N := by
    rw [← Real.log_le_log_iff (zero_lt_one.trans_le v) (by positivity),Real.log_pow,
      ← div_le_iff₀ t]
    exact Nat.le_ceil _
  have h := shells q u d (fun i a ↦ (b i a).trans (mul_le_mul_of_nonneg_right k dist_nonneg))
  apply h.trans
  have l : (N:ℝ) < Real.log D/Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg v) t.le)
  linarith only [l]

/-- Energy of a finite family of logarithmic steps. -/
public theorem energy {J : ι → ℂ} (q : 0 < R) (v : 1 ≤ D)
    (u : ∀ i ∈ I, 0 < ρ i ∧ ρ i ≤ dist (X i) p ∧ dist (X i) p ≤ R)
    (d : (I : Set ι).PairwiseDisjoint (fun i ↦ ball (X i) (ρ i)))
    (b : ∀ i ∈ I, R ≤ D*dist (X i) p)
    (l : ∀ i ∈ I, ‖J i‖ ≤ 384 * (ρ i/dist (X i) p)) :
    ∑ i ∈ I, ‖J i‖^2 ≤ 384^2 * (16*(Real.log D/Real.log 2+2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (relative q v u d b) (sq_nonneg 384))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i a
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (l i a) 2

end Packing

end
end MandelbrotArea.Periods.Renorm
