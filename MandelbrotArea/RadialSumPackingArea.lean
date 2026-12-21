module

public import MandelbrotArea.RadialSumPackingJump
public import MandelbrotArea.CutArea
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
# An absolute relative area bound for a single annulus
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

/-- Squared radii of disks in one annulus around a marked point. -/
public lemma area (q : 0 < R)
    (u : ∀ i ∈ I, 0 < ρ i ∧ ρ i ≤ dist (X i) p ∧ dist (X i) p ≤ R)
    (d : (I : Set ι).PairwiseDisjoint (fun i ↦ ball (X i) (ρ i))) :
    ∑ i ∈ I, (ρ i)^2 ≤ (2*R)^2 := by
  have H : (⋃ i ∈ I, ball (X i) (ρ i)) ⊆ ball p (2*R) := by
    intro y h
    obtain ⟨i,t,v⟩ := mem_iUnion₂.mp h
    exact mem_ball.mpr ((dist_triangle y (X i) p).trans_lt (by
      linarith only [mem_ball.mp v,(u i t).2.1,(u i t).2.2]))
  have M := measureReal_mono (μ:=volume) H measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset d (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),Univalent.Cut.ball_area _ (by positivity)] at M
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [Finset.sum_mul]
  apply le_trans (le_of_eq _) M
  exact Finset.sum_congr rfl fun i a ↦ (Univalent.Cut.ball_area _ (u i a).1.le).symm

public lemma shell (q : 0 < R)
    (u : ∀ i ∈ I, 0 < ρ i ∧ ρ i ≤ dist (X i) p ∧ dist (X i) p ≤ R)
    (d : (I : Set ι).PairwiseDisjoint (fun i ↦ ball (X i) (ρ i)))
    (b : ∀ i ∈ I, R/2 ≤ dist (X i) p) :
    ∑ i ∈ I, (ρ i/dist (X i) p)^2 ≤ 16 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (half_pos q))
  rw [Finset.sum_mul,show 16*(R/2)^2 = (2*R)^2 by ring]
  apply le_trans _ (area q u d)
  apply Finset.sum_le_sum
  intro i l
  have j := (half_pos q).trans_le (b _ l)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (div_nonneg (u _ l).1.le j.le) (half_pos q).le) _ 2
  exact (mul_le_mul_of_nonneg_left (b _ l) (div_nonneg (u _ l).1.le j.le)).trans
    (le_of_eq (div_mul_cancel₀ _ j.ne'))

end Packing

end
end MandelbrotArea.Periods.Renorm
