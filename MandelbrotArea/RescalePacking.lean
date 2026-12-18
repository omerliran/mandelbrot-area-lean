module

public import MandelbrotArea.RescaleValence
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
import Mathlib.MeasureTheory.Measure.Real

/-!
# A polynomial growth bound at the scale of the nearest terminal pair
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open MeasureTheory

public theorem pack {I : Finset ℂ} (o : 0 < d) (b : 1 ≤ R)
    (h : ∀ z ∈ I, z ∈ ball w (4*(R*d)))
    (l : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → d/2 ≤ dist x y) :
    (I.card:ℝ) ≤ 400 * R^2 := by
  let F := fun z : ℂ ↦ ball z (d/4)
  have a : 0 < R := zero_lt_one.trans_le b
  have u : (⋃ z ∈ I, F z) ⊆ ball w (5*(R*d)) := by
    intro x p
    obtain ⟨z,t,f⟩ := mem_iUnion₂.mp p
    exact mem_ball.mpr ((dist_triangle x z w).trans_lt (by
      linarith only [mem_ball.mp f,mem_ball.mp (h z t),mul_le_mul_of_nonneg_right b o.le,o]))
  have j : (↑I : Set ℂ).PairwiseDisjoint F := by
    intro x q y g e
    apply Set.disjoint_left.mpr
    intro z m k
    linarith only [dist_triangle_left x y z,mem_ball.mp m,mem_ball.mp k,l x q y g e]
  have v := measureReal_mono (μ:=volume) u measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset j (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),
    MandelbrotArea.Univalent.Cut.ball_area _ (by positivity)] at v
  have y := Finset.sum_congr (s₁:=I) (s₂:=I) rfl
    (fun z _ ↦ MandelbrotArea.Univalent.Cut.ball_area z (show 0 ≤ d/4 by positivity))
  unfold F at v
  rw [y,Finset.sum_const,nsmul_eq_mul] at v
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d^2*π by positivity)
  linarith only [v]

public structure Spacing (c : ℂ) (n : ℕ) (w : ℂ) (R d : ℝ) : Prop where
  root : (quad c)^[n] w = 0
  large : 1 ≤ R
  pos : 0 < d
  free : ∀ i < n, ∀ z ∈ ball w (4*(R*d)), (quad c)^[i] z ≠ 0
  split : ∀ x ∈ ball w (4*(R*d)), (quad c)^[n] x = 0 →
    ∀ y ∈ ball w (4*(R*d)), (quad c)^[n] y = 0 → x ≠ y → d/2 ≤ dist x y

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
