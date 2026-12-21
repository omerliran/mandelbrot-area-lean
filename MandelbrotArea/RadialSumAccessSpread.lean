module

public import MandelbrotArea.RadialSumAccessDisk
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

/-!
# Transporting a limit on a connected region
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

variable {ι : Type} {Z : ι → ℂ → ℂ} {L₀ : Filter ι}

/-- On a connected set it suffices to have locally uniform bounds. -/
public lemma spread (b : IsPreconnected S)
    (o : ∀ v ∈ S, ∃ R A : ℝ, 0 < R ∧
      ∀ᶠ i in L₀, AnalyticOnNhd ℂ (fun y ↦ Z i y - f y) (ball v R) ∧
      ∀ y ∈ ball v R, Z i y ≠ f y ∧ dist (Z i y) (f y) < A)
    (r : x ∈ S) (j : y ∈ S)
    (t : Tendsto (fun i ↦ Z i x) L₀ (𝓝 (f x))) :
    Tendsto (fun i ↦ Z i y) L₀ (𝓝 (f y)) := by
  let P v := Tendsto (fun i ↦ Z i v) L₀ (𝓝 (f v))
  suffices l : P x ↔ P y from l.mp t
  apply b.induction₂ (fun v w ↦ P v ↔ P w) _ (fun _ _ _ _ _ _ ↦ Iff.trans)
    (fun _ _ _ _ ↦ Iff.symm) r j
  intro v m
  obtain ⟨R,A,p,h⟩ := o v m
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v (by positivity : 0 < R/4))]
    with w d
  rw [mem_ball] at d
  constructor
  · exact disk_point p A h (mem_closedBall.mpr (by linarith))
  have s : ball w (R/2) ⊆ ball v R := ball_subset_ball' (by linarith)
  apply disk_point (half_pos p) A _ (mem_closedBall.mpr (by rw [dist_comm]; linarith))
  filter_upwards [h] with i k
  exact ⟨k.1.mono s,fun z u ↦ k.2 z (s u)⟩

end Access

end
end MandelbrotArea.Periods.Renorm
