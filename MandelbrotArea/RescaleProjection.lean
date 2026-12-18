module

public import MandelbrotArea.RescaleNodes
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# A point of large derivative gives exterior marks at every larger radius
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Surgery.Barrier hiding shift
open Surgery.Barrier renaming shift → moved

@[expose] public def small (f : ℂ → ℂ) (c : ℂ) :=
  closedBall c 1 ∩ {z | ‖deriv f z‖ ≤ 1}

public lemma compact (a : AnalyticOnNhd ℂ f univ) :
    IsCompact (small f c) :=
  (isCompact_closedBall c 1).inter_right
    (isClosed_le (continuous_iff_continuousAt.mpr
      (fun z ↦ (a z (mem_univ z)).deriv.continuousAt.norm)) continuous_const)

public lemma projection (a : AnalyticOnNhd ℂ f univ)
    (p : 0 < r) (x₀ : dist x c ≤ r) (v : 2 ≤ ‖deriv f x‖) :
    ∃ Q : ℝ → ℂ, ∀ b, 1 < b → dist (Q b) c = r*b ∧ 2 ≤ ‖deriv f (Q b)‖ := by
  suffices ∀ b, ∃ y, 1 < b → dist y c = r*b ∧ 2 ≤ ‖deriv f y‖ by
    choose Q t using this
    exact ⟨Q,t⟩
  intro b
  by_cases k : 1 < b
  · have e := lt_mul_of_one_lt_right p k
    have d := p.trans e
    obtain ⟨y,l,w⟩ := (isCompact_sphere c (r*b)).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr d.le)
      (a.deriv.continuousOn.norm.mono (subset_univ _))
    refine ⟨y,fun _ ↦ ⟨mem_sphere.mp l,v.trans ?_⟩⟩
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (a.deriv.differentiableOn.mono (subset_univ _)).diffContOnCl
    · rw [frontier_ball c d.ne']
      exact fun _ i ↦ w i
    exact subset_closure (mem_ball.mpr (x₀.trans_lt e))
  exact ⟨0,fun h ↦ (k h).elim⟩

public lemma avoid (a : AnalyticOnNhd ℂ f univ) (k : c ∈ small f c)
    (j : ∀ b, 1 < b → 2 ≤ ‖deriv f (Q b)‖) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ b, 1 < b → ∀ z ∈ small f c,
      0 < dist z (Q b) ∧ ε * dist z c ≤ dist z (Q b) := by
  let V := ball c 2 ∩ {z | ‖deriv f z‖ < 2}
  have v : IsOpen V := isOpen_ball.inter
    (isOpen_lt (continuous_iff_continuousAt.mpr
      (fun z ↦ (a z (mem_univ z)).deriv.continuousAt.norm)) continuous_const)
  have h : small f c ⊆ V := fun _ t ↦
    ⟨closedBall_subset_ball (by norm_num) t.1,lt_of_le_of_lt t.2 (by norm_num : (1:ℝ)<2)⟩
  obtain ⟨ε,p,e,u⟩ := Surgery.Barrier.buffer (S:=V)
    (isBounded_ball.subset inter_subset_left) v (compact a) h k
  exact ⟨ε,p,e,fun b l ↦ u (Q b) (fun t ↦ (j b l).not_gt t.2)⟩

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
