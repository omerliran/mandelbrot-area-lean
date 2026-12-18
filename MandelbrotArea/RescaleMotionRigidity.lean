module

public import MandelbrotArea.RescaleMotionExterior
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

/-!
# Rigidity of every sufficiently deep return with a clear invariant core
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Motion
variable {S D : Set ℂ}

open Powers

@[expose] public def uniform (δ ε : ℝ) (D : Set ℂ) :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ frontier MandelbrotArea.M → ¬Ample c →
    ∀ᶠ n in atTop, ∀ {R : ℝ} {S : Set ℂ}, Clear.Core c n R S → Contacts.Deep c n B →
      model n c ∈ D → ∀ a : ℂ, (1+δ)*dist a c ≤ proximity c n →
        dist (model n a) (model n c) < ε

public theorem compact (k : IsCompact D) (d : 0 < δ) (v : 0 < ε) : uniform δ ε D := by
  apply k.induction_on (p:=uniform δ ε)
  · refine ⟨1,le_rfl,?_⟩
    intro c _ _
    exact Eventually.of_forall fun n _ _ _ _ e ↦ False.elim e
  · rintro _ _ j ⟨B,b,p⟩
    refine ⟨B,b,?_⟩
    intro c h f
    filter_upwards [p h f] with n t
    intro R S u z x
    exact t u z (j x)
  · rintro _ _ ⟨B,b,p⟩ ⟨C,g,j⟩
    refine ⟨max B C,b.trans (le_max_left _ _),?_⟩
    intro c h f
    filter_upwards [p h f,j h f] with n s t
    intro R S u z x
    exact x.elim (s u (weaker z (le_max_left _ _))) (t u (weaker z (le_max_right _ _)))
  intro y _
  by_cases a : y ∈ frontier MandelbrotArea.M
  · obtain ⟨B,r,b,t,p⟩ := Powers.boundary (by norm_num : (1:ℝ) ≤ 16) d v a
    refine ⟨ball y r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ t),B,b,?_⟩
    intro c h f
    filter_upwards [p (frontier_subset h).2 f] with n s
    intro R S u z x
    exact s z u.multiplier (mem_ball.mp x)
  obtain ⟨B,r,b,t,p⟩ := away a
  refine ⟨ball y r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ t),B,b,?_⟩
  intro c h _
  exact Eventually.of_forall fun n _ _ u z x ↦ False.elim ((p h u z).not_gt (mem_ball.mp x))

public theorem rigidity (d : 0 < δ) (v : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ frontier MandelbrotArea.M → ¬Ample c →
      ∀ᶠ n in atTop, ∀ {R : ℝ} {S : Set ℂ}, Clear.Core c n R S → Contacts.Deep c n B →
        ∀ a : ℂ, (1+δ)*dist a c ≤ proximity c n → dist (model n a) (model n c) < ε := by
  obtain ⟨B,b,p⟩ := compact (isCompact_closedBall 0 16) d v
  refine ⟨B,b,?_⟩
  intro c h f
  filter_upwards [p h f] with n j
  intro R S u z
  exact j u z (mem_closedBall_zero_iff.mpr (model_size u.multiplier))

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
