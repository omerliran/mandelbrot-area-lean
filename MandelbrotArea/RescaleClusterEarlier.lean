module

public import MandelbrotArea.RescaleClusterFar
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
# Earlier centers linked across a complete annulus at every shielded return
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

namespace ClusterPath
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S V W : Set ℂ}

@[expose] public def prior (n : ℕ) : Set ℂ :=
  {z | ∃ j < n, critical j z = 0}

public theorem earlier (s : c ∈ exceptional) (f : ¬Ample c) (v : c ∈ closure centers)
    (b : 1 ≤ B) (l : 1 ≤ L) (q : 0 < ε) (t : ε ≤ 1) :
    ∀ᶠ n in atTop, Shielded c n B → ∀ a : ℂ, (∃ i ≤ n, critical i a = 0) →
      dist c a ≤ L*proximity c n →
      Crosses (prior n) a (dist c a - proximity c n) (dist c a + proximity c n) (ε * proximity c n) := by
  have z : 1 ≤ 12*L/ε := (one_le_div q).mpr (by linarith only [l,t])
  filter_upwards [Passage.shorter s f v b z] with n H
  rintro h a ⟨i,k,m⟩ y
  have p := proximity_pos s.2 n
  have u (w) (i : ℕ) (j : i ≤ n) (e : critical i w = 0) : proximity c n ≤ dist w c :=
    le_of_not_gt fun r ↦ gap_clear c n w (mem_ball.mpr r) _ (Nat.lt_succ_of_le j) e
  rw [show dist c a + proximity c n = 2*dist c a - (dist c a - proximity c n) by ring]
  refine far (mul_pos q p) (sub_nonneg.mpr (by rw [dist_comm];exact u a i k m))
    (by linarith only [mul_le_mul_of_nonneg_right t p.le]) rfl ?_ ?_
  · rintro w ⟨j,g,e⟩
    rw [sub_sub_cancel]
    exact u w j g.le e
  intro S A g o w d x
  have E : 12*L/ε * (ε * proximity c n / 4) = 3*(L*proximity c n) := by field_simp;ring
  refine H h (show 0 < ε * proximity c n / 4 by positivity) A g o
    (w.trans (closedBall_subset_closedBall (by rw [E];linarith only [y]))) ?_ a x i k m
  intro z j b r t l e
  exact (mem_ball.mp r).not_ge (by rw [dist_comm];exact d z j b ⟨t,l,e⟩)

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
