module

public import MandelbrotArea.RescaleMotionInterior
public import MandelbrotArea.ClearCore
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
# A bounded invariant core prevents escape of the limiting model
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

public lemma samples (h : Clear.Core c n R S) (j : ℕ) : ‖sample n j c‖ ≤ 8 := by
  have a := h.return_mem.iterate (j+1) h.zero
  rw [← iterate_mul,Nat.mul_comm,← Powers.index_succ,zero_start] at a
  rw [sample,norm_mul]
  exact h.size _ a

public theorem excludes (h : y ∉ MandelbrotArea.M) :
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∀ {c : ℂ} {n : ℕ} {R : ℝ} {S : Set ℂ},
      c ∉ attracting → Clear.Core c n R S →
      Contacts.Deep c n B → r ≤ dist (model n c) y := by
  obtain ⟨j,v⟩ := ((escape_large h).eventually (eventually_gt_atTop 9)).exists
  obtain ⟨r,t,g⟩ := Metric.mem_nhds_iff.mp
    (show {z | 9 < ‖critical j z‖} ∈ 𝓝 y from
      continuousAt_const.eventually_lt (critical_entire j).continuous.continuousAt.norm v)
  obtain ⟨B,b,m⟩ := approximate j (by norm_num : (1:ℝ) ≤ 16) zero_lt_one
  refine ⟨B,r,b,t,?_⟩
  intro c n R S p u k
  by_contra! a
  have w : 9 < ‖critical j (model n c)‖ := g (mem_ball.mpr a)
  have l := m (LocalSize.no_zero p n) k u.multiplier
  rw [norm_sub_rev] at l
  linarith only [w,samples u j,l,norm_sub_norm_le (critical j (model n c)) (sample n j c)]

public theorem away (h : y ∉ frontier MandelbrotArea.M) :
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∀ {c : ℂ} {n : ℕ} {R : ℝ} {S : Set ℂ},
      c ∈ frontier MandelbrotArea.M → Clear.Core c n R S →
      Contacts.Deep c n B → r ≤ dist (model n c) y := by
  by_cases u : y ∈ MandelbrotArea.M
  · obtain ⟨B,r,b,t,j⟩ := avoids (y:=y) (Classical.byContradiction fun a ↦ h ⟨subset_closure u,a⟩)
    exact ⟨B,r,b,t,fun k _ ↦ j k⟩
  obtain ⟨B,r,b,t,j⟩ := excludes u
  exact ⟨B,r,b,t,fun k ↦ j (frontier_subset k).2⟩

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
