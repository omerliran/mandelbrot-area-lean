module

public import MandelbrotArea.PerturbSquareDivide
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
/-!
# A smaller covered disk and univalence on the buffer
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Folding
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Surgery.Perturb
open DiskIndex
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}

/-- On a smaller disk Schwarz applied to the error gives a contraction
bound, so a near-identity coordinate cannot fold. -/
public lemma injective (l : R < B) (u : 2*ε < B-R)
    (a : AnalyticOnNhd ℂ f (ball 0 B)) (d : ∀ z ∈ ball 0 B, ‖f z-z‖ ≤ ε) :
    InjOn f (ball 0 R) := by
  let g : ℂ → ℂ := fun z ↦ f z-z
  have b : AnalyticOnNhd ℂ g (ball 0 B) := fun z m ↦ (a z m).fun_sub analyticAt_id
  have p := sub_pos.mpr l
  have k (x) (m : x ∈ ball (0:ℂ) R) : ‖deriv g x‖ ≤ 2*ε/(B-R) := by
    have i : ball x (B-R) ⊆ ball 0 B := ball_subset_ball' (by linarith [mem_ball.mp m])
    refine Complex.norm_deriv_le_div_of_mapsTo_ball (b.differentiableOn.mono i) ?_ p
    intro y v
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      dsimp only [g]
      linarith [d y (i v),d x (i (mem_ball_self p))])
  intro x m y h e
  have z := (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z w ↦ (b z (ball_subset_ball l.le w)).differentiableAt) k m h
  rw [show g y - g x = x - y from by dsimp [g];rw [e];ring, norm_sub_rev x y] at z
  by_contra j
  have t := mul_lt_mul_of_pos_right ((div_lt_one p).mpr u)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm j)))
  exact (not_lt.mpr z) (by simpa only [one_mul] using t)

/-- The winding on the outer circle is stable simultaneously for all
values of the inner closed disk. -/
public lemma cover (p : 0 < r) (q : r < R) (l : R < B) (u : ε < R-r)
    (a : AnalyticOnNhd ℂ f (ball 0 B)) (d : ∀ z ∈ ball 0 B, ‖f z-z‖ ≤ ε) :
    closedBall 0 r ⊆ f '' ball 0 R := by
  intro w m
  have i : closedBall (0:ℂ) R ⊆ ball 0 B := closedBall_subset_ball l
  have c : ContinuousOn (fun z ↦ f z-w) (closedBall 0 R) :=
    (a.continuousOn.mono i).sub continuousOn_const
  have h : Power (fun z ↦ f z-w) 0 1 (sphere 0 R) := by
    refine (power_shift (closedBall_subset_ball q m)).perturb
      (c.mono sphere_subset_closedBall) ?_
    intro z j
    rw [sub_sub_sub_cancel_right]
    refine (d z (i (sphere_subset_closedBall j))).trans_lt ?_
    have t : ‖z‖ = R := by simpa [mem_sphere] using j
    linarith [mem_closedBall_zero_iff.mp m,norm_sub_norm_le z w]
  obtain ⟨z,s,t⟩ := h.exists_root (p.trans q) Nat.one_pos c
  exact ⟨z,s,sub_eq_zero.mp t⟩

end Folding
end
end MandelbrotArea.Periods.Parapuzzle
