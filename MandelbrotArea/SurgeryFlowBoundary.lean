module

public import MandelbrotArea.SurgeryFlowReverse
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# An intermediate multiplier circle between a mark and an exterior point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


public theorem boundary (a : AnalyticOnNhd ℂ f Renorm.disk) (u : InjOn f Renorm.disk)
    (l : c ∉ f '' Renorm.disk) (h : ‖z‖ ≤ r) (v : r < 1) :
    ∃ w : ℂ, ‖w‖ = r ∧ dist (f w) (f z) ≤ dist c (f z) := by
  let K := f '' closedBall 0 r
  have sub : closedBall (0:ℂ) r ⊆ Renorm.disk := closedBall_subset_ball v
  have cp : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (a.continuousOn.mono sub)
  have y : f z ∈ K := mem_image_of_mem _ (mem_closedBall_zero_iff.mpr h)
  obtain ⟨y,b,e⟩ := cp.exists_mem_frontier_infDist_compl_eq_dist y
  obtain ⟨w,m,rfl⟩ := cp.isClosed.frontier_subset b
  refine ⟨w,le_antisymm (mem_closedBall_zero_iff.mp m) (not_lt.mp ?_),?_⟩
  · intro i
    obtain ⟨s,p,j⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr i))
    have k := (j.trans ball_subset_closedBall).trans sub
    have r := koebe_quarter' (a.mono k) (u.mono k)
    have t := norm_pos_iff.mpr (u.deriv_ne_zero isOpen_ball (sub m) (a _ (sub m)))
    exact b.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _
      (show 0 < s*‖deriv f w‖/4 by positivity))
      (r.trans (image_mono (j.trans ball_subset_closedBall)))))
  rw [dist_comm,← e,dist_comm c]
  exact infDist_le_dist_of_mem (show c ∈ Kᶜ from fun h ↦ l (image_mono sub h))

public lemma move (G : ↑components) (u : c ∉ attracting) (w : ‖z‖ < 1) :
    ∃ y : ℂ, 1/2 ≤ ‖y‖ ∧ ‖y‖ < 1 ∧ 1-‖y‖ = (1-‖z‖)/512 ∧
      dist (Dirichlet.g G y) (Dirichlet.g G z) ≤ dist c (Dirichlet.g G z) := by
  obtain ⟨y,m,h⟩ := boundary (Approach.univalent G).ana (Approach.univalent G).inj
    (Approach.omission u G) (show ‖z‖ ≤ 1-(1-‖z‖)/512 by linarith only [w])
    (by linarith only [w])
  exact ⟨y,by linarith only [m,norm_nonneg z],by linarith only [m,w],
    by linarith only [m],h⟩

end Flow

end
end MandelbrotArea.Periods.Surgery
