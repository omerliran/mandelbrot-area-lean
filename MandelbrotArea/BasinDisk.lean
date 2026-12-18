module

public import MandelbrotArea.BasinPhase
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Invariant disks in a marked attracting basin

We work with individual univalent disks. Pullback only needs a
single bounded disk at each step, with no uniformization assumption
on the full immediate basin.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

public structure BasinDisk (c p : ℂ) (n : ℕ) (g : ℂ → ℂ) (V : Set ℂ) : Prop where
  chart : DiskMap g V
  at_zero : g 0 = p
  stable : MapsTo ((quad c)^[n+1]) V V
  basin : ∀ x ∈ V, Approaches c p (n+1) x

public lemma Phase.initial (h : Phase c p n) : ∃ g V, BasinDisk c p n g V := by
  obtain ⟨R,r,m,b⟩ := attracting_neighborhood h.cycle
  let g := fun w : ℂ ↦ p+(R:ℂ)*w
  have ne : (R:ℂ) ≠ 0 := by exact_mod_cast r.ne'
  have a : AnalyticOnNhd ℂ g disk :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  refine ⟨g,ball p R,DiskMap.of_bij a ⟨?_,?_,?_⟩,by simp [g],m,b⟩
  · intro w hw
    rw [mem_ball,dist_eq_norm,show g w = _ from rfl,add_sub_cancel_left,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg r.le]
    exact mul_lt_of_lt_one_right r (mem_ball_zero_iff.mp hw)
  · exact fun _ _ _ _ e ↦ mul_left_cancel₀ ne (add_left_cancel e)
  · intro w hw
    refine ⟨(w-p)/(R:ℂ),?_,by simp [g,mul_div_cancel₀ _ ne]⟩
    rw [disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg r.le,
      div_lt_one r,← dist_eq_norm]
    exact hw

public lemma Approaches.size (h : Approaches c p q z) (a : c ∈ M) :
    ‖z‖ ≤ ‖p‖ + 2 := by
  obtain ⟨i,hi⟩ := (h.eventually (ball_mem_nhds p one_pos)).exists
  have y : ‖((quad c)^[q])^[i] z‖ ≤ ‖p‖+2 :=
    (norm_le_of_mem_closedBall (ball_subset_closedBall hi)).trans (by linarith)
  rw [← iterate_mul] at y
  suffices ∀ j, ∀ w : ℂ, ‖(quad c)^[j] w‖ ≤ ‖p‖+2 → ‖w‖ ≤ ‖p‖+2 from this _ _ y
  intro j
  induction j with
  | zero => exact fun w hw ↦ hw
  | succ j ih =>
    intro w hw
    rw [iterate_succ_apply] at hw
    have d := (norm_sub_le (quad c w) c).trans
      (add_le_add (ih _ hw) (show ‖c‖ ≤ 2 from critical_bound a 0))
    rw [quad,add_sub_cancel_right,norm_pow] at d
    by_contra! t
    nlinarith [norm_nonneg p]

namespace BasinDisk
variable (d : BasinDisk c p n g V)
include d

public lemma pos : 0 < ‖deriv g 0‖ :=
  norm_pos_iff.mpr (d.chart.bij.injOn.deriv_ne_zero isOpen_ball
    Charts.center_mem (d.chart.analytic _ Charts.center_mem))

public lemma bound (a : c ∈ M) : ‖deriv g 0‖ ≤ 2*‖p‖+2 := by
  have b : MapsTo g disk (closedBall (g 0) (2*‖p‖+2)) := by
    intro z hz
    rw [mem_closedBall,d.at_zero,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    linarith [(d.basin _ (d.chart.bij.mapsTo hz)).size a]
  simpa using Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun w hw ↦ (d.chart.analytic _ hw).differentiableAt.differentiableWithinAt) b one_pos

public lemma enlarge (a : DiskMap f U) (e : f 0 = p) (s : V ⊆ U)
    (m : MapsTo ((quad c)^[n+1]) U V) : BasinDisk c p n f U := by
  refine ⟨a,e,m.mono_right s,fun x hx ↦ (Approaches.back 1).mp ?_⟩
  exact d.basin _ (m hx)

public lemma avoids (h : Phase c p n) (i : ℕ) (l : i < n) :
    critical i c ∉ g '' disk := by
  rw [d.chart.bij.image_eq]
  exact fun b ↦ h.excludes i l (d.basin _ b)

end BasinDisk

end
end MandelbrotArea.Periods.ReturnJet
