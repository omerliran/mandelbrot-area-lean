module

public import MandelbrotArea.ParameterCurvature
public import MandelbrotArea.SquaringChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Centered odd disks omitting the earlier critical values

One full return lifts any such disk to another of the same kind.
The conformal radii obey an exact squaring law. We do not assume a
global Böttcher coordinate.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

public structure Free (a : ℂ) (n : ℕ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g disk
  inj : InjOn g disk
  origin : g 0 = 0
  symmetric : ∀ z ∈ disk, g (-z) = -g z
  avoids : ∀ i < n, critical i a ∉ g '' disk

public theorem exists_free (e : ∀ i < n, critical i a ≠ 0) : ∃ g, Free a n g := by
  let U := ⋂ i ∈ Finset.range n, {critical i a}ᶜ
  have o : IsOpen U := isOpen_biInter_finset fun _ _ ↦ isClosed_singleton.isOpen_compl
  have m : (0 : ℂ) ∈ U :=
    mem_biInter fun i h ↦ show (0:ℂ) ≠ critical i a from (e i (Finset.mem_range.mp h)).symm
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o _ m
  have y : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  refine ⟨fun z ↦ (r:ℂ)*z,fun _ _ ↦ analyticAt_const.mul analyticAt_id,
    fun _ _ _ _ h ↦ mul_left_cancel₀ y h,by simp,fun _ _ ↦ by ring,?_⟩
  rintro i b ⟨z,hz,k⟩
  have d : (r:ℂ)*z ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp hz)
  exact (show (r:ℂ)*z ≠ critical i a from
    mem_iInter₂.mp (s d) i (Finset.mem_range.mpr b)) k

public lemma root_chart {l : ℂ → ℂ} (an : AnalyticOnNhd ℂ l disk)
    (v : l 0 = quad a z) (nz : ∀ w ∈ disk, l w - a ≠ 0) :
    ∃ r, AnalyticOnNhd ℂ r disk ∧ r 0 = z ∧ ∀ w ∈ disk, quad a (r w) = l w := by
  have y : AnalyticOnNhd ℂ (fun w ↦ l w - a) disk :=
    fun w k ↦ (an w k).sub analyticAt_const
  obtain ⟨r,d,_,k⟩ := y.exists_root nz (n := 2) (by decide)
  have step (w) (e : w ∈ disk) : quad a (r w) = l w := by
    rw [quad,← k _ e,sub_add_cancel]
  have l0 : (r 0)^2 = z^2 := add_right_cancel ((step 0 Charts.center_mem).trans v)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp l0 with s|s
  · exact ⟨r,d,s,step⟩
  · refine ⟨fun w ↦ -r w,fun w e ↦ (d w e).neg,by simp [s],fun w e ↦ ?_⟩
    rw [show quad a (-r w) = quad a (r w) by simp [quad],step _ e]

public lemma regular_lift (b : AnalyticOnNhd ℂ g disk)
    (avoids : ∀ i < n, critical i a ∉ g '' disk) {m : ℕ} (u : m ≤ n) {z : ℂ}
    (t : (quad a)^[m] z = g 0) :
    ∃ f, AnalyticOnNhd ℂ f disk ∧ f 0 = z ∧ ∀ w ∈ disk, (quad a)^[m] (f w) = g w := by
  induction m generalizing z with
  | zero => exact ⟨g,b,t.symm,fun _ _ ↦ rfl⟩
  | succ m ih =>
    rw [iterate_succ_apply] at t
    obtain ⟨l,an,v,b⟩ := ih (by omega) t
    have nz (w) (e : w ∈ disk) : l w - a ≠ 0 := by
      intro d
      have i := b _ e
      rw [sub_eq_zero.mp d,← critical_eq] at i
      exact avoids m u ⟨w,e,i.symm⟩
    obtain ⟨r,d,s,step⟩ := root_chart an v nz
    exact ⟨r,d,s,fun w e ↦ by rw [iterate_succ_apply,step w e,b w e]⟩

namespace Free

variable (h : Free a n g)
include h

public lemma deriv_ne : deriv g 0 ≠ 0 :=
  h.inj.deriv_ne_zero isOpen_ball Charts.center_mem (h.analytic _ Charts.center_mem)

public lemma lift_at {m : ℕ} (u : m ≤ n) {z : ℂ} (t : (quad a)^[m] z = 0) :
    ∃ f, AnalyticOnNhd ℂ f disk ∧ f 0 = z ∧ ∀ w ∈ disk, (quad a)^[m] (f w) = g w := by
  rw [← h.origin] at t
  exact regular_lift h.analytic h.avoids u t

public lemma lifted (e : critical n a = 0) :
    ∃ f, AnalyticOnNhd ℂ f disk ∧ InjOn f disk ∧ f 0 = a ∧
      ∀ w ∈ disk, (quad a)^[n] (f w) = g w := by
  rw [critical_eq] at e
  obtain ⟨f,m,s,k⟩ := h.lift_at le_rfl e
  refine ⟨f,m,?_,s,k⟩
  intro x hx y hy z
  exact h.inj hx hy ((k x hx).symm.trans (by rw [z,k y hy]))

end Free

end
end MandelbrotArea.Periods.ReturnJet
