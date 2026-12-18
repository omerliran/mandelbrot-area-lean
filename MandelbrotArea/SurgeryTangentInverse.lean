module

public import MandelbrotArea.SurgeryEdgeContact
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# The inverse multiplier coordinate along an arbitrary interior parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tangent

open Edge Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}

@[expose] public def mark (H : ↑components) := invFunOn (Dirichlet.g H) (ball 0 1)

@[expose] public def depth (H : ↑components) (x : ℂ) := 1 - ‖mark H x‖

public lemma inside (u : x ∈ H.val) :
    ‖mark H x‖ < 1 ∧ Dirichlet.g H (mark H x) = x := by
  have v : x ∈ Dirichlet.g H '' (ball 0 1) := by rw [Dirichlet.image]; exact u
  exact ⟨mem_ball_zero_iff.mp (invFunOn_pos v).1,(invFunOn_pos v).2⟩

public lemma depth_pos (u : x ∈ H.val) : 0 < depth H x :=
  sub_pos.mpr (inside u).1

public lemma analytic (u : x ∈ H.val) : AnalyticAt ℂ (mark H) x := by
  have t := Approach.univalent H
  obtain ⟨w,v,rfl⟩ := (show x ∈ Dirichlet.g H '' (ball 0 1) by
    rw [Dirichlet.image]; exact u)
  exact inverse_analytic isOpen_ball t.inj v (t.ana _ v)

public lemma center (H : ↑components) : depth H (central H).val = 1 := by
  have e := (Approach.univalent H).inj.leftInvOn_invFunOn Charts.center_mem
  rw [show Dirichlet.g H 0 = (central H).val from (inverseBranch _).center] at e
  rw [depth,mark,e,norm_zero,sub_zero]

public lemma distortion (a : AnalyticOnNhd ℂ f Renorm.disk)
    (m : MapsTo f Renorm.disk Renorm.disk) (t : ‖z‖ < 1) :
    (1-‖z‖)*(1-‖f 0‖) ≤ (1+‖z‖)*(1-‖f z‖) := by
  have u := mem_ball_zero_iff.mp (m (mem_ball_zero_iff.mpr t))
  have v := mem_ball_zero_iff.mp (m Charts.center_mem)
  have h := Flow.pick a m t (show ‖(0:ℂ)‖ < 1 by simp)
  rw [show ‖mobius z 0‖ = ‖z‖ by simp [mobius_def]] at h
  have p := sub_nonneg.mpr ((mul_le_of_le_one_left (norm_nonneg _) u.le).trans v.le)
  have l := (Flow.radial u v).trans (mul_le_mul_of_nonneg_right h p)
  linarith only [l,mul_nonneg (norm_nonneg z)
    (mul_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr v.le))]

public lemma reverse (a : AnalyticOnNhd ℂ f Renorm.disk)
    (m : MapsTo f Renorm.disk Renorm.disk) (t : ‖z‖ < 1) :
    (1-‖z‖)*(1-‖f z‖) ≤ (1+‖z‖)*(1-‖f 0‖) := by
  have u := mem_ball_zero_iff.mp (m (mem_ball_zero_iff.mpr t))
  have v := mem_ball_zero_iff.mp (m Charts.center_mem)
  have h := Flow.pick a m (show ‖(0:ℂ)‖ < 1 by simp) t
  rw [show ‖mobius 0 z‖ = ‖z‖ by simp [mobius_def]] at h
  have p := sub_nonneg.mpr ((mul_le_of_le_one_left (norm_nonneg _) v.le).trans u.le)
  have l := (Flow.radial v u).trans (mul_le_mul_of_nonneg_right h p)
  linarith only [l,mul_nonneg (norm_nonneg z)
    (mul_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr v.le))]

end Tangent

end
end MandelbrotArea.Periods.Surgery
