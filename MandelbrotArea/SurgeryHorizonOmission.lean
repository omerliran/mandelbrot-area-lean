module

public import MandelbrotArea.SurgeryHorizonGain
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
# Omission of zero strictly lowers the Schwarz-Pick derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


public lemma omitted (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk Renorm.disk)
    (u : ∀ z ∈ Renorm.disk, f z ≠ 0) :
    ∃ v : ℝ, 0 ≤ v ∧ v^2 = ‖f 0‖ ∧ ‖deriv f 0‖ ≤ 2*v*(1-‖f 0‖) := by
  obtain ⟨g,k,_,e⟩ := a.exists_root u (by decide : (2:ℕ) ≠ 0)
  have h (z) (b : z ∈ Renorm.disk) : ‖g z‖^2 = ‖f z‖ := by
    rw [e z b,norm_pow]
  have t : MapsTo g Renorm.disk (closedBall 0 1) := by
    intro z b
    apply mem_closedBall_zero_iff.mpr
    apply le_of_sq_le_sq _ zero_le_one
    rw [h z b,one_pow]
    exact (mem_ball_zero_iff.mp (m b)).le
  have v := (k.contDiffOn isOpen_ball.uniqueDiffOn).norm_deriv_le_div_of_mapsTo_unit_ball
    t (show ‖(0:ℂ)‖ < 1 by simp)
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
    div_one,h _ Charts.center_mem] at v
  have l : f =ᶠ[𝓝 0] fun z ↦ (g z)^2 := by
    filter_upwards [isOpen_ball.eventually_mem Charts.center_mem] with z b using e z b
  refine ⟨‖g 0‖, norm_nonneg _,h _ Charts.center_mem,?_⟩
  rw [l.deriv_eq,((k _ Charts.center_mem).differentiableAt.hasDerivAt.fun_pow 2).deriv]
  norm_num [norm_mul]
  exact mul_le_mul_of_nonneg_left v (by positivity)

public lemma less (b : 0 < τ) (q : τ/2 ≤ 1-t) (l : r^2 = t) :
    2*r ≤ (1-8*slack τ)*(1+t) := by
  have p : t < 1 := by linarith only [b,q]
  have w : τ/4 ≤ 1-r := by linarith only [q,l,sq_nonneg (1-r)]
  have y := pow_le_pow_left₀ (by positivity) w 2
  unfold slack
  linarith only [l,y,mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr p.le)]

end Horizon

end
end MandelbrotArea.Periods.Surgery
