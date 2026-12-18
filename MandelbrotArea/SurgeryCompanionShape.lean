module

public import MandelbrotArea.SurgeryParabolaCoverage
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
# An old nearest center has a nearby distinct center of no larger period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Companion

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α : ℝ}

public lemma window (p : 0 < R)
    (u : ∀ G : ↑components, period G ≤ period H →
      dist (central G).val (central H).val < 8*R → G = H) : Punctures.Shape.Window H R := by
  have a := period_pos H
  refine ⟨mem_ball_self (by positivity),?_,(central_hit H).hit,?_⟩
  · intro z h i l e
    obtain ⟨G,rfl,q⟩ := LocalSize.hit e
    have b := Nat.le_of_dvd (Nat.succ_pos _) q
    have y := u G (by omega) (mem_ball.mp h)
    rw [y] at b
    omega
  intro z h e
  obtain ⟨G,rfl,q⟩ := LocalSize.hit e
  have b := Nat.le_of_dvd (Nat.succ_pos _) q
  rw [u G (by omega) (mem_ball.mp h)]

public theorem shape :
    ∃ A : ℝ, 0 < A ∧ ∀ H : ↑components,
      2*π ≤ jac H^2 * volume.real H.val →
      ∃ G : ↑components, G ≠ H ∧ period G ≤ period H ∧
        dist (central G).val (central H).val * jac H < A := by
  obtain ⟨B,p,y⟩ := Punctures.Shape.area (by positivity : 0 < π/2)
  refine ⟨8*B,by positivity,fun H h ↦ ?_⟩
  by_contra! k
  have j := jac_pos H
  have w : Punctures.Shape.Window H (B / jac H) := by
    apply window (by positivity)
    intro G l g
    by_contra e
    rw [← mul_div_assoc,lt_div_iff₀ j] at g
    exact g.not_ge (k G e l)
  have t := (abs_lt.mp (y w (div_mul_cancel₀ _ j.ne').ge)).2
  linarith only [t,h]

public lemma elongated (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^22 ≤ times n H) : 2*π ≤ jac H^2 * volume.real H.val := by
  have r := Edge.pos H
  have j := jac_pos H
  have e := mul_le_mul k (Edge.scales H).1 (by norm_num) (times_nonneg _ _)
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) e 2) Real.pi_pos.le
  linarith only [b,Real.pi_pos,mul_le_mul_of_nonneg_left (Parabola.nearest_area s h)
    (sq_nonneg (jac H))]

end Companion

end
end MandelbrotArea.Periods.Surgery
