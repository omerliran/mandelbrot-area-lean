module

public import MandelbrotArea.SurgeryFlowModel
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
# Telescoping variation along a normalized critical orbit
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


public structure Core (w z : ℂ) : Prop where
  disk : ‖z‖ < 1
  radius : ‖mobius (w^2) z‖ ≤ ‖w‖^2

public lemma origin (w : ℂ) : Core w 0 := by
  exact ⟨by simp,by rw [mobius_zero,norm_pow]⟩

public lemma Core.start (e : Core w z) : gap (w^2) 0 ≤ gap (w^2) z :=
  gap_mono (by rw [mobius_zero,norm_pow]; exact e.radius)

public lemma log_step (e : 0 < r) (h : 0 < s) (u : s*t ≤ 4*(s-r)) :
    t ≤ 4*(Real.log s - Real.log r) := by
  have l := Real.log_le_sub_one_of_pos (div_pos e h)
  rw [Real.log_div e.ne' h.ne'] at l
  have y := mul_le_mul_of_nonneg_left l h.le
  rw [mul_sub s (r/s),mul_div_cancel₀ _ h.ne'] at y
  apply le_of_mul_le_mul_left _ h
  linarith only [u,y]

namespace Model

variable (d : Model c p n U W φ ψ f w)
include d

public lemma w_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp d.inside

public lemma a_lt : ‖w^2‖ < 1 := mem_ball_zero_iff.mp (disk_square d.inside)

public lemma step (t : Core w z) : ‖mobius w (f z)‖ ≤ ‖mobius (w^2) z‖ := by
  have b := pick d.analytic d.maps d.a_lt t.disk
  rwa [d.marked] at b

public lemma inside_next (t : Core w z) : Core w ((f z)^2) := by
  have h : (f z)^2 ∈ Renorm.disk := disk_square (d.maps (mem_ball_zero_iff.mpr t.disk))
  refine ⟨mem_ball_zero_iff.mp h,?_⟩
  have e := (expand d.w_lt (mem_ball_zero_iff.mp (d.maps (mem_ball_zero_iff.mpr t.disk)))).1
  rw [gap,gap,room,room] at e
  exact (le_of_sq_le_sq (by linarith only [e]) (norm_nonneg _)).trans
    ((d.step t).trans t.radius)

public lemma variation (t : Core w z) :
    ‖w-f z‖^2 ≤ 4*(Real.log (gap (w^2) ((f z)^2)) - Real.log (gap (w^2) z)) := by
  have e := mem_ball_zero_iff.mp (d.maps (mem_ball_zero_iff.mpr t.disk))
  have k := (expand d.w_lt e).2
  exact log_step (valid d.a_lt t.disk) (valid d.a_lt (d.inside_next t).disk)
    (by linarith only [k,gap_mono (d.step t)])

end Model

end Flow

end
end MandelbrotArea.Periods.Surgery
