module

public import MandelbrotArea.SurgeryCaptureCenter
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
# Late critical returns stay a definite distance from zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Capture

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


namespace Large

variable (d : Large c p n g U)
include d

public theorem location (h : 1/32 ≤ ‖mulAt c p (n+1)‖)
    (e : ‖mulAt c p (n+1)‖^i ≤ 1/16384) :
    ‖p‖/2 ≤ ‖(quad c)^[(n+1)*i] 0‖ ∧ ‖(quad c)^[(n+1)*i] 0‖ ≤ 2*‖p‖ := by
  obtain ⟨z,v,t,q⟩ := d.coordinate (show 2*‖mulAt c p (n+1)‖^i < 1 by linarith only [e])
  have l : ‖z‖ ≤ 1/2 := by linarith only [e,t]
  have y := Univalent.growth d.chart.analytic d.chart.bij.injOn (mem_ball_zero_iff.mp v)
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr (mem_ball_zero_iff.mp v)) 2)] at y
  rw [d.at_zero] at y
  have b : ‖g z-p‖ ≤ ‖p‖/2 := by
    have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-‖z‖ by linarith only [l]) 2
    linarith only [y,d.center h,mul_le_mul_of_nonneg_right k (norm_nonneg (g z-p)),
      mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 1/8192 by linarith only [e,t]) d.pos.le]
  rw [← q]
  have l := norm_sub_norm_le p (g z)
  rw [norm_sub_rev] at l
  exact ⟨by linarith only [l,b],by linarith only [b,norm_sub_norm_le (g z) p,norm_nonneg p]⟩

end Large

end Capture

end
end MandelbrotArea.Periods.Surgery
