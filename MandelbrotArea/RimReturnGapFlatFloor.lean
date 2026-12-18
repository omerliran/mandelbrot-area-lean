module

public import MandelbrotArea.RimReturnGapFlatSlope
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The occupied phase scale stays above a uniform floor
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Vacant (c : ℂ) (k : ℕ) (R A d : ℝ) (Y : ℂ → ℂ) : Prop where
  pos : 0 < d
  cost : 0 < A
  ana : AnalyticOnNhd ℂ Y (ball c R)
  ne : ∀ t ∈ ball c R, Y t ≠ t
  away : ∀ t ∈ ball c R, ∀ j < k, ∀ z, (quad t)^[j] z = 0 → 8*d*dist (Y t) t ≤ dist z t
  before : ∀ t ∈ ball c R, ∀ j < k, dist (Y t) t ≤ A*‖critical j t‖^2

public theorem Vacant.floor (h : Vacant c k R A d Y) (l : i < k)
    (u : a ∈ ball c R) (m : dist x a < 4*d*dist (Y a) a) :
    dist (Y a) a < 2048*A*‖(quad a)^[i] x‖^2 := by
  let r := Real.sqrt (dist (Y a) a/A)/32
  have t := dist_pos.mpr (h.ne _ u)
  have p := h.cost
  have b : 0 < r := by unfold r;positivity
  have q : A*(32*r)^2 = dist (Y a) a := by
    unfold r
    rw [mul_div_cancel₀ _ (by norm_num : (32:ℝ) ≠ 0),Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ p.ne']
  have v (j) (s : j ≤ i) : 32*r ≤ ‖critical j a‖ :=
    le_of_sq_le_sq (le_of_mul_le_mul_left (q.le.trans (h.before _ u _ (s.trans_lt l))) p)
      (norm_nonneg _)
  have o := terminal_floor b v (R:=8*d*dist (Y a) a)
    (fun _ w e ↦ (mem_ball.mp w).not_ge (h.away _ u _ l _ e))
    (x:=x) (mem_ball.mpr (by linarith only [m]))
  linarith only [t,q,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le o 2) p.le]

public lemma Vacant.omits (h : Vacant c k R A d Y) (l : i < k)
    (u : a ∈ ball c R) (m : dist x a < 4*d*dist (Y a) a) :
    (quad a)^[i] x ≠ 0 := by
  intro r
  have w := h.floor l u m
  rw [r,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at w
  exact dist_nonneg.not_gt w

public lemma Vacant.slope (h : Vacant c k R A d Y) (l : i < k)
    (u : a ∈ ball c R) (m : dist x a < 4*d*dist (Y a) a) :
    mulAt a x i ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih =>
    rw [mulAt_step]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (h.omits (by omega) u m)) (ih (by omega))

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
