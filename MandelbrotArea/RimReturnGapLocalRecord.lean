module

public import MandelbrotArea.RimReturnGapLocalInject
public import MandelbrotArea.RescaleNearbyGuided
import Ray.Analytic.Log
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
# Derivative comparisons only at the scale of nearest precritical roots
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

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

/-- Test the derivative ratio only at orbit points close to the current
one. The test radius uses the derivative at the current point in time
and the distance from the critical value to the nearest earlier root. -/
@[expose] public def Pinned (c : ℂ) (n : ℕ) (A C : ℝ) :=
  ∀ d : ℝ, 0 < d → (∀ i < n, ∀ y, (quad c)^[i] y = 0 → d ≤ dist y c) →
    ∀ i ≤ n, dist (critical i c) (critical n c) ≤ C*d*‖dyn c n‖ →
      ‖dyn c n‖ ≤ A * ‖dyn c i‖

public lemma Pinned.shrink (h : Pinned c n A C) (v : B ≤ C) : Pinned c n A B := by
  intro d o y i j t
  exact h d o y i j (t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right v o.le) (norm_nonneg _)))

public lemma Pinned.chart (h : Pinned c n A C) (p : 68 ≤ C)
    (Y : Expansion.Pullback c (critical n c) n R f) (z : f 0 = c)
    (q : i ≤ n) (u : dist (critical i c) (critical n c) ≤ 17*R) :
    ‖dyn c n‖ ≤ A * ‖dyn c i‖ := by
  have b := chart_size Y z
  have k : 0 < ‖deriv f 0‖ :=
    pos_of_mul_pos_right (Y.pos.trans_eq b.symm) (norm_nonneg _)
  apply h (‖deriv f 0‖/4) (by positivity)
    (fun _ v _ y ↦ by linarith only [root_distance Y z v y]) _ q
  linarith only [u,b,mul_le_mul_of_nonneg_right p
    (mul_nonneg k.le (norm_nonneg (dyn c n)))]

public lemma Pinned.width (h : Pinned c n A C) (p : 68 ≤ C) (a : 1 ≤ A)
    (Y : Expansion.Pullback c (critical n c) n R f) (z : f 0 = c)
    (l : i+(j+1) ≤ n) (q : dist (critical i c) (critical n c) = R)
    (t : ‖dyn c i‖ ≤ 8 * ‖dyn c n‖) :
    ‖deriv f 0‖ ≤ 8192*A*‖critical j c‖^2 := by
  by_cases b : 8*dist (critical (j+1) c) c < ‖deriv f 0‖
  · have r := half_width Y z (i:=i) (by omega) b
    have X := h.chart p Y z l (by
      linarith only [dist_triangle (critical (i+(j+1)) c) (critical i c) (critical n c),
        q,r,chart_size Y z,mul_le_mul_of_nonneg_right t (norm_nonneg (deriv f 0))])
    have e := Gap.copy Y z (i:=i) (by omega) b
    have T := pos_of_mul_pos_left (Y.pos.trans_eq (chart_size Y z).symm) (norm_nonneg _)
    have d := zero_le_one.trans a
    have J : 1 ≤ 2048*A*‖dyn c (j+1)‖ := by
      apply le_of_mul_le_mul_right _ T
      linarith only [X,mul_le_mul_of_nonneg_left e d,
        mul_le_mul_of_nonneg_right t (mul_nonneg d (norm_nonneg (dyn c (j+1))))]
    have K := prefix_width Y z (i:=j) (by omega)
    linarith only [mul_le_mul_of_nonneg_right J (norm_nonneg (deriv f 0)),
      mul_le_mul_of_nonneg_left K d]
  rw [square_distance] at b
  linarith only [le_of_not_gt b,mul_le_mul_of_nonneg_right a (sq_nonneg ‖critical j c‖),
    sq_nonneg ‖critical j c‖]

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
