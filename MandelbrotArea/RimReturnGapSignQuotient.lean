module

public import MandelbrotArea.RimReturnGapSignSpeed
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
# An analytic ratio of the remaining derivative and critical scale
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

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma radius (e : (quad a)^[j+1] z = 0) (b : 0 < B)
    (u : ∀ m ≤ j, critical m a ≠ 0)
    (t : ∀ m ≤ j, r ≤ B*‖critical m a‖^2) :
    r ≤ 16*B*(‖mulAt a z (j+1)‖*‖z‖)^2 := by
  obtain ⟨i,l,G⟩ := (Finset.range (j+1)).exists_min_image (fun i ↦ ‖critical i a‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have w := Nat.le_of_lt_succ (Finset.mem_range.mp l)
  have o := norm_pos_iff.mpr (u i w)
  obtain ⟨f,V,H⟩ := land o e (fun _ l ↦ by
    rw [dist_zero_right]; exact G _ (Finset.mem_range.mpr l))
  have P := (show Sheet f from ⟨V.ana,V.inj⟩).quarter (Backward.omit_origin V (Nat.succ_pos _))
  have F := V.slope origin
  rw [H] at F P
  rw [dist_zero_right] at P
  have m : ‖critical i a‖ ≤ 4*(‖mulAt a z (j+1)‖ * ‖z‖) := by
    linarith only [F,mul_le_mul_of_nonneg_left P (norm_nonneg (mulAt a z (j+1)))]
  linarith only [t _ w,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ o.le m 2) b.le]

@[expose] public def quotient (Y W : ℂ → ℂ) (j : ℕ) (t : ℂ) :=
  (mulAt t (W t) j * W t)^2 / (Y t - t)

public lemma quotient_norm (Y W : ℂ → ℂ) (j : ℕ) (a : ℂ) :
    ‖quotient Y W j a‖ = (‖mulAt a (W a) j‖ * ‖W a‖)^2 / dist (Y a) a := by
  rw [quotient,norm_div,norm_pow,norm_mul,dist_eq_norm]

public lemma quotient_ana (d : Apart c R i Y) (g : Pull c R k Y) (w : Pull c R j W) :
    AnalyticOnNhd ℂ (quotient Y W j) (ball c R) :=
  (((regular_slope w).mul w.ana).fun_pow 2).div (g.ana.fun_sub analyticOnNhd_id)
    (fun _ u ↦ sub_ne_zero.mpr (diagonal_free d u))

public theorem quotient_floor (h : Guided c n (k+1) L η) (m : Mark c (Y c) (k+1) L A)
    (b : 1 ≤ A) (d : Apart c R i Y) (v : clear c R (k+1)) (g : Pull c R (k+1) Y)
    (s : c ∉ attracting) (q : 0 < D) (u : r+D ≤ R) (t : 1 ≤ B) (e : r ≤ B*D)
    (p : a ∈ ball c r) (l : j ≤ k) (w : Pull c R (j+1) W) :
    1 ≤ 16*(Punctures.cost (2*B) (4*A) * thickness B) * ‖quotient Y W (j+1) a‖ := by
  have a₀ : a ∈ ball c R := ball_subset_ball (by linarith only [q,u]) p
  have T := mul_pos (one_pos.trans_le (cost_one (by linarith only [b] : 1 ≤ 4*A) (2*B)))
    (thickness_pos t)
  rw [quotient_norm,← mul_div_assoc,le_div_iff₀ (dist_pos.mpr (diagonal_free d a₀)),one_mul]
  exact radius (w.ends _ a₀) T (fun _ g ↦ v _ a₀ _ (by omega))
    (fun _ r ↦ floor h m b d v g s q u t e p (r.trans l))

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
