module

public import MandelbrotArea.RimReturnGapSubperiodBound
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
# A small return with derivative bounded below forces a return before the complementary time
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
namespace Subperiod
open Rescaling Rescaling.Span Rescaling.VisitsAtScale PhaseTube
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem reflection (s : c ∉ attracting) (l : i < n) (p : 0 < ε) (v : 0 < A)
    (b : 1 ≤ T) (f : ‖critical i c‖ ≤ T*‖critical n c‖)
    (o : ε ≤ ‖dyn c (i+1)‖) (k : ‖dyn c (n+1)‖ ≤ A) :
    ∃ j : ℕ, i+1+(j+1) ≤ n+1 ∧
      ‖critical j c‖ ≤ (2*A*T^2/ε+2)*‖critical n c‖ := by
  let r := ‖critical n c‖
  have h : 0 < r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have t := one_pos.trans_le b
  let d := n-(i+1)
  have X : d+(i+1)=n := Nat.sub_add_cancel l
  let F := ‖deriv ((quad c)^[d]) (critical (i+1) c)‖
  have g : 0 ≤ F := norm_nonneg _
  have E : ‖dyn c n‖ = F * ‖dyn c (i+1)‖ := by
    unfold F;rw [← norm_mul,← dyn_add,X]
  have U : 2*r*F*ε ≤ A := by
    rw [Rescaling.critical_step,E] at k
    apply le_trans (mul_le_mul_of_nonneg_left o (show 0 ≤ 2*r*F by positivity))
    rw [mul_assoc];exact k
  let R := (2*A*T^2/ε+1)*r
  have M : 4*dist (critical (i+1) c) c*F < R := by
    rw [square_distance]
    have W := pow_le_pow_left₀ (norm_nonneg _) f 2
    rw [mul_pow] at W
    have J : 4*‖critical i c‖^2*F ≤ (2*A*T^2/ε)*r := by
      rw [div_mul_eq_mul_div,le_div_iff₀ p]
      linarith only [mul_le_mul_of_nonneg_right W (mul_nonneg g p.le),
        mul_le_mul_of_nonneg_right U (show 0 ≤ T^2*r by positivity)]
    unfold R;linarith only [J,h]
  obtain ⟨j,e,J⟩ := terminal_near (show 0 < R by unfold R; positivity)
    (show (quad c)^[d] (critical (i+1) c) = critical n c by
      rw [critical_eq,← iterate_add_apply,X,← critical_eq]) M
  refine ⟨j,by omega,?_⟩
  have m := dist_triangle (critical j c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at m
  unfold R r at J
  linarith only [m,J]

end Subperiod
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
