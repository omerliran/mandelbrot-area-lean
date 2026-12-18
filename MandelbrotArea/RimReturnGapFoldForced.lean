module

public import MandelbrotArea.RimReturnGapFoldBound
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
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
# A fixed improvement restricts the size of every phase pullback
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
namespace FoldScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem obstruction (s : c ∉ attracting) (q : 0 < r) (t : 0 < T) (a : 0 < C)
    (dom : Domain c n 0 (r+T*r) g)
    (d : 4*(C^2+1)*(r^2 * weight c 0 g) ≤ 1)
    (l : j ≤ n) (u : (quad c)^[j+1] z = 0) (v : ‖z‖ ≤ C*r) :
    ‖mulAt c z (j+1)‖ ≤ 2*C*(101376*π*(1+T)) := by
  have E : dist (quad c z) c ≤ C^2*r^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) v _
  have P (y) (m : y ∈ ball (quad c z) (r^2)) : ‖(quad c)^[n] y‖ ≤ r+T*r := by
    apply (dom.bound d y _).le
    apply mem_ball.mpr
    linarith only [mem_ball.mp m,E,dist_triangle y (quad c z) c]
  rw [iterate_succ_apply] at u
  have H := PhaseHull.all_earlier s (by positivity) (by positivity) P l u
  have L : r * ‖mulAt c (quad c z) j‖ ≤ 101376*π*(1+T) := by
    apply le_of_mul_le_mul_right _ q
    linarith only [H]
  rw [Backward.step,norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_left L a.le,
    mul_le_mul_of_nonneg_right v (norm_nonneg (mulAt c (quad c z) j))]

public theorem forced (p : 0 < δ) (b : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ {T : ℝ}, 0 < T →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∀ {g : ℂ → ℂ}, Domain c n 0 (‖critical n c‖+T*‖critical n c‖) g →
            1 < K*(‖critical n c‖^2*weight c 0 g) := by
  obtain ⟨C,l,H⟩ := free_drop p b
  have a := one_pos.trans_le l
  refine ⟨4*(C^2+1),by linarith only [sq_nonneg C],?_⟩
  intro c s f T t
  filter_upwards [H s f (2*C*(101376*π*(1+T))) (by positivity)] with n W
  intro m h g r G dom
  obtain ⟨z,j,e,x,y,_,J⟩ := W h g r
  exact lt_of_not_ge fun d ↦ J.not_ge
    (obstruction s (norm_pos_iff.mpr (LocalSize.no_zero s n)) t a dom d (e.trans g) x y)

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
