module

public import MandelbrotArea.RimReturnGapTimeAvoid
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# Uniform separation at every short landing on a precritical orbit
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem clear (b : 1 ≤ B) (p : 0 < m) (t : 1 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c y : ℂ} {n i k : ℕ}, c ∉ attracting →
      Shielded c n B → ¬Early c n m (16*(T+1)) → k+i ≤ n →
      (quad c)^[k] y = 0 → ‖y‖ ≤ T*‖critical n c‖ →
      δ*‖critical n c‖ ≤ dist (critical i c) y := by
  obtain ⟨A,a,H⟩ := avoid b
  let M := 8192*(m:ℝ)^3*(T+1)
  have J : 0 < M := by unfold M; positivity
  let δ := min 1 (A/M)
  have Q : 0 < δ := by unfold δ; positivity
  have G : M*δ ≤ A := by
    rw [← le_div_iff₀' J]
    exact min_le_right _ _
  refine ⟨δ,Q,?_⟩
  intro c y n i k s h u l e y₀
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  by_contra! w
  have F := w.trans_le (mul_le_of_le_one_left r.le (show δ ≤ 1 from min_le_left _ _))
  have W : ‖critical i c‖ ≤ (T+1)*‖critical n c‖ := by
    rw [dist_eq_norm] at F
    linarith only [F,y₀,norm_le_norm_sub_add (critical i c) y]
  have X := fixed_floor s p u (by omega) W
  rw [Rescaling.critical_step] at X
  have Y : 1 ≤ M*(‖critical n c‖*‖dyn c i‖) := by
    unfold M
    linarith only [X,mul_le_mul_of_nonneg_right W
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 3) (norm_nonneg (dyn c i)))]
  have D : A*(‖critical n c‖*‖dyn c i‖) < δ := by
    apply lt_of_mul_lt_mul_right _ r.le
    linarith only [H s h l e,w]
  linarith only [mul_lt_mul_of_pos_left D J,mul_le_mul_of_nonneg_left Y a.le,G]

public theorem full (b : 1 ≤ B) (p : 0 < m) (t : 1 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c y x : ℂ} {n i k : ℕ}, c ∉ attracting →
      Shielded c n B → ¬Early c n m (16*(T+1)) → k+i ≤ n+1 →
      (quad c)^[k] y = 0 → ‖y‖ ≤ T*‖critical n c‖ →
      (quad c)^[i] x = y → Backward.Inverse c y x i (δ*‖critical n c‖) := by
  obtain ⟨δ,d,H⟩ := clear b p t
  refine ⟨δ,d,?_⟩
  intro c y x n i k s h u l e v E
  apply unramified (mul_pos d (norm_pos_iff.mpr (LocalSize.no_zero s n))) E
  exact fun j w ↦ H s h u (by omega) e v

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
