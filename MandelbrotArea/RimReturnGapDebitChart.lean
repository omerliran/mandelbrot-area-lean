module

public import MandelbrotArea.RimReturnGapDebitBarrier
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
# Uniform bound on the radius of every univalent terminal chart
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
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem chart (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j i : ℕ} {R : ℝ} {g : ℂ → ℂ}, c ∉ attracting →
      Shielded c n B → j < n-i → ‖critical j c‖ ≤ C*‖critical n c‖ →
      Strip c n i R g → ‖deriv (Chronology.terminal c n i g) 0‖ ≤ T*‖critical n c‖ := by
  obtain ⟨A,d,U⟩ := one b a
  have W : 1 ≤ (3*A)^2 := one_le_pow₀ (by linarith only [d])
  obtain ⟨L,K,u,k,Y⟩ := Crowd.one_step 2
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a : 1 ≤ C^2) b)
    (one_le_mul_of_one_le_of_one_le W (one_le_mul_of_one_le_of_one_le b scale_one))
  obtain ⟨D,v,H⟩ := rapid b a u
  let T := max D (16*(2*(K*C)+1))
  have E : D ≤ T := le_max_left _ _
  refine ⟨T,v.trans E,?_⟩
  intro c n j i R g s h l z t
  have r := norm_nonneg (critical n c)
  by_cases w : Crowd.Many c j 2 L
  · exact (H s h l z w t).trans (mul_le_mul_of_nonneg_right E r)
  obtain ⟨m,p,q,o⟩ := U s h (by omega : j < n) z
  obtain ⟨F,f,G⟩ := move t (by omega : i ≤ m) p.le
  have B₀ := older_disk s b h (by omega : j ≤ n) z W k
    (Y s (older_shield h (by omega : j ≤ n) z) w)
  rw [← G]
  exact (barrier s f p q o (one_le_mul_of_one_le_of_one_le k a) B₀).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) r)

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
