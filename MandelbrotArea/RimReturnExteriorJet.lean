module

public import MandelbrotArea.RimReturnExteriorPropagate
public import MandelbrotArea.QuadTaylorExclude
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# A fixed Taylor order sees the maximum on the eighth disk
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

open Test.Flight.Jet
variable {N : ℕ} {b₁ : Fin (N+1) → ℂ} {P : ℝ}

public lemma polynomial (r : 1 ≤ R) (a : ‖z‖ ≤ R) (b₁ : Fin (N+1) → ℂ) :
    ‖poly b₁ z‖ ≤ (N+1:ℝ)*(‖b₁‖*R^N) := by
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun i : Fin (N+1) ↦ ‖b₁ i*z^(i:ℕ)‖) (‖b₁‖*R^N) (fun i _ ↦ by
      rw [norm_mul,norm_pow]
      exact mul_le_mul (norm_le_pi_norm _ _)
        ((pow_le_pow_left₀ (norm_nonneg _) a _).trans
          (pow_le_pow_right₀ r (Nat.le_of_lt_succ i.isLt))) (by positivity) (norm_nonneg _))
  apply (norm_sum_le _ _).trans
  simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using h

public lemma tail (r : 0 < R) (d : 0 ≤ D) (j : D*(1/2:ℝ)^(N+1) ≤ 1/2)
    (m : 0 ≤ M) (t : ‖x‖ ≤ R/8) :
    D*M*(2/(R/2))^(N+1)*‖x‖^(N+1) ≤ M/2 := by
  have b : 2/(R/2)*‖x‖ ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [t]
  rw [mul_assoc (D*M),← mul_pow]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) b _) (mul_nonneg d m)).trans
    (by linarith only [mul_le_mul_of_nonneg_right j m])

public lemma visible (r : 1 ≤ R) (d : 0 ≤ D) (j : D*(1/2:ℝ)^(N+1) ≤ 1/2)
    (t : ‖x‖ ≤ R/8)
    (s : ∀ z ∈ ball (0:ℂ) (R/2),
      ‖ℋ z-poly b₁ z‖ ≤ D*‖ℋ x‖*(2/(R/2))^(N+1)*‖z‖^(N+1)) :
    ‖ℋ x‖ ≤ 2*(N+1:ℝ)*(‖b₁‖*R^N) := by
  have m := (s _ (mem_ball_zero_iff.mpr (by linarith only [r,t] : ‖x‖ < R/2))).trans
    (tail (zero_lt_one.trans_le r) d j (norm_nonneg _) t)
  linarith only [m,norm_sub_norm_le (ℋ x) (poly b₁ x),
    polynomial r (by linarith only [r,t] : ‖x‖ ≤ R) b₁]

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
