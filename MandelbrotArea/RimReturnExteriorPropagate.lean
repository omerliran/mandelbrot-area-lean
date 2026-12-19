module

public import MandelbrotArea.RimReturnExteriorLower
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
# An eightfold range of radii controls the supremum on the half disk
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

public lemma comparison (w : 8 ≤ R) (m : 0 ≤ M) (y : 0 ≤ X₀) (j : 1 ≤ C)
    (p : A + X₀ ≤ C*(B + X₀)) (q : B ≤ (6+M)*(4*R^2))
    (s : R^2*D ≤ 1024*A + 6*R^2) : D ≤ (32768+1024*X₀)*C*(1+M) := by
  have r : 1 ≤ R^2 := one_le_pow₀ (by linarith only [w])
  have u := zero_le_one.trans j
  have a := mul_le_mul_of_nonneg_left q u
  have b := mul_le_mul_of_nonneg_left r (mul_nonneg y u)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le r)
  linarith only [s,p,a,b,y,mul_le_mul_of_nonneg_right j (sq_nonneg R),
    show 0 ≤ M*C*R^2 by positivity,show 0 ≤ M*X₀*C*R^2 by positivity,
    show 0 ≤ C*R^2 by positivity]

public theorem propagate (k : 1 ≤ K) (p : 0 ≤ X₀) :
    ∃ C W : ℝ, 1 ≤ C ∧ 8 ≤ W ∧ ∀ R : ℝ, W ≤ R → ∃ L : ℝ, 6000 ≤ L ∧
      ∀ {c : ℂ} {n : ℕ} {F ℋ : ℂ → ℂ} {T M : ℝ} {a v : ℂ},
      ‖c‖ ≤ 2 → 0 < n → Scale c n ‖critical n c‖ K → Contacts.Deep c n L →
      Test.Budget c 0 F X₀ → 2*R ≤ T → Test.View (critical n c) 0 F ℋ a v T →
      ‖a‖ ≤ 2 → ‖v‖ ≤ 2 → 0 ≤ M → (∀ z ∈ ball (0:ℂ) (R/8), ‖ℋ z‖ ≤ M) →
      ∀ z ∈ ball (0:ℂ) (R/2), ‖ℋ z‖ ≤ C*(1+M) := by
  obtain ⟨N,h⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/8) interval.2
  obtain ⟨W,w,y⟩ := chain k N
  have j : 1 ≤ (4:ℝ)^N := one_le_pow₀ (by norm_num)
  refine ⟨(32768+1024*X₀)*4^N,W,
    one_le_mul_of_one_le_of_one_le (by linarith only [p]) j,w,?_⟩
  intro R l
  have t := w.trans l
  obtain ⟨L,x,g⟩ := y R l
  refine ⟨L,x,?_⟩
  intro c n F ℋ T M a v e i s d b u a₁ a₂ a₃ m o z v₀
  have r : 0 < R := by linarith only [t]
  have r₀ : R < T := by linarith only [r,u]
  have r₁ : (1-slack)^N*R ≤ R/8 := by
    linarith only [mul_le_mul_of_nonneg_right h.le r.le]
  exact comparison t m p j (g e i s d b u a₁ p)
    (upper a₁ r₀ a₂ a₃ m (by linarith only [r,r₁]) r.le
      (fun z v ↦ o z (ball_subset_ball r₁ v))) (lower t a₁ r₀ a₂ a₃ v₀)

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
