module

public import MandelbrotArea.RimReturnGapTubeHarnack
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
# An absolute endpoint estimate for the propagated relative derivative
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem cap (m : ℕ) (u : 0 < T) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {h r d : ℝ}, 0 < h → 0 < r →
      r^2 * Real.exp h ≤ A →
      let Q := (T*3^(2*m+2)+1)*h
      d < Q ∧ Real.log Q - Real.log r ≤ 3^(2*m+1)*(Real.log Q - Real.log d) →
      d ≤ C := by
  let K := (3:ℝ)^(2*m+1)
  let B := T*3^(2*m+2)+1
  let M := 2*Real.log A+4*(K-1)*Real.log (B*(4*K))-4*K*Real.log 1
  have q : 1 < K := one_lt_pow₀ (by norm_num) (by omega)
  have b : 0 < B := by unfold B; positivity
  refine ⟨max 1 (B*M),le_max_left _ _,?_⟩
  intro h r d t p y Q e
  rcases le_or_gt d 1 with f|f
  · exact f.trans (le_max_left _ _)
  have w : h+2*Real.log r ≤ Real.log A := by
    have H := Real.log_le_log (by positivity) y
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_pow] at H
    norm_num at H
    linarith only [H]
  have Z := PhaseFlat.ceiling q b t w (e.2.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.log_le_log one_pos f.le) _) (zero_le_one.trans q.le)))
  exact e.1.le.trans ((mul_le_mul_of_nonneg_left Z b.le).trans (le_max_right _ _))

public theorem bounded (q : 0 < ε) (u : 0 < T) (A : ℝ) (v : Capacity K ε m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d B : ℝ} {c x : ℂ} {S : Set ℂ} {F G : ℂ → ℂ},
      0 < d → 0 < B → (∀ z ∈ S, dist z c ≤ K*d) → c ∈ S →
      Growth.Crossing S (ε*d) c x →
      (∀ z ∈ S, AnalyticOnNhd ℂ F (ball z (4*(ε*d)))) →
      (∀ z ∈ S, AnalyticOnNhd ℂ G (ball z (2*(ε*d)))) →
      (∀ z ∈ S, ∀ y ∈ ball z (4*(ε*d)), 1 < B*‖F y‖) →
      (∀ z ∈ S, ∀ y ∈ ball z (2*(ε*d)), G y ≠ 0) →
      (∀ z ∈ S, ∀ y ∈ ball z (2*(ε*d)), ‖G y‖ ≤ T*Real.log (B*‖F y‖)) →
      ‖G c‖^2 * (B*‖F c‖) ≤ A → ‖G x‖ ≤ C := by
  obtain ⟨C,b,H⟩ := cap m u A
  refine ⟨C,b,?_⟩
  intro d B c x S F G p l t o y f g w a j k
  have O := w _ o _ (mem_ball_self (by positivity))
  apply H (Real.log_pos O) (norm_pos_iff.mpr (a _ o _ (mem_ball_self (by positivity))))
    _ (chain p q u l v t o y f g w a j)
  rwa [Real.exp_log (one_pos.trans O)]

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
