module

public import MandelbrotArea.RimReturnExteriorJet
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
# Relative polynomial error on any prescribed inner disk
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

@[expose] public def expense (D : ℝ) (N : ℕ) := D*2*(N+1:ℝ)*4^(N+1)

public lemma order (d : 0 < D) : ∃ N : ℕ, D*(1/2:ℝ)^(N+1) ≤ 1/2 := by
  obtain ⟨N,h⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/D)
    (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨N,?_⟩
  rw [pow_succ]
  linarith only [(lt_div_iff₀ d).mp h]

public lemma relative (r : 1 ≤ R) (d : 0 ≤ D) (j : D*(1/2:ℝ)^(N+1) ≤ 1/2)
    (p : 0 < P) (a : expense D N*P ≤ R) (t : ‖x‖ ≤ R/8)
    (s : ∀ z ∈ ball (0:ℂ) (R/2),
      ‖ℋ z-poly b₁ z‖ ≤ D*‖ℋ x‖*(2/(R/2))^(N+1)*‖z‖^(N+1)) :
    D*‖ℋ x‖*(2/(R/2))^(N+1) ≤ ‖b₁‖/P := by
  have i := zero_lt_one.trans_le r
  have h := visible r d j t s
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h d)
    (show 0 ≤ (2/(R/2))^(N+1) by positivity))
  rw [show D*(2*(N+1:ℝ)*(‖b₁‖*R^N))*(2/(R/2))^(N+1) =
    expense D N*‖b₁‖/R by
      unfold expense
      rw [show 2/(R/2) = 4/R by ring,div_pow,pow_succ R]
      field_simp]
  rw [div_le_div_iff₀ i p]
  linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg b₁)]

public lemma dominant (k : 1 ≤ K) (c₀ : 1 ≤ C) (r : 1 ≤ R) (p : 0 < P)
    (a : expense (C*(2*K+1)) N*P ≤ R) (y : P ≤ R/2)
    (j : C*(2*K+1)*(1/2:ℝ)^(N+1) ≤ 1/2)
    (h : AnalyticOnNhd ℂ ℋ (ball 0 (R/2))) (m : 1 ≤ 2*K*‖ℋ 0‖)
    (w : ∀ {M : ℝ}, 0 ≤ M → (∀ z ∈ ball (0:ℂ) (R/8), ‖ℋ z‖ ≤ M) →
      ∀ z ∈ ball (0:ℂ) (R/2), ‖ℋ z‖ ≤ C*(1+M)) :
    ∃ b₁ : Fin (N+1) → ℂ, 1 ≤ 2*K*‖b₁‖ ∧
      ∀ z ∈ ball (0:ℂ) P, ‖ℋ z-poly b₁ z‖ ≤ ‖b₁‖/P*‖z‖^(N+1) := by
  have o := zero_lt_one.trans_le k
  have u := zero_lt_one.trans_le c₀
  have i := zero_lt_one.trans_le r
  have z := mem_closedBall_self (by positivity : 0 ≤ R/8) (x:=(0:ℂ))
  have h₀ := h.continuousOn.norm.mono (closedBall_subset_ball
    (by linarith only [i] : R/8 < R/2))
  obtain ⟨x,t,g⟩ := (isCompact_closedBall (0:ℂ) (R/8)).exists_isMaxOn ⟨_,z⟩ h₀
  have v : 1 ≤ 2*K*‖ℋ x‖ := m.trans (mul_le_mul_of_nonneg_left (g z) (by positivity))
  have q := w (norm_nonneg (ℋ x)) (fun _ e ↦ g (ball_subset_closedBall e))
  have d : C*(1+‖ℋ x‖) ≤ C*(2*K+1)*‖ℋ x‖ := by
    linarith only [mul_le_mul_of_nonneg_left v u.le]
  obtain ⟨b₁,s⟩ := Test.Flight.Jet.build (by positivity) h (fun _ e ↦ (q _ e).trans d) N
  refine ⟨b₁,m.trans (mul_le_mul_of_nonneg_left
    (Fits.norm_lower (by positivity) s) (by positivity)),?_⟩
  exact fun z e ↦ (s z (ball_subset_ball y e)).trans (mul_le_mul_of_nonneg_right
    (relative r (by positivity) j p a (mem_closedBall_zero_iff.mp t) s) (by positivity))

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
