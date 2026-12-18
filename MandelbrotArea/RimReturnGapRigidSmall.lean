module

public import MandelbrotArea.RimReturnGapRigidSample
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# The number of samples is chosen before their separation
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem many_small (w : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, ∀ d : ℝ, 0 < d → ∃ θ : ℝ, 0 < θ ∧
      ∀ {ι : Type} [DecidableEq ι] {S : Finset ι} {X : ι → ℂ}
        {x z : ℂ} {R h : ℝ} {f : ℂ → ℂ},
        0 < R → 0 < h → N < S.card → S.card ≤ M →
        AnalyticOnNhd ℂ f univ → (∀ z ∈ closedBall x R, ‖f z‖ ≤ 4*h) →
        (∀ i ∈ S, dist (X i) x ≤ R/32) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → d*R ≤ dist (X i) (X j)) →
        (∀ i ∈ S, ‖f (X i)‖ ≤ θ*h) → dist z x ≤ R/32 → ‖f z‖ ≤ ε*h := by
  obtain ⟨N,t⟩ := pow_unbounded_of_one_lt (8/ε) (by norm_num : (1:ℝ)<4)
  have C : (1/4:ℝ)^N*4 ≤ ε/2 := by
    rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ w] at t
    linarith only [t]
  refine ⟨N,?_⟩
  intro M d v
  let θ := (ε/2)/(1+2/d)^M
  have a : 0 < θ := by unfold θ; positivity
  refine ⟨θ,a,?_⟩
  intro ι e S X x z R h f p q i j H U V Y Z l
  apply (sample p v (by positivity) (by positivity) H U V Y Z l).trans
  have G := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) i.le
  have J := pow_le_pow_right₀ (show (1:ℝ) ≤ 1+2/d from le_add_of_nonneg_right
    (by positivity)) j
  have E : (1+2/d)^M*θ = ε/2 := mul_div_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right G q.le,
    mul_le_mul_of_nonneg_right C q.le,
    mul_le_mul_of_nonneg_right J (mul_pos a q).le,congrArg (·*h) E]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
