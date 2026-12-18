module

public import MandelbrotArea.RimReturnGapFoldCharge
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
# A one-step test for the entire chain of pullbacks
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

public lemma Domain.encounter (dom : Domain c n (i+1) R g) (h : c ∈ g '' Renorm.disk) :
    Folds.Encounter c c n R (n-(i+1)) := by
  have l := dom.before
  refine ⟨by omega,g '' Renorm.disk,(convex_ball _ _).isPreconnected.image _
    dom.ana.continuousOn,h,⟨0,Charts.center_mem,?_⟩,?_⟩
  · rw [dom.base,show n-(n-(i+1)) = i+1 by omega,critical_eq]
  rintro _ ⟨z,m,rfl⟩
  exact mem_ball_zero_iff.mpr (dom.maps _ m)

public theorem descend (s : c ∉ attracting) (dom : Domain c n i R g)
    (p : 0 < ρ) (P : ℕ → ℝ → Prop)
    (a : P i (ρ*weight c i g))
    (b : ∀ j < i, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → P (j+1) x →
      (y = x ∨ (Folds.Encounter c c n R (n-(j+1)) ∧
        y^2 ≤ x*(x+ρ*rate c j))) → P j y) :
    ∃ f, Domain c n 0 R f ∧ P 0 (ρ*weight c 0 f) := by
  induction i generalizing g with
  | zero => exact ⟨g,dom,a⟩
  | succ i ih =>
    have X : 0 ≤ ρ*weight c (i+1) g := mul_nonneg p.le (weight_nonneg _ _ _)
    by_cases h : c ∈ g '' Renorm.disk
    · obtain ⟨_,f,e,t⟩ := dom.fold s h
      apply ih e
      · apply b i (Nat.lt_succ_self _) _ _ X (mul_nonneg p.le (weight_nonneg _ _ _)) a
        exact Or.inr ⟨dom.encounter h,by
          rw [mul_pow];linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg ρ)]⟩
      exact fun _ r ↦ b _ (Nat.lt_succ_of_lt r)
    obtain ⟨f,e,t⟩ := dom.ordinary s h
    apply ih e
    · exact b i (Nat.lt_succ_self _) _ _ X (mul_nonneg p.le (weight_nonneg _ _ _)) a
        (Or.inl (congrArg (ρ*·) t))
    exact fun _ r ↦ b _ (Nat.lt_succ_of_lt r)

public lemma Domain.bound (dom : Domain c n 0 R g)
    (h : 4*A*(ρ*weight c 0 g) ≤ 1) :
    ∀ z ∈ ball c (A*ρ), ‖(quad c)^[n] z‖ < R := by
  have F := dom.positive
  rw [weight,show dyn c 0 = 1 from rfl,norm_one,← mul_div_assoc,mul_one,← mul_div_assoc,
    div_le_iff₀ F,one_mul] at h
  intro z m
  have Y : z ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [mem_ball,dom.base,show critical 0 c = c from rfl]
    linarith only [mem_ball.mp m,h]
  obtain ⟨x,k,rfl⟩ := koebe_quarter dom.ana dom.inj Y
  exact dom.maps _ k

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
