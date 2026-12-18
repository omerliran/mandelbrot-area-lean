module

public import MandelbrotArea.CloseApproach
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Univalence on the entire connected pullback of a close approach
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Visits.Punctures.Preimages Univalent.Punctured
namespace Clearance

namespace Approach
variable (h : Approach c x n R)
include h

public lemma along (k : x ∈ S) : Along c R n S := by
  intro i l f g v u d s m y
  have a := s (mem_image_of_mem ((quad c)^[n-i]) k)
  obtain ⟨w,r,e⟩ := a
  have z : f w ∈ ball 0 R := by
    rw [← u.solves _ r,e,← iterate_add_apply,Nat.add_sub_of_le l.le]
    exact mem_ball_zero_iff.mpr h.finish
  obtain ⟨z,t,b⟩ := on_inner u.target u.base d z
  have j := u.target.inj (ball_subset_ball (by norm_num : (1:ℝ)/64 ≤ 1) t) r b
  subst w
  exact ⟨h.away l u (mem_ball_zero_iff.mp t).le e,h.rim l u (mem_ball_zero_iff.mp t).le e m y⟩

public theorem inverse_trace (k : IsPreconnected S) (m : x ∈ S)
    (a : MapsTo ((quad c)^[n]) S (ball 0 R)) :
    ∃ ψ, CentralInverse c n (128*R) ψ ∧
      ∀ z ∈ S, ψ ((quad c)^[n] z) = z := by
  obtain ⟨f,g,d,u,b⟩ := full_along h.pos (h.along m) k a
  exact ⟨_,inverse_on_trace d h.pos b u⟩

public theorem inverse :
    ∃ ψ, CentralInverse c n (128*R) ψ ∧ ψ ((quad c)^[n] x) = x := by
  have a : MapsTo ((quad c)^[n]) {x} (ball 0 R) := by
    rintro _ rfl
    exact mem_ball_zero_iff.mpr h.finish
  obtain ⟨ψ,b,e⟩ := h.inverse_trace isPreconnected_singleton rfl a
  exact ⟨ψ,b,e x rfl⟩

public theorem univalent (k : IsPreconnected S) (m : x ∈ S)
    (a : MapsTo ((quad c)^[n]) S (ball 0 R)) :
    InjOn ((quad c)^[n]) S ∧ ∀ i < n, ∀ y ∈ S, (quad c)^[i] y ≠ 0 := by
  obtain ⟨_,_,d,u,_⟩ := full_along h.pos (h.along m) k a
  exact ⟨d.univalent.mono u,fun _ l _ t ↦ d.noncritical l (u t)⟩

end Approach

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
