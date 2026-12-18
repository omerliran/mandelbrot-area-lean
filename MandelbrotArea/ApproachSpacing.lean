module

public import MandelbrotArea.ApproachInverse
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
# Separation at a close return using the chosen orbit only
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

public theorem separates (p : (quad c)^[n] x = 0)
    (b : Earlier c n y ∨ ((quad c)^[n] y = 0 ∧ x ≠ y)) :
    128*R ≤ ‖mulAt c x n‖ * dist x y := by
  have a : MapsTo ((quad c)^[n]) {x} (ball 0 R) := by
    rintro _ rfl
    rw [p]
    exact mem_ball_self h.pos
  obtain ⟨f,g,d,u,m⟩ := full_along h.pos (h.along (mem_singleton x)) isPreconnected_singleton a
  obtain ⟨v,l,e⟩ := u (mem_singleton x)
  have q : v = 0 := d.target.inj l Charts.center_mem (by
    rw [← d.solves _ l,e,p,d.base])
  subst v
  have k : ‖deriv g 0‖/4 ≤ dist x y := by
    by_contra! t
    rw [dist_comm,← e] at t
    have w := koebe_quarter d.source.ana d.source.inj (mem_ball.mpr t)
    rcases b with ⟨i,r,z⟩|⟨z,b⟩
    · exact d.noncritical r w z
    exact b (d.univalent (u rfl) w (p.trans z.symm))
  have s := d.slope Charts.center_mem
  rw [e] at s
  linarith only [m,s,mul_le_mul_of_nonneg_left k (norm_nonneg (mulAt c x n))]

end Approach

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
