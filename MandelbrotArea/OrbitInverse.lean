module

public import MandelbrotArea.OrbitClearance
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
# An inverse of the full iterate on the scale of its own orbit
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

/-- The same inverse works for every connected pullback through the marked point. -/
public theorem inverse_on_trace (h : Chart c R i f g) (p : 0 < R)
    (d : 512*R ≤ ‖deriv f 0‖) (s : S ⊆ g '' disk) :
    CentralInverse c i (128*R) (branch f g) ∧
      ∀ z ∈ S, branch f g ((quad c)^[i] z) = z := by
  have j := DiskMap.of_bij h.target.ana h.target.inj.bijOn_image
  have b : ball 0 (128*R) ⊆ f '' disk := by
    have y := koebe_quarter h.target.ana h.target.inj
    rw [h.base] at y
    exact (ball_subset_ball (by linarith only [d])).trans y
  refine ⟨⟨by positivity,fun z m ↦ ?_,fun z m ↦ ?_⟩,?_⟩
  · exact (h.source.ana _ (invFunOn_pos (b m)).1).comp (j.inverse z (b m))
  · exact (h.solves _ (invFunOn_pos (b m)).1).trans (invFunOn_pos (b m)).2
  intro z m
  obtain ⟨w,u,rfl⟩ := s m
  rw [h.solves _ u,h.branch_apply u]

namespace Flight
variable (h : Flight c x n R ρ ε)
include h

public theorem inverse_trace (k : IsPreconnected S) (m : x ∈ S)
    (a : MapsTo ((quad c)^[n]) S (ball 0 R)) :
    ∃ ψ, CentralInverse c n (128*R) ψ ∧ ψ 0 = x ∧
      ∀ z ∈ S, ψ ((quad c)^[n] z) = z := by
  obtain ⟨f,g,d,u,b⟩ := full_along h.pos (h.along m) k a
  obtain ⟨l,t⟩ := inverse_on_trace d h.pos b u
  exact ⟨_,l,by simpa only [h.endAt] using t x m,t⟩

public theorem inverse : ∃ ψ, CentralInverse c n (128*R) ψ ∧ ψ 0 = x := by
  have a : MapsTo ((quad c)^[n]) {x} (ball 0 R) := by
    rintro _ rfl
    rw [h.endAt]
    exact mem_ball_self h.pos
  obtain ⟨ψ,b,e,_⟩ := h.inverse_trace isPreconnected_singleton rfl a
  exact ⟨ψ,b,e⟩

public theorem separates (b : Earlier c n y ∨ ((quad c)^[n] y = 0 ∧ x ≠ y)) :
    128*R ≤ ‖mulAt c x n‖ * dist x y := by
  have a : MapsTo ((quad c)^[n]) {x} (ball 0 R) := by
    rintro _ rfl
    rw [h.endAt]
    exact mem_ball_self h.pos
  obtain ⟨f,g,d,u,m⟩ := full_along h.pos (h.along (mem_singleton x)) isPreconnected_singleton a
  obtain ⟨v,l,e⟩ := u (mem_singleton x)
  have q : v = 0 := d.target.inj l Charts.center_mem (by
    rw [← d.solves _ l,e,h.endAt,d.base])
  subst v
  have k : ‖deriv g 0‖/4 ≤ dist x y := by
    by_contra! t
    rw [dist_comm,← e] at t
    have w := koebe_quarter d.source.ana d.source.inj (mem_ball.mpr t)
    rcases b with ⟨i,r,z⟩|⟨z,b⟩
    · exact d.noncritical r w z
    exact b (d.univalent (u rfl) w (h.endAt.trans z.symm))
  have s := d.slope Charts.center_mem
  rw [e] at s
  linarith only [m,s,mul_le_mul_of_nonneg_left k (norm_nonneg (mulAt c x n))]

end Flight

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
