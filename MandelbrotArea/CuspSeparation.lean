module

public import MandelbrotArea.CuspMultiplier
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
# Separation of every root from every earlier preimage at a common scale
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

/-- All the roots of the final iterate have univalent neighborhoods.
The estimate is simultaneous in the two dynamical points. -/
public theorem Scale.separates (s : Scale c n R ρ ε) (w : Outside c n ε)
    (e : (quad c)^[n] x = 0) (b : Earlier c n y ∨ ((quad c)^[n] y = 0 ∧ x ≠ y)) :
    128*R ≤ ‖mulAt c x n‖ * dist x y := by
  have a : MapsTo ((quad c)^[n]) {x} (ball 0 R) := by
    rintro _ rfl
    rw [e]
    exact mem_ball_self s.pos
  obtain ⟨f,g,h,t,m⟩ := full s.pos s.spacing (s.rim w) le_rfl isPreconnected_singleton a
  obtain ⟨v,l,rfl⟩ := t (mem_singleton x)
  have j := h.solves _ l
  have q := h.target.inj l Charts.center_mem (j.symm.trans (e.trans h.base.symm))
  subst v
  have d : ‖deriv g 0‖/4 ≤ dist (g 0) y := by
    by_contra! u
    rw [dist_comm] at u
    have v := koebe_quarter h.source.ana h.source.inj (mem_ball.mpr u)
    rcases b with ⟨k,r,z⟩|⟨z,d⟩
    · exact h.noncritical r v z
    exact d (h.univalent ⟨_,Charts.center_mem,rfl⟩ v (e.trans z.symm))
  linarith only [m,h.slope Charts.center_mem,mul_le_mul_of_nonneg_left d (norm_nonneg (mulAt c (g 0) n))]

public theorem Scale.separate (s : Scale c n R ρ ε) (w : Outside c n ε)
    (e : (quad c)^[n] x = 0) (b : Earlier c n y) :
    128*R ≤ ‖mulAt c x n‖ * dist x y :=
  s.separates w e (.inl b)

open Visits.Punctures

public lemma closest (u : ∀ i < n, critical i c ≠ 0) (e : Earlier c n y) :
    ∃ z, Earlier c n z ∧ 0 < dist c z ∧ Hole c n (dist c z) := by
  classical
  have t : {z | Earlier c n z}.Finite := by
    apply (zeros_finite c n).subset
    rintro z ⟨i,l,o⟩
    exact ⟨i,l.le,o⟩
  obtain ⟨z,m,k⟩ := t.toFinset.exists_min_image (fun z ↦ dist c z)
    ⟨y,t.mem_toFinset.mpr e⟩
  have h : Earlier c n z := t.mem_toFinset.mp m
  refine ⟨z,h,dist_pos.mpr ?_,fun y v ↦ ?_⟩
  · rintro rfl
    obtain ⟨i,l,q⟩ := h
    exact u _ l ((critical_eq _ _).trans q)
  rw [dist_comm y]
  exact k y (t.mem_toFinset.mpr v)

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
